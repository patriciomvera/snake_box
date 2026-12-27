import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3539315) (lf 141838208024582) (lf 141838208024582)) (lf 1384489) (lf 96718788228421268288241712) (lf 1117024664621465800)) (node (node (lf 43433863536651) (lf 133052584837166) (lf 43433863536651) (lf 43433863536651)) (lf 11142112670088899641358) (lf 12175256455500821782538) (lf 1666395641519816786)) (node (lf 10268893319) (lf 1089973376620331187) (lf 63228026216531) (lf 8657969217)) (node (lf 85837127663781805736280076) (lf 106115288703129) (lf 1794139) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 1745097) (lf 130307900334251)) (node (node (lf 1187857) (lf 1523770) (lf 1187857) (lf 1187857)) (lf 62125695688749) (lf 7315529805) (lf 1675403390463148084)) (node (lf 31337759301641) (lf 16443154611) (lf 1744981) (lf 3375377)) (node (lf 87971266216078) (lf 11584834534455804051498) (lf 14832853197) (lf 3359063))) (node (node (node (lf 900812294652502150) (lf 131951059927056) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082649227) (lf 127007486173319) (lf 132507057627309)) (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 52232104534031) (lf 70926621024313)) (node (lf 6789122479188201341064) (lf 101717107859607) (lf 47834326425623) (lf 3326245)) (node (lf 12953329817) (lf 35738222026797) (lf 16242262243) (lf 3342691))) (node (node (node (lf 13624369291) (lf 113260167282716) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 15638012103) (lf 62129722695729)) (node (node (lf 46731190542357) (lf 133055537627226) (lf 46731190542357) (lf 46731190542357)) (lf 32439284424723) (lf 62127843418129) (lf 16443613405)) (node (lf 102814874558611) (lf 66524279136297) (lf 66526426882121) (lf 3506487)) (node (lf 56628003266567) (lf 12953559213) (lf 1908841) (lf 3539307)))) (node (node (node (node (lf 9799024774) (lf 3342709) (lf 9799024774) (lf 9799024774)) (lf 3825606697) (lf 96718788228420168508112928) (lf 1925227)) (node (node (lf 113809185431691) (lf 113261912113206) (lf 113809185431691) (lf 113809185431691)) (lf 11879702699) (lf 120410282221707) (lf 134706483716275)) (node (lf 118207768879239) (lf 1482805) (lf 120410953392339) (lf 3260675)) (node (lf 121506840682651) (lf 136902151184553) (lf 12765570287955624935450) (lf 3342661))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (lf 32438747504683) (lf 56630151028807) (lf 1062978719843958954)) (node (node (lf 44532435656719) (lf 133053390143546) (lf 44532435656719) (lf 44532435656719)) (lf 62125695688721) (lf 15906480331) (lf 136905641320629)) (node (lf 84626873552489231146975240) (lf 12685058197) (lf 14564368595) (lf 3490073)) (node (lf 10738647182) (lf 103916399648939) (lf 995415378645057692) (lf 3490135))) (node (node (node (lf 2885804043) (lf 102264782405656) (lf 2885804043) (lf 2885804043)) (lf 1053944579064430763) (lf 1035941177416278150) (lf 1974503)) (node (node (lf 5570256915) (lf 131955220676686) (lf 5570256915) (lf 5570256915)) (lf 132504104607913) (lf 12322848423588720590862) (lf 13872496542763149099064)) (node (lf 7969822190145161576584) (lf 101167352135830) (lf 12617996332616565440534) (lf 3359023)) (node (lf 864779649611399312) (lf 11658617006051033448476) (lf 1612345848116297798) (lf 3457383))) (node (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (lf 11879686285) (lf 14027399305) (lf 13577380161131920359472)) (node (node (lf 954862087519248530) (lf 1982578) (lf 954862087519248530) (lf 954862087519248530)) (lf 11289668611578937106450) (lf 132505178595529) (lf 16376496348)) (node (lf 14698111123) (lf 66524816023593) (lf 66526426767385) (lf 3440955)) (node (lf 100617059377319) (lf 7084401006900703232156) (lf 66528037642313) (lf 3285391)))) (node (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 106115288670369) (lf 58830516477995)) (node (node (lf 11745239183) (lf 126456051843126) (lf 11745239183) (lf 11745239183)) (lf 96218744414351) (lf 129207314768011) (lf 134156727894194)) (node (lf 118209782145171) (lf 4094107701) (lf 120410953375891) (lf 3416479)) (node (lf 121508719730837) (lf 9150449853405433594024) (lf 121510733373595) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 102264245534736) (lf 40133852274697) (lf 40133852274697)) (lf 58827831894059) (lf 56630687883271) (lf 1639370194860736556)) (node (node (lf 6493974569610265067656) (lf 119859653066816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 15906611405) (lf 16712114357)) (node (lf 101715094462613) (lf 31339772796967) (lf 14832836821) (lf 3391773)) (node (lf 35736342732825) (lf 846779546229620890) (lf 1859683) (lf 3391835))) (node (node (node (lf 9597722763) (lf 1245208) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 7047028807) (lf 1925327)) (node (node (lf 12013723795) (lf 1753174) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320616) (lf 113813078204559) (lf 136905641107641)) (node (lf 50031738724379) (lf 1515577) (lf 118211661586583) (lf 3506479)) (node (lf 1482925) (lf 12953559227) (lf 15638257891) (lf 3211625))) (node (node (node (lf 918828892453707914) (lf 105564793733166) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218125) (lf 8560262142083443769480) (lf 16175145137)) (node (node (lf 47830433718291) (lf 133056342933606) (lf 47830433718291) (lf 47830433718291)) (lf 133602945179827) (lf 941365585509941392) (lf 134156258083004)) (node (lf 120409073868947) (lf 101717107974297) (lf 136903762043081) (lf 3277117)) (node (lf 127004935774343) (lf 4228341815) (lf 136905372803303) (lf 3457393)))) (node (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 12416589993) (lf 106115489988768) (lf 1630361895557480490)) (node (node (lf 11745222791) (lf 136351656640566) (lf 11745222791) (lf 11745222791)) (lf 792729753094504590) (lf 1053962173398212746) (lf 133605831098546)) (node (lf 118209782145159) (lf 7852171285) (lf 981902380739747986) (lf 3547567)) (node (lf 10805797015) (lf 9150449853405299277976) (lf 120960977551514) (lf 3440975))) (node (node (node (lf 110511187370119) (lf 119856431841296) (lf 110511187370119) (lf 110511187370119)) (lf 102816082665643) (lf 127008023060679) (lf 15906726061)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 1695823) (lf 70926621122649)) (node (lf 119307817394325) (lf 11437260579666835849238) (lf 14832803989) (lf 3178789)) (node (lf 10805813401) (lf 846779546229620890) (lf 194621209395299) (lf 3539291))) (node (node (node (lf 10403045515) (lf 136349643374616) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 7047028745) (lf 1695919)) (node (node (lf 14161436819) (lf 1785946) (lf 14161436819) (lf 14161436819)) (lf 32439284441139) (lf 1712209) (lf 136905573990584)) (node (lf 10537361555) (lf 35737953558569) (lf 118211594469526) (lf 3359031)) (node (lf 56628003282983) (lf 12685107357) (lf 15504007367) (lf 3391851))) (node (node (node (lf 43431850270731) (lf 1425454) (lf 43431850270731) (lf 43431850270731)) (lf 26941189349391) (lf 58829979639883) (lf 1990771)) (node (node (lf 47832446984211) (lf 136355146301546) (lf 47832446984211) (lf 47832446984211)) (lf 133603213631667) (lf 50033618231379) (lf 778303)) (node (lf 33537051025421) (lf 136902151184567) (lf 136903761928345) (lf 3440961)) (node (lf 819750800968704134) (lf 35738222010417) (lf 136905372803273) (lf 3391859))))) (node (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 96718788228421268288241696) (lf 1080992019110232232)) (node (node (lf 43433863536647) (lf 136351119769646) (lf 43433863536647) (lf 43433863536647)) (lf 11142112669538808283150) (lf 120410416455883) (lf 1666395641519816754)) (node (lf 12282175639) (lf 1089971177462849682) (lf 50033618214931) (lf 3162371)) (node (lf 85837127663781805736230924) (lf 136902151184565) (lf 50033349713947) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 1745101) (lf 130307900137643)) (node (node (lf 9346855575561) (lf 126456320278586) (lf 9346855575561) (lf 9346855575561)) (lf 35737416622121) (lf 7315496973) (lf 1675405039931916340)) (node (lf 31337759285257) (lf 12685090997) (lf 7852433491) (lf 3490065)) (node (lf 87971266216078) (lf 11584834534455804051482) (lf 14832853149) (lf 3408215))) (node (node (node (lf 900812294652559497) (lf 133050571571216) (lf 900812294652559497) (lf 900812294652559497)) (lf 129205167055019) (lf 127008023044231) (lf 15906480301)) (node (node (lf 3422740499) (lf 1687630) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 52232104501263) (lf 13872528070710125199448)) (node (lf 7969714099905612644488) (lf 100617327796375) (lf 12617996333166656897094) (lf 3162407)) (node (lf 12953329809) (lf 35738222026781) (lf 1892455) (lf 3359079))) (node (node (node (lf 13624500363) (lf 1277980) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 13490512009) (lf 13577380161132188991568)) (node (node (lf 99516339658901) (lf 1884262) (lf 99516339658901) (lf 99516339658901)) (lf 63225878470707) (lf 62127843385361) (lf 16443613373)) (node (lf 102814874558603) (lf 66524279136281) (lf 48934106505241) (lf 3522871)) (node (lf 56628540137479) (lf 12953559197) (lf 66528037642343) (lf 3178861)))) (node (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 106115557171377) (lf 59930565173323)) (node (node (lf 9731956871) (lf 117659958689846) (lf 9731956871) (lf 9731956871)) (lf 97318524477583) (lf 129207314800843) (lf 134706483585203)) (node (lf 118209782161559) (lf 3825639475) (lf 133605092925651) (lf 3293443)) (node (lf 121506572230805) (lf 136902151184537) (lf 12765570287405265141786) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 83572547584016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026571307) (lf 56630687948871) (lf 1941613)) (node (node (lf 44533509398543) (lf 136351925076026) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446957) (lf 14832771277) (lf 16443662549)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 14832804051) (lf 3522841)) (node (lf 10335993998) (lf 103916399648923) (lf 6376087639) (lf 3539287))) (node (node (node (lf 5033287691) (lf 105563317338136) (lf 5033287691) (lf 5033287691)) (lf 1053937981860438154) (lf 1035945575462789254) (lf 1974479)) (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 132503030800529) (lf 12322848423038629232654) (lf 13872528070709319761976)) (node (lf 1269787) (lf 828762948696850582) (lf 119311441748167) (lf 3408175)) (node (lf 160532187676712) (lf 106115557187765) (lf 1612345848116297766) (lf 3506535))) (node (node (node (lf 95117487743115) (lf 136349911810076) (lf 95117487743115) (lf 95117487743115)) (lf 15906250925) (lf 15638143177) (lf 16175177961)) (node (node (lf 954862087519273109) (lf 2031736) (lf 954862087519273109) (lf 954862087519273109)) (lf 11289920813158069854226) (lf 114912858284177) (lf 16376496316)) (node (lf 12550627467) (lf 66524816023577) (lf 12691900403601361141784) (lf 3473723)) (node (lf 96218610196615) (lf 4362592315) (lf 66528037642281) (lf 3375473)))) (node (node (node (node (lf 2617434119) (lf 3473785) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 869298094524989600) (lf 1630362445917470794)) (node (node (lf 13892722831) (lf 128655075131446) (lf 13892722831) (lf 13892722831)) (lf 11745452199) (lf 981897982156300426) (lf 134156727763122)) (node (lf 12282159239) (lf 3825639445) (lf 133605092909203) (lf 3449251)) (node (lf 6936696433977169445004) (lf 9150449853405433594008) (lf 120410684874907) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 105562780467216) (lf 84122371432583) (lf 84122371432583)) (lf 58827026554891) (lf 12027664488512367419398) (lf 1639371844329504812)) (node (node (lf 7674638247921714299016) (lf 1572928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783085) (lf 14832738445) (lf 1117027414004367540)) (node (lf 101715631349911) (lf 30239992635415) (lf 16443449557) (lf 3490077)) (node (lf 35736342732817) (lf 103366643826858) (lf 63229100089443) (lf 3440987))) (node (node (node (lf 10403029131) (lf 126454038577176) (lf 10403029131) (lf 10403029131)) (lf 3288703019) (lf 5973352521) (lf 1925295)) (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (lf 8855234388183685070992) (lf 13893197967) (lf 136904835801273)) (node (lf 50031738707987) (lf 35737953558581) (lf 118761685926086) (lf 3522863)) (node (lf 12081004712) (lf 12685107381) (lf 128108608643271) (lf 3309929))) (node (node (node (lf 918828892453732493) (lf 113261375242286) (lf 918828892453732493) (lf 918828892453732493)) (lf 8707709976289488486540) (lf 1663051) (lf 16174948529)) (node (node (lf 30238247673863) (lf 136354877866086) (lf 30238247673863) (lf 30238247673863)) (lf 102816485367955) (lf 1080978823360086160) (lf 134156258083004)) (node (lf 120409073868939) (lf 136901614297269) (lf 119311441666201) (lf 3350935)) (node (lf 100617059360903) (lf 4228341807) (lf 136904835915977) (lf 3482023)))) (node (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 11879653513) (lf 106115221553312) (lf 15906726115)) (node (node (lf 13892706439) (lf 105565599039546) (lf 13892706439) (lf 13892706439)) (lf 1450033) (lf 1679437) (lf 2007157)) (node (lf 7896026202252887867526) (lf 12416622771) (lf 1089988771796639890) (lf 3383707)) (node (lf 10805797007) (lf 1531963) (lf 120410617757850) (lf 3457359))) (node (node (node (lf 110511187435657) (lf 1179664) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664843) (lf 118210990497927) (lf 130307900154029)) (node (node (lf 1204243) (lf 133053792796736) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 44535523106831) (lf 66528306077785)) (node (lf 119309428007061) (lf 11437260579116744491030) (lf 1761367) (lf 3227941)) (node (lf 10805813393) (lf 102816283967642) (lf 133606435250403) (lf 3318163))) (node (node (node (lf 11476787339) (lf 100066027552796) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 99135754527527676485877768) (lf 1080992568866095278)) (node (node (lf 7748434236364146507923) (lf 126458467762266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225610018867) (lf 62127843434573) (lf 1121530463204868280)) (node (lf 10537361547) (lf 35737953558553) (lf 1777753) (lf 3408183)) (node (lf 56628540153895) (lf 106115557138589) (lf 15504007335) (lf 3441003))) (node (node (node (lf 25839664226311) (lf 126455514972206) (lf 25839664226311) (lf 25839664226311)) (lf 25841409253391) (lf 50033081278475) (lf 64329148555347)) (node (node (lf 47832446984199) (lf 133057014022256) (lf 47832446984199) (lf 47832446984199)) (lf 133602945163411) (lf 63227757764691) (lf 210015311609918)) (node (lf 51131384569883) (lf 101717107875993) (lf 1117012018962530504) (lf 3473729)) (node (lf 1035923583082487942) (lf 35738222010401) (lf 136905372803241) (lf 3424627))))) (node (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 96718788228421268288176160) (lf 1117020816129196200)) (node (node (lf 9961593089371192508422) (lf 102266795671606) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524510375) (lf 113813212455051) (lf 1666395641519685682)) (node (lf 14429659287) (lf 1089973376486105234) (lf 63227757748243) (lf 3187075)) (node (lf 88521223397517) (lf 136901614280857) (lf 12765570287955625001034) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 14228750536) (lf 15772442827)) (node (node (lf 26939175854093) (lf 128655343566906) (lf 26939175854093) (lf 26939175854093)) (lf 35737416622097) (lf 14027432139) (lf 16712114419)) (node (lf 48932092911641) (lf 12416622741) (lf 7852466261) (lf 3522833)) (node (lf 10738679958) (lf 11584834534455803985946) (lf 14832803997) (lf 3424599))) (node (node (node (lf 1138699) (lf 136349106503696) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 1035945575865450695) (lf 1080994218401956012)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 12322848423588720623686) (lf 13872528070710125199416)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 12617996333166656897046) (lf 3162411)) (node (lf 106113677893785) (lf 33539064504349) (lf 57731273252903) (lf 3408231))) (node (node (node (lf 7453250302387237781643) (lf 126454307012636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 14564335817) (lf 13577380161132188991536)) (node (node (lf 954848893111279762) (lf 1917034) (lf 954848893111279762) (lf 954848893111279762)) (lf 63225610002451) (lf 132505178595533) (lf 16443482301)) (node (lf 120409073885339) (lf 66524816023605) (lf 66526426882073) (lf 3359035)) (node (lf 10847144907794660253702) (lf 12685058205) (lf 62129454243913) (lf 3244397)))) (node (node (node (node (lf 1543626759) (lf 3375481) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 106115557171361) (lf 59930565173291)) (node (node (lf 96216999387271) (lf 119858981978166) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 120410416439435) (lf 133605898215603)) (node (lf 12282159251) (lf 4094074931) (lf 133605361361107) (lf 3326211)) (node (lf 103914654638229) (lf 136901614182553) (lf 121510733439179) (lf 3342663))) (node (node (node (lf 1122313) (lf 95667175669776) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 47834057990151) (lf 62129722712141)) (node (node (lf 82209907429036952849072140) (lf 113262583201856) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416572945) (lf 15906513101) (lf 16443662517)) (node (lf 84628054252200188107210760) (lf 9002857885867424759956) (lf 16443416787) (lf 3277083)) (node (lf 1318945) (lf 103916399583387) (lf 6376087631) (lf 3178841))) (node (node (node (lf 2885902347) (lf 113259898847256) (lf 2885902347) (lf 2885902347)) (lf 1053944578930204810) (lf 1646665) (lf 1974447)) (node (node (lf 10403094675) (lf 136353267253326) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 14027448523) (lf 136905641238745)) (node (lf 32437539397651) (lf 101167352037526) (lf 119311441748119) (lf 3440943)) (node (lf 1417385) (lf 106115557187757) (lf 1612345848116068390) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 100067235512366) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 14564270217) (lf 16175177937)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 132505178579089) (lf 16376365244)) (node (lf 14698111115) (lf 66524279021593) (lf 136903762043093) (lf 3506491)) (node (lf 100616656707719) (lf 4362592311) (lf 13282196222757367775272) (lf 3408241)))) (node (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 106115490054320) (lf 1630362445917470762)) (node (node (lf 11745222795) (lf 131953610063926) (lf 11745222795) (lf 11745222795)) (lf 11745452175) (lf 1053955576194228362) (lf 1099011914909499570)) (node (lf 14429642887) (lf 7852204085) (lf 133605361344659) (lf 3482023)) (node (lf 8117414157133615939724) (lf 9150418326558640242840) (lf 120960977617098) (lf 3359055))) (node (node (node (lf 92918464454791) (lf 113259361976336) (lf 92918464454791) (lf 92918464454791)) (lf 58827831861259) (lf 12027736546106405347334) (lf 16175177963)) (node (node (lf 7674638256168252850316) (lf 126456722931776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524526737) (lf 15906480269) (lf 2039929)) (node (lf 119307817394327) (lf 11437260579666835947558) (lf 14564368533) (lf 3178785)) (node (lf 35736342700049) (lf 103366643826842) (lf 194620672491619) (lf 3473755))) (node (node (node (lf 11476770955) (lf 128653061865496) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 7047094345) (lf 1892559)) (node (node (lf 12013756563) (lf 128657222615126) (lf 12013756563) (lf 12013756563)) (lf 8855301943827363070096) (lf 13893165199) (lf 136905574121688)) (node (lf 50031738707979) (lf 31339772813337) (lf 118761685926038) (lf 3162419)) (node (lf 1368103) (lf 103916399599773) (lf 15638257863) (lf 3342697))) (node (node (node (lf 1171471) (lf 117659421818926) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 50033081294923) (lf 132507057856689)) (node (node (lf 47830433718279) (lf 131957099724906) (lf 47830433718279) (lf 47830433718279)) (lf 133603213615283) (lf 1080978823225868432) (lf 1056863)) (node (lf 8043618171440365453450) (lf 106115288719529) (lf 136903762043033) (lf 3375425)) (node (lf 127005875364007) (lf 4228309039) (lf 136904835915945) (lf 3539313)))) (node (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 178126521466952) (lf 15906726091)) (node (node (lf 13892968591) (lf 113262180548666) (lf 13892968591) (lf 13892968591)) (lf 35737416622125) (lf 5436448843) (lf 66528306159701)) (node (lf 31337759301653) (lf 12685058227) (lf 1089990970819895442) (lf 3162383)) (node (lf 10805764239) (lf 33539064487979) (lf 1810525) (lf 3490127))) (node (node (node (lf 110512261243017) (lf 126453501706256) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431499) (lf 127008023109831) (lf 16175177933)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 52232104534087) (lf 66528306077753)) (node (lf 119309428072601) (lf 101717107957927) (lf 48934106587159) (lf 3260709)) (node (lf 12953329821) (lf 1548349) (lf 15705358563) (lf 3514795))) (node (node (node (lf 13624270987) (lf 102265050841116) (lf 13624270987) (lf 13624270987)) (lf 7315234829) (lf 14027399367) (lf 1974385)) (node (node (lf 15944596496403) (lf 128657491050586) (lf 15944596496403) (lf 15944596496403)) (lf 63225878454323) (lf 62127843434569) (lf 136904768684216)) (node (lf 12550643867) (lf 66524816023607) (lf 66526426882133) (lf 3424567)) (node (lf 30239724199943) (lf 12953559221) (lf 15503777959) (lf 3457387))) (node (node (node (lf 43431850270727) (lf 128654538260526) (lf 43431850270727) (lf 43431850270727)) (lf 11142112670088899674150) (lf 58829174300683) (lf 64329148424243)) (node (node (lf 10268893331) (lf 136355548954736) (lf 10268893331) (lf 10268893331)) (lf 133603213598867) (lf 63228026200147) (lf 8658034801)) (node (lf 85835946946058649289785356) (lf 136901614297257) (lf 977398781112287384) (lf 3522881)) (node (lf 1035927981128999046) (lf 35738221944865) (lf 132506789159081) (lf 3473779))))) (node (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 96718788228421268019740704) (lf 1117024664621220008)) (node (node (lf 9731956875) (lf 105565330604086) (lf 9731956875) (lf 9731956875)) (lf 97318524510351) (lf 129207314784459) (lf 1666395090623021106)) (node (lf 100615582834823) (lf 1089973376620322962) (lf 63228026183699) (lf 3195139)) (node (lf 103914654638235) (lf 106115288604825) (lf 12765570287955625000986) (lf 3293509))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 1630279) (lf 15772442795)) (node (node (lf 44531361898505) (lf 131953878499386) (lf 44531361898505) (lf 44531361898505)) (lf 62126769446959) (lf 14832738507) (lf 136905641320661)) (node (lf 48932092846089) (lf 16443187381) (lf 7852499029) (lf 3424537)) (node (lf 10738679950) (lf 11584834533905444192282) (lf 14832738461) (lf 3473751))) (node (node (node (lf 1812062219) (lf 100065759117336) (lf 1812062219) (lf 1812062219)) (lf 837765199746654346) (lf 963883583378350214) (lf 1974507)) (node (node (lf 3422773267) (lf 128656685744206) (lf 3422773267) (lf 3422773267)) (lf 106114751733905) (lf 12322848423588720623630) (lf 13872528070710125068344)) (node (lf 7969822186296669536392) (lf 101167352135846) (lf 12617996333166656798742) (lf 3309867)) (node (lf 106113677861009) (lf 33539064438813) (lf 56631493189671) (lf 3424615))) (node (node (node (lf 15944059559947) (lf 128653330300956) (lf 15944059559947) (lf 15944059559947)) (lf 12685025453) (lf 15638077641) (lf 13577380161132188794928)) (node (node (lf 954862087250813074) (lf 1966192) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225878437907) (lf 114912858316945) (lf 15906611389)) (node (lf 12550627475) (lf 66524279119897) (lf 66526426865689) (lf 3391803)) (node (lf 10847144912192706764806) (lf 12684992669) (lf 62129454243881) (lf 3342701)))) (node (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (lf 7046766601) (lf 106115557105825) (lf 59930564976683)) (node (node (lf 113809185431687) (lf 1490998) (lf 113809185431687) (lf 113809185431687)) (lf 11879702671) (lf 129206509461643) (lf 134156727894226)) (node (lf 14429642899) (lf 7852171315) (lf 133605361377491) (lf 3350935)) (node (lf 121508719763613) (lf 7084382990303170461848) (lf 121510733439131) (lf 3375433))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (lf 32438747488267) (lf 56630151012359) (lf 62129722712109)) (node (node (lf 82209907429036952849072136) (lf 117660629778496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 14027432077) (lf 16712114389)) (node (lf 84628054252200188107194376) (lf 1499191) (lf 14295916693) (lf 3375389)) (node (lf 18143888220177) (lf 102816351084699) (lf 6376054863) (lf 3359067))) (node (node (node (lf 5033385995) (lf 117657945423896) (lf 5033385995) (lf 5033385995)) (lf 1053944579064422538) (lf 5436416071) (lf 1925351)) (node (node (lf 10403111059) (lf 119861129461846) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 14027448463) (lf 136905641238713)) (node (lf 32437539397643) (lf 100617260679318) (lf 119311441649815) (lf 3457327)) (node (lf 1482921) (lf 106115557187741) (lf 1612345298024710182) (lf 3178857))) (node (node (node (lf 918820095555379338) (lf 102266258800686) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906349229) (lf 15638012041) (lf 16175177905)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 100617462112403) (lf 132505178546321) (lf 15839494332)) (node (lf 14698373275) (lf 106115288719541) (lf 119311441764505) (lf 3522875)) (node (lf 127005875314855) (lf 4362592303) (lf 13282196226605859799080) (lf 3441009)))) (node (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 106115490054304) (lf 1630362445917274154)) (node (node (lf 13892706443) (lf 133053121708086) (lf 13892706443) (lf 13892706443)) (lf 11745419407) (lf 1053962173263995018) (lf 1099011914909499570)) (node (lf 14429905047) (lf 7852236853) (lf 1089990970954121427) (lf 3514795)) (node (lf 8117414157133615890572) (lf 9150449853405433495704) (lf 120960977617050) (lf 3408207))) (node (node (node (lf 92919001325703) (lf 117657408552976) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380184383498) (lf 118211393167559) (lf 15906726093)) (node (node (lf 7674638256168252850312) (lf 128655746220096) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849709) (lf 8707854109071898132620) (lf 70926621122665)) (node (lf 119307280507017) (lf 11437260579666835947542) (lf 16443482325) (lf 3244321)) (node (lf 1297054836503805968) (lf 103366643761306) (lf 194621209362531) (lf 3490139))) (node (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 7047159881) (lf 1892527)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 936862535504150670) (lf 136905574121656)) (node (lf 10404368996933625331722) (lf 66524279136309) (lf 118761685827734) (lf 3277107)) (node (lf 30239724216359) (lf 12685107373) (lf 15638257831) (lf 3359083))) (node (node (node (lf 25839664226315) (lf 119858445107246) (lf 25839664226315) (lf 25839664226315)) (lf 26941189349415) (lf 58829174317131) (lf 1085497268139327664)) (node (node (lf 47832447000599) (lf 133056611369066) (lf 47832447000599) (lf 47832447000599)) (lf 102816619585683) (lf 1728595) (lf 1056831)) (node (lf 1286173) (lf 106115288719513) (lf 136903762026649) (lf 3408193)) (node (lf 127005875298439) (lf 1581121) (lf 128108608430249) (lf 3359091)))) (node (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 1679561) (lf 15906726059)) (node (node (lf 7600842263877932630150) (lf 119859250413626) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189365777) (lf 7315497035) (lf 66528306159669)) (node (lf 48930482233367) (lf 12148170901) (lf 1089990970954113170) (lf 3211535)) (node (lf 10403111055) (lf 32439015923739) (lf 14832853205) (lf 3539279))) (node (node (node (lf 900803498022609030) (lf 128652524994576) (lf 900803498022609030) (lf 900803498022609030)) (lf 129205167038635) (lf 118211393151111) (lf 16175177901)) (node (node (lf 5570207763) (lf 117661569302606) (lf 5570207763) (lf 5570207763)) (lf 132504104607919) (lf 43435743043599) (lf 70926621024345)) (node (lf 119309428007049) (lf 101717107957911) (lf 48934106488855) (lf 3309861)) (node (lf 10805780625) (lf 35738222026805) (lf 16242229475) (lf 3162467))) (node (node (node (lf 11476885643) (lf 105563585773596) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 14564270279) (lf 70926084186217)) (node (node (lf 29139004497941) (lf 131956025983066) (lf 29139004497941) (lf 29139004497941)) (lf 63225475784723) (lf 62127843434513) (lf 1121530463204868280)) (node (lf 14698127515) (lf 31339772715033) (lf 48934106603545) (lf 3473719)) (node (lf 56628540203047) (lf 106115557073053) (lf 1044962122311188646) (lf 3506539))) (node (node (node (lf 43433863553039) (lf 131953073193006) (lf 43433863553039) (lf 43433863553039)) (lf 11142112670088899674126) (lf 58829979607051) (lf 63228563054643)) (node (lf 100615582834835) (lf 837769598330101906) (lf 63227623530515) (lf 8658034753)) (node (lf 85837127663781805736280084) (lf 136901614297241) (lf 1117012018828214424) (lf 3547567)) (node (lf 1035927981531652230) (lf 35737953509409) (lf 136904835670185) (lf 3506547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e247fc50f0aa5 0x21c2480c83b0552 0x20ca481c2a90562 0x20b6481882d054e) (w 0x1f0a481c4650849 0x20443a64905903e 0x23aa484c7c7120f 0x1dd2485c8e30bc6)) (q (w 0x33c1da490d903e 0x1df638c877c921f 0x1de4488c811101d 0x203c40887ee9227) (w 0x2456232857e901f 0x1d2248bc5730849 0xfb44364919903e 0x178c361491b87de))) (q (q (w 0x1c6c40e86fa923b 0x248640f880c923f 0x2032491c81f1039 0x207c3b24925920a) (w 0x1e1c3dd873e8ecb 0x1f22493c41d0396 0x24ae2e789298e2a 0x1bec491c9231019)) (q (w 0x1d22497c91d125b 0x24843ac4749921a 0x24c640f87ea9243 0x13ac2124933903a) (w 0x12dc212493589ce 0x1cec40587e4896f 0x1c8a49bc1cb0c62 0x77c13e47238f7a)))) (q (q (q (w 0x24ee17c83b29273 0x1bea49ec2a7080d 0x1c64414493f904e 0xf0c43449418df6) (w 0xbf40b383b49287 0x251e1f98870928b 0x23624a4c1090aad 0x9fa4a5c8d10b56)) (q (w 0xfac437494d8462 0xbf4004494f87de 0x1ce440b875492a3 0x6aa175c1cb05d6) (w 0xd7419a4755822e 0x1174232855692a7 0x1f0e49887c292ab 0x203e365880f0cc9))) (q (q (w 0xbfa4abc5dd0aad 0x99437549598636 0x1d943ba495b84c2 0x257e2ba86dc92bb) (w 0x74a4b0c6a50d25 0x17e436a49638702 0x259e08281a892cb 0x224b4c09d034d)) (q (w 0x10124b5c86d012a 0x1fcc3cd496d87d6 0x25be164841a8f37 0x1d443cec7bd0f39) (w 0x25ce389875c92e3 0x1db23d7c81f0f5d 0x206c3b349758e2e 0x25d64ba87b692ef))))) (q (q (q (q (w 0x25e60ac815b0011 0x1d8a411c8230df5 0x9ac20c49419282 0x258a4bdc3e10dde) (w 0x120c2cc4963870e 0x15bc48b497d8b42 0x25fe38a874e922f 0x230a4c0c77b0502)) (q (w 0x23424c1c009012e 0x261e4c189858b5e 0x2626461809d10f1 0x230c004848d00c9) (w 0x26360b680089317 0x207c3ac498f82d2 0xce44c9c7751323 0x1c5e38b8760932b))) (q (q (w 0x1e823d2c8110f49 0x1fcc41247a1903e 0xa043a7c6fb0e9e 0x1d4e38c8752932f) (w 0x10624ccc7a50f31 0x10924cdc3e10566 0xd74475499d8b42 0x2686447899f9166)) (q (w 0x74a4d1c13d0691 0x25c0d349a58572 0x74a4d4c16b134f 0xacc43749ab8566) (w 0x21be442896307ea 0x10624d6c7810839 0x26c60e989af87c2 0x1c3e0e5870f0e81)))) (q (q (q (w 0x6923a0c095034d 0x26d60b389b381fa 0x26aa4dbc6a50db1 0x97c1d949b98572) (w 0xed24ddc3cd082a 0x16c1dd49bd87a2 0x27060b781aa937f 0x21e44e1c2410011)) (q (w 0x271e04b8008938b 0x5ac4e4c1670011 0x273604a81aa9397 0x271c45649cf82d6) (w 0x21c61fa8870938f 0x22cc4e8c3ed111d 0x275604e81aa93a7 0x1d6a4ebc2bf0829))) (q (q (w 0xcec1d189d992ee 0x2776352869093b7 0x6924c0c9810809 0x207c3ca49df82d2) (w 0x1ec640d87b093c3 0x1b524f1c7c70b99 0x1c0445e49e58d4a 0x1c4c4f149e78dfa)) (q (w 0x27a637e88ea93c7 0x27ae45986ff11d5 0x21e40e989b9135d 0x27b649487a6935f) (w 0x27c62a389ef8b9a 0x1062483c9070eb9 0x27d61f089f38586 0xca429c819101d1)))))) (q (q (q (q (q (w 0x27de24685948323 0x23c44fcc50111b5 0x1014486881c93f7 0xf0c432481d8df6) (w 0x140445d490d9146 0x178c2e649fd9162 0x14e40c580e893ff 0x16cc4724a01819a)) (q (w 0x209e3de88269407 0xeca4f4c9e911cd 0xd22502c3cb05da 0x1c543f84a0785ee) (w 0x108421184f49413 0x1f5e40f87d689eb 0xe4e1cb81cf0725 0xe5e0e681d10729))) (q (q (w 0x166a505c2a5080d 0x1fea506c47309ee 0x28463b48a0f9022 0x6923fbc81f0fed) (w 0x284e082881f8372 0x165c2cd84a70929 0x200250bc09d142b 0x8641674a198e32)) (q (w 0x22340ef88da859f 0x287628484249437 0x287e3fc881b0eb5 0xed2510c80d0d95) (w 0xe8a511c31b0646 0x74a512c40312ba 0x241c19a4a278432 0x1be417182310506)))) (q (q (q (w 0x230c2d688d89453 0x28b640b87029457 0x28be0e580010e72 0x260a518c22b0466) (w 0x206c3fc4a338136 0x28de4908334946b 0xcea51cc2310505 0x28ee37c8683143e)) (q (w 0x28f63fc881b0f89 0x101251fc53501d1 0x23a4c27f0e92 0x1f12381c7050e06) (w 0x276419d470592ee 0x290e17183a11483 0x248619c89210d95 0x1d9c522c81b0e95))) (q (q (w 0xd6c1ae88588ecf 0x100c4ae83a490b3 0x22ac118888292bb 0x291e0b785969107) (w 0xe9a274c4e90849 0xa0a524c6f905c6 0x1c643b74a4b83be 0x1dbe04d89868e33)) (q (w 0x6a2526c1df0b9d 0x1c543af4a4f8136 0xb8c1dd88a094a3 0x214252ac2d714a7) (w 0xcbc4d083630382 0xd742034a5791d6 0x296e2f186ca94b3 0x1dea3cac9310f29))))) (q (q (q (q (w 0x1a6c37449318e2a 0x1bd41e18a2494bb 0x24c43f84a258df2 0x1a6c1de86ec8fe3) (w 0x297e4ec83349263 0x16544cec59f1339 0x298e4c288c294c3 0x692525c6f91495)) (q (w 0x14cc3594a6581a6 0x100c4c9833694cf 0x28a60ef8a2894d3 0x1fe2535c3210dd9) (w 0x18ac52e47f9948a 0x163c1db4a6d8d02 0x1f763f987dc94df 0x29c630c87f38ed6))) (q (q (w 0x23a445082311492 0x1bbc19586e894e7 0x294652887c894eb 0x29de37c85cf066a) (w 0x1bbc374832b0d65 0x173c3828a4894f3 0x29ee2d981df0462 0x185a53ec2e30745)) (q (w 0x1fcc1d24a7f8462 0x1f623f9c2310c2e 0x2a0e3ad8a819036 0x146a542c69b0dd5) (w 0xdd420a4a878a5a 0x29ce2d98a729513 0x1f6a545c62b0ddd 0x184c3fdc7fb1022)))) (q (q (q (w 0x1c641d04a8d8d02 0x291652287d8951f 0x28ca548c16f0775 0x2a565158a938972) (w 0x228254bc1df0669 0x14dc3774a9982ce 0x2a7651488e29537 0x1bb254fc0f710a1)) (q (w 0xa944204aa187a2 0x9d4153887f90fe 0x21fe416887e9547 0x159452dc6f514b5) (w 0x2a9e1b188bc954b 0x2aa604d80250355 0x1f1c30c84bd0b9d 0x1d3438887130fb2))) (q (q (w 0x16cc11882830e96 0x143c2cd44bd8df2 0x1f1e40887c68e23 0x15623ecc05f034d) (w 0x1092555c0250052 0xa426b4aad8a62 0x28643434aaf8042 0x286619d85b30ec6)) (q (w 0x271e456809b138d 0x6aa558c7f90d0d 0x18343324ab382d2 0x1092306c27d0b96) (w 0x156255ac53308da 0x241c13e4ab7887e 0x2ae616b834e920f 0x226a55dc1cd0731))))))) (q (q (q (q (q (q (w 0x14ac2124abd8462 0x2b062d181c8957f 0x2b0e45a85b3116d 0x184a4ecc9d9066d) (w 0x294419c4a6d94da 0x1b52563c5cd158b 0x1f243064ac98d36 0x1c4c38a87eb0e9a)) (q (w 0x1d643ae875f0e36 0x1bd41b185e30672 0xe3a306c1df0df2 0x88430147138636) (w 0x183238ac6d50db2 0x12442cd471b8552 0x1d7610981fa8eb3 0x2b2e1a787c98692))) (q (q (w 0x2b3608681a501aa 0x1be452482e313b1 0x106c191841893b3 0x73c0e882d3159f) (w 0x4516878095a3 0xc40178781883a 0x4ac09680e101ba 0xc7420b412d835e)) (q (w 0x16f2516c95905fe 0x2b5632b8ad38ca6 0x2b5e16c82e1145d 0xe52147c28f0831) (w 0x2b6620c84170432 0x1a4256dc087034d 0xbe41a74add8b62 0x2b8617c83ba95bf)))) (q (q (q (w 0x73c1b781fb068d 0x2b961e683b695c7 0x2b9e20d8267082d 0xcea574c5330dd1) (w 0x241e0ef86f9120e 0x1662223c45f088d 0x2522575c5a1090e 0x14dc3474949922e)) (q (w 0x17fc2b886d495db 0x1b5411086d895df 0x156422f855495e3 0xcdc4c9840695e7) (w 0x12ac25980b29327 0x166c253859695eb 0x2be617c869895ef 0x1b1a177c2ef0691))) (q (q (w 0x2082491c6fb1246 0x1bec2c28afb8f62 0x11d423d878095fb 0x1654030849488eb) (w 0x9bc0e9447b8b2e 0xc8434586b295ff 0x2c0e0b783b49603 0x13e628184f90f01)) (q (w 0x140e190832b0765 0x2e405a80170081 0x2c1e21e8558960b 0x1edc34087bd0ffd) (w 0x2c2e0df81a89613 0x69a586c2f90d21 0xb5c3494b0f82be 0x25064a083369623))))) (q (q (q (q (w 0x2c4e04381bf0341 0x2c4238bc7170f51 0xef41db4b118d36 0x2c5e1c481d2962b) (w 0x106a58cc24515c1 0x8440fd4b1b858e 0x1bec41387a8963b 0x208641086fa904f)) (q (w 0x2c7e0f6837b0699 0x1b2a3c4c7890839 0x2c862f185c9124a 0x1722591c1ad0349) (w 0x1ef43d44b258f86 0x2c9e12289508f53 0xe9c594c7191051 0x1dfc3b14b2b8df6))) (q (q (w 0x3dc1b189408ec7 0x154c0138554965b 0x2cc61a8841a965f 0x50a599c2210835) (w 0x2cd608081a9002e 0xcea59bc2c90829 0x11242a94b398ec6 0x2cf62ad8b3b965e)) (q (w 0xd1c1a4802503f5 0x24ce49986fa967f 0xd325a0c5e30b91 0xdd41a34b438432) (w 0x2d1e0698348968b 0x2d2635482f10d21 0x1b523c2c7850839 0x1a943474b4b8be2)))) (q (q (q (w 0x2d3e35286e8969b 0x10725a8c2170c05 0x81c2f747878f0e 0x1eda5a9c5c90b9e) (w 0x14c42ca47b78f7a 0x2d5e0b9859a96ab 0x2ca61d18b290df5 0x2bee37d8afb0b0d)) (q (w 0x13125acc2210829 0x10f42a94b5b8856 0x69402c81a896bb 0x2d8621384c896bf) (w 0xd1a5b1c35b080d 0x1b625b2c349004a 0xfdc43f4b6786f2 0x2da638088e690ff))) (q (q (w 0x2c7a48ec6fd1239 0xfb44a94b1f820e 0x21be1bb886e92a7 0x24edc3f113b5) (w 0x1c34000470b8e16 0x1c1e38380008e1b 0x72a000c7090001 0x1cec0e547098e72)) (q (w 0x1cee39e81ca8e73 0x10720e5c73f0395 0x1e4422d441d8f06 0x116e3c7845a8e7b) (w 0x1bea39fc8290df5 0x206c39846fb904a 0x1c9e40887268e63 0x1cca394c7bd0e51)))))) (q (q (q (q (q (w 0x1ef439e47338f7a 0x1c963bf87248e7b 0x1efa395c77f0e55 0x205c38e477f902e) (w 0x1d0e40b87428e3b 0x1c1a3a2c8170e89 0x206420e47079032 0x1ce64058738883b)) (q (w 0x23c1c80b0f09 0x1fa439d40018fd2 0x1c2e3dd870a8e77 0x1c323c2c7bb0f0d) (w 0x14b4580470d8ee6 0x1e1e4f685c88ee7 0x15762b0855d0f09 0x1e5a2b0c47916b5))) (q (q (w 0xcfc4ac478f8f62 0x1eee010834e8f23 0x46a3dec3c30805 0x17c12547bf803e) (w 0x1d763ae834e8fd3 0x202e00280d31595 0xeec1da82610495 0x205e00380d71023)) (q (w 0x199a40cc91f0ee9 0x12242cc481b8fe2 0x20a62958aec904b 0x27b6348852d0d31) (w 0x2bb6376826f0c89 0x22580c15d0769 0x2dae0898b5b821a 0x20825b6c3df0831)))) (q (q (q (w 0x34c28c4b6f8f62 0x2dce06c851896e3 0x10125bac05b0495 0x2064203481b9036) (w 0x101c48986ca96ef 0x2de616181d29227 0x2dee16b84f70d25 0x5d25bec36905d5)) (q (w 0xb5c56e4b7f800a 0xbec086834895bb 0x2e0e1e886ee9703 0x15625c2c211068d) (w 0x110c2ac4b878a26 0x2e2e08780089713 0x2e363408a0f0f31 0x2e3e03e842f0991))) (q (q (w 0x105a5c8c50708e9 0x1edc3e54b9386a2 0x11e421585c90b0a 0x2c5e1c18b16972b) (w 0x1312598c29b1661 0x105a5cbc6630f2a 0x1e143e94b9992c6 0x2e6e38687d48fa7)) (q (w 0x1e9a5ceca350d01 0x16cc2a186130fba 0x2e7e28084790856 0x16625d0c08b0351) (w 0x44c0d44ba382de 0x2e9e1ba81fa974b 0x106c20b826705a5 0xb0c1e684189753))))) (q (q (q (q (w 0x2eb657686e89757 0x1ba25d7c14b0b31 0x1fc43344bb18d5e 0xdd416947f1880e) (w 0x2ed606c880a9767 0x2ede0a582d70769 0x1562584cb090b09 0x11e457e4bb98046)) (q (w 0x2eee082855495fb 0x2ef62d285a70849 0x2ba25dfc70f0fcd 0x34c28e4ae98a62) (w 0x10625e0c5570aa6 0x4142ab4bc3859a 0x1b2c18a86a0978b 0x1aac285868e978f))) (q (q (w 0x2f1e5e386c29793 0x1a425e5c10b0aad 0x2f3e1788bcd8d5a 0x1c325e8c1bd082d) (w 0x1324262804b001a 0x2f56254849497a7 0x2e225e8c3e317a1 0x109c2ab4b898232)) (q (w 0x2f6638787d497af 0x16625edc4390aa5 0xf441db4bdd8922 0x1a4c37283b497bf) (w 0x2f8e221855697c3 0xedc5f2c31d0605 0xcda5f4c3bb17cf 0xbd43484beb85ae)))) (q (q (q (w 0x58c1db4bed8d5a 0x146a5f8c24517df 0xd225f9c59901ae 0x10ac2a14bf581aa) (w 0x2fe606c881697ef 0x10ac2a34bfb8a36 0xed412f87e897fb 0x108422e8bc097ff)) (q (w 0x108421c8bc09803 0x301627b86849807 0x1662216c42d08e9 0x1c06b8c07892a) (w 0xd1a604c47b0a36 0xf5c0e94c0b85f2 0x248c4988402981b 0x304621d8556981f))) (q (q (w 0x1ba2609c3790829 0x11cc5364c158c7a 0x29b62cb859909ee 0xd3c1a6831b0609) (w 0x306608981f7182f 0x6ac2ab807516c1 0x15c42b6842496c3 0x91e02f82469837)) (q (w 0x109260ec11917c5 0x106a60fc5790aee 0x12ac4814c218716 0x2fcc2ca49038a62) (w 0x308e19181d297e7 0x7e2612c38b0db9 0x177c01282130682 0xdcc36b4c278aae)))))))) (q (q (q (q (q (q (q (w 0x309c36e4c298d62 0x18e41eb86ee984f 0x1ac41e986ec9857 0x1bbc1d68628985b) (w 0x30be2438aeb0c6e 0xecc1db80d50605 0x30ce32785be9863 0x30d64118a0f0d01)) (q (w 0x1b6261bc2f7069d 0xdf436e4c3986e6 0x1b7261ec5f51877 0x1ac40e94c3f8432) (w 0x2e4627e8b909883 0x209c5fbc50117ed 0x30e63548c38904f 0x2d3a621c5150d31))) (q (q (w 0xb1433b4c45933a 0x1bb2320c641188f 0x12a42ca4c4984de 0x16845a74c4b8962) (w 0x31362878c1b1896 0xed2627c4ab0849 0xbd43494c5185f2 0x5bc1db4c538d52)) (q (w 0x1bac1ec85a898ab 0x1baa62bc6a5169e 0x18f45a74c598c7e 0x14344ce8c5b884a) (w 0x1a3c5b9869098bb 0x317e2d8862896e7 0x2cfa630c3cd0829 0x1dfc3844c6385f2)))) (q (q (q (w 0x24c0dd81a698cb 0x31a610e860298cf 0x69a635c69b0dad 0x1abc38a4c6d8126) (w 0x18e43754c6f8842 0x31ce37086d498e3 0x2ec64ce8bb10849 0x31d621084371781)) (q (w 0x74a3c5c41d0f15 0x31e61f08c7787ba 0x1c3a63dc4210b51 0xeca63ec2ab055e) (w 0xc2c1754c7f87a2 0x32061bc841685d7 0x2d3a641c4a71559 0x1a94241858d15da))) (q (q (w 0x144c088855495db 0x142c353868e990b 0x139627284e8990f 0xbfa274c5130aa9) (w 0x6f420c4c89863a 0x323608183489917 0x1b2a55fc4a7157d 0x1d5c174492d925a)) (q (w 0x1d5e3c2880685d3 0x1472647c2350c31 0x34c5ae4c918a52 0x1bba21ec43d0aae) (w 0x33c5834b5d8952 0x1ea43ff4b0781ae 0x108c31e8a789927 0x17d41c686dc992b))))) (q (q (q (q (w 0x326610881f8992f 0x191264dc4ad0849 0x14042a24c9d8846 0x2f1648b8bc4993f) (w 0x692650c9510769 0x25d41d24ca3821a 0x329e16b8346994b 0x1baa654c6b10db1)) (q (w 0x240c36a4cab8962 0x1ab43764cad8dd2 0x32c635686ea995f 0x1e8a659c79d0fbd) (w 0x1c641d24b9d973a 0x32de294847a996b 0x105265cc26b0dd5 0x40c0d44cbb8536))) (q (q (w 0x32fe04981a8997b 0x1b12660c1510b0d 0x34c0044cc39342 0x6aa663c025198b) (w 0x10fc2ab4cc9822a 0x1c243a282369997 0x333612083b68e8b 0x14442ac84d10b35)) (q (w 0x333e1b5889889a3 0x1c22668c2450775 0x72a669c29d0546 0x166a66ac29d0546) (w 0xc741dd4cd782de 0x5941db4cd9876e 0x841458c9882cb 0x14cc294868e9933)))) (q (q (q (w 0x33761ec83b699b7 0x2dc266fc5290a31 0x1e845104b718a52 0x338617a83b29443) (w 0x106a3abc757178d 0x338e1638bc7870e 0xed2672c381082d 0xf6c20b4ce785fa)) (q (w 0xa9c2f1891287b7 0x1b2c49285cc9227 0x88c2378b04924b 0x1aa43484b058172) (w 0x70c20d4ce985ea 0xedc06a83b299d7 0xf844b1841a99db 0x127c3314cef8832))) (q (q (w 0x1f2c3ce84db098a 0x214226dc9050fd6 0x33c61ad89a10aea 0x4fe09f821f0085) (w 0xf44679c4051165 0x29743404cf5877a 0xef41d24a5d9002 0x2974377871919ef)) (q (w 0x23c26b4a5d8df2 0x26742cb4cf9887e 0x2a0451a8a6c99f7 0x28f651e868099fb) (w 0xc0a67fc69b0db5 0x1b941db4d018642 0x1e4e39c87929a07 0xce2682c62b0ccd)))))) (q (q (q (q (q (w 0x1a6c1a88681143e 0x155a50fc6d50dba 0x22683c553198e 0x165a684c0d1003e) (w 0x29442e74d0b8a62 0x9fa686c33914a3 0x287c4754d0f8ea6 0x344e25284f09a23)) (q (w 0x33ea685cd0b0849 0x34562ac855508be 0x29a2559c10f1565 0x29a637c86f506b6) (w 0xd0c1dd4d178786 0x264e1ad89929a33 0x155a68dc995080d 0x4540044d1d9922))) (q (q (w 0x2a640b5894b1a3f 0x22840d481a702de 0x348e06880089a43 0x166c2cc852b189d) (w 0x1a3c19082fe9a4b 0x10440e44d278d32 0x1a644744d2986fe 0x26564ca84029a57)) (q (w 0x1be437a83c306b6 0x69c08a898c9a5b 0x298c5158ab30352 0x277e08789de931b) (w 0x25404c8d2f8012 0x34c65318a2b131a 0x1554699c45f0891 0x34de2888d358ab2)))) (q (q (q (w 0x25404c819d0012 0x34c45318a2b0cae 0x242c5634d398cb2 0x7f410986dd14ae) (w 0x1b12563c6f903aa 0x19a434d87ef1222 0x23ac52b890b0dd6 0x104415986dd0c8a)) (q (w 0x70c41d84df081e 0x230c32986570dea 0x1964698864d11ce 0x294c4744d3b8536) (w 0x294e19b82d70d32 0xd6c20387751322 0xa6414d8d3b1166 0x11842cd8063158e))) (q (q (w 0x11242a8854f083e 0x2b5437c86f5084e 0x1934473865711c6 0x21440768d31035a) (w 0x6ac08b888f020a 0x28ac559800902da 0x2b1e32c8a631a72 0x754334829b0531)) (q (w 0x17840e1883b09be 0x295c1ad86dd1166 0x1fb419d833706a2 0x29543438a350eb6) (w 0x239c46186f90dea 0x21440768d310c9a 0x6ac08b888f020a 0x23942d98a631a72))))) (q (q (q (q (w 0x196432b88e30ca6 0xef420a88b28fdb 0xcdc1d0835106b6 0x1a1c40087630e32) (w 0xa2412088a105c6 0x13dc2d987ed044e 0x1be447f855311d2 0x194c472865711c6)) (q (w 0x223c082885101da 0x240b681ab022e 0x298c69c8a2b1566 0x294a3f6cac70cb2) (w 0x295c52d88150ec6 0x2bdc0318c1b11d6 0x1fb42ad854d0b36 0x6ac0768117111e))) (q (q (w 0x2b5437c800902da 0x1934473865711c6 0x28ac69c8ab31a62 0x1a623f6c65914c6) (w 0x2b1e4748a538a1e 0x1a6269dc2d705c6 0x34f6287868f0642 0x34fe29986b10afd)) (q (w 0x34fc196853501c9 0x4542ac85550876 0x9545174d3f94c6 0xe9c1d182351a83) (w 0x13dc34388010e32 0x23a418385b31a7e 0x10440e983091a7a 0xa6420782b30572)))) (q (q (q (w 0xcd407781d503b6 0x195c47186f9066e 0x2c559865311ca 0x22cc0e08851065e) (w 0x6b456a8d3b144a 0x22840a5815f10c6 0x1fb408a81ab02de 0x34c45158d3914c6)) (q (w 0x10ec4ce41db8cb2 0x13dc34d85590dda 0xc1e2d986870d06 0x143c69e82ff0d31) (w 0x103c35883e89a7b 0x29e437486ef04ce 0x267424a84231896 0x156414c843b14c2))) (q (q (w 0x57c0018d311556 0x6ac0b7832f1a7a 0x34e455987ed022a 0x194c56a8a2b14c6) (w 0xae46204d3f8cb2 0x22cc20a86ed0566 0xd4452b83bd0786 0x1d8c38c81db0746)) (q (w 0x13dc2c786871002 0x34f447485b31a7e 0x2b5437c832f1a76 0x194c472865711c6) (w 0x22840a58ab31a62 0x6ac0af886302de 0x34e453187ed022a 0x22ca0edc6591456))))))) (q (q (q (q (q (q (w 0xb5c1a88411144a 0x7cc1a7834d0532 0x34c40d681db111e 0x218c0b788a10296) (w 0x1fb408a81ab02be 0x19645158d3914c6 0x10ec09e857e83b7 0x15642aa85330da2)) (q (w 0xd34182850f0d1e 0xc1a69fc115069e 0x23a41d38769141e 0x34fc4478d3d1a76) (w 0xa4c12681d104c2 0x5bc45081db044e 0xc08a81ab0296 0x34c469c8ab30fda))) (q (q (w 0x28ac53188e311ca 0x196456a86570ca6 0x9045f441db8df2 0x1be437a8992860f) (w 0x264e4c78a2a8fdb 0x22ca685caf71a15 0x34e65348d3187a2 0xeec1db82d7077a)) (q (w 0xd3418d8d3e9a87 0x21644ca4d45869e 0x20524cac6f90dea 0xd6c68d4d478e56) (w 0x16cc528833a9a37 0x352608a8b8a94a3 0x15626a5c6551455 0x353e06b8d4d89aa)))) (q (q (q (w 0xa6c13c8cf70831 0x1d9c1d24cf78df2 0x2394118827d1aa3 0x105c14d83bd0ca2) (w 0x21e451586f90836 0x69c0a58d2103b6 0x9f467b8a4a9aa7 0x25dc32888e50462)) (q (w 0xce43af875b12fe 0x34840a58d5306a2 0x4540878983034e 0x28ac25c894b0df2) (w 0x33de0ed887903be 0x2a526a9c23111c9 0x353e0d481a51a9e 0x33de4a58a2b19ee))) (q (q (w 0x353a6aac65111c9 0x252c5158cf701da 0x2408a81a899ef 0xd245d3834e9a9f) (w 0x69454a809b01aa 0x28ac0ed81170352 0x223a5d3cd4b1296 0x352c4718ba719ee)) (q (w 0x33de0d88d2c974f 0x223c0ad81df10c6 0x41408b800910a2 0x69c69080ed022a) (w 0x21e44a58a950352 0x238c5d388b303b6 0xd3c4474d2d9a96 0xa040ea81df1aaf))))) (q (q (q (q (w 0xf0c4b687751232 0x20ec43182a50366 0x24c54c815901aa 0x43c0d481a500ea) (w 0x1bd46a588e31a5a 0x21e44a58a2b0df2 0x2e9e5d388b303b6 0x34b61e181b312d9)) (q (w 0x155a678ccf1111d 0x352e21f8ab70a52 0x12e46518a33034d 0x2e9604d8ba49467) (w 0x28ce5d38a33131e 0x122c6accd531141 0x9fc113859b0776 0x6d420387751232))) (q (q (w 0x344069885106b6 0x1be437a81a501fa 0x1d4519888f174e 0xa9425c809b1306) (w 0x76c43c80931076 0x35762d886189ab7 0x77c6afc65511c5 0x223c0ed88791ac3)) (q (w 0x33dc4284d639466 0x26c0d480ed0202 0x57c4c788a110c6 0x28cc4478ba702de) (w 0x356c0d34cf79ac6 0x168c4314cf799ee 0x3354117870a9ab7 0x1df438c8401074a)))) (q (q (q (w 0x29dc3e682e105b2 0x77c37c86f50b9e 0x297e52f83a294ef 0x77c53b85b11a76) (w 0x109c2218cf111c6 0x21e437c85590aaa 0x223c53183f703b6 0xb8c6ab4a778016)) (q (w 0x1dd43b283a305ae 0xa942878d2d11d2 0x8c1e1883b0ab2 0x2284431808b0042) (w 0x5bc0af8993033e 0x21e437c86f50296 0x1fb2696ca6303b6 0xa940da88e914aa))) (q (q (w 0x17402d883b0e22 0x223c4288009010e 0x45c08a8105021e 0x263469681a501da) (w 0x21e45d38cf714c6 0xf2c18147ed83b6 0x238a67bc3b70776 0xa040ef8d2d8c9e)) (q (w 0x76c43c86f91232 0x18a426f8d049a77 0x193c32385bf11ce 0x34ec3f58d058dea) (w 0x298c38888c31a77 0x1d9e3b383a09ac7 0x23941188d6584fe 0x76c43c86f91ac6)))))) (q (q (q (q (q (w 0x298c38888e914aa 0x2a744724d63877a 0x106c323864906a2 0x21e414d890111ce) (w 0x21c447807503b6 0x1c4467b88a111d2 0x454004805b00ba 0x69408b810f131a)) (q (w 0x2e9c3f688b314c6 0x25cc5c98336953b 0x2394118827f0e9a 0x3b40ed88790df2) (w 0x2a746b188e914aa 0x20ec3888cf71142 0x2402e805b010e 0x45c4478115021e))) (q (q (w 0x263403a8a63034a 0x34ec5d387ed1166 0x20ec03a88c3153a 0x174388888f010e) (w 0x263408a800900b6 0x298c0d28117021e 0x28a46ab4a9d974e 0xd4419188e3060a)) (q (w 0x239c20c841b0c92 0x76c43c829b1202 0x5bc450816900ea 0x143c47480210116) (w 0x67c4c980230ab2 0x1fb4459898d153a 0x355a67bca63174e 0x25dc1d38a4905ae)))) (q (q (q (w 0x8c467b827f0e96 0x1d40ed88790df2 0x840b788a10296 0x8c2ac850f11d2) (w 0x263454e819f1326 0xc1267bca63174e 0x34ee1a7834d06de 0x191c1698219082d)) (q (w 0x76c1de897b0832 0x24040ef82809aaf 0x191c32788e711c6 0x359e0ed88790df2) (w 0x355c1d1876b12fe 0x239469d888f05c6 0x163c28788e919ee 0x22c01080230ab2))) (q (q (w 0x5a44c9819f1142 0x1d454e814b02de 0x2e9c37c8a63131a 0x19440cfc7ed1166) (w 0x2fcc4ee88ea931b 0x21e441d84f50e36 0x23aa38dc8e703b6 0x23a438a89d906c6)) (q (w 0x10944f685290a5a 0x163c38d84eb09ce 0x76c43c82310296 0x290452444e791c6) (w 0x139c34c88e905c6 0x28b447185bd03be 0x1be426b864b0caa 0x52c0cf8a33111e))))) (q (q (q (q (w 0x3484118816902de 0x263447281db10f2 0x214408a802701da 0x2e9c0d3898f0202) (w 0x139e3f688b30352 0x16f434c8a7311d1 0x21e432a8a2d11c6 0x67c519888f03b6)) (q (w 0x5bc0a5898d11ca 0x139c2c9847302d2 0x2e9c3f688b3034e 0x1c6e269859a89cf) (w 0x244c781a501a6 0x67c27380970136 0x43c0d2419f974e 0x1fb60b681a689cf))) (q (q (w 0x84c4c6c3050691 0x276660b81fb039e 0x2d3c34589a31229 0x255421284ad0dd2) (w 0x155c26b850b1206 0x268e0cf81990ab2 0x22cc2068cab0dd9 0x7541a68351144a)) (q (w 0x1a2c38a890b0b9a 0x6640a581ad0a96 0xb5c2e188e7033e 0x24744754a33884e) (w 0x1a3c2ad869b0d4a 0x2f242128a330aaa 0x10dc473819f0332 0x170c30485bd1346)))) (q (q (q (w 0x1da4488876b1252 0x8c437c82d7074e 0x2b2c0a581db10f2 0x56c431806113b2) (w 0x240b588a10b86 0x10de0ed819f0332 0x240415381c31165 0x268e0ed8879033e)) (q (w 0x23ac52b890b0d89 0x1bd4348869b0d4a 0x2924519c8e9033e 0x25dc48883a705ae) (w 0x77c13e874b0e9a 0x8c42de8437111e 0x21e40a586f90c12 0x76c004816b1142))) (q (q (w 0x35542e188e71346 0x7840ec8a2e886f 0x238c32584369483 0x16f469544378caa) (w 0x21e4471860914f6 0x52c4478d5503b6 0x156421381db1596 0x35406b819f0332)) (q (w 0x10de21b8b071532 0x1bb437584b10b51 0x29ce34883ab1493 0x1a0253dc36b1225) (w 0x221444b83a51422 0x2a662d98680912f 0x1a1254ec3a51152 0xb8c1d18a119422))))))))) (q (q (q (q (q (q (q (q (w 0x2e9e44988a511ee 0x1a125f9c2a91061 0x29ec4754cab85c6 0x214445986ed0d4a) (w 0x6f40c381890a3a 0x1be437a815f0372 0x76c43c819f035a 0x255464d8a5c830f)) (q (w 0x163c47484d70b66 0x61c0ba850f0b26 0xc0a588a10462 0x2adc27b8d4b000a) (w 0x21e421f85570ab6 0x239c32888e503b6 0x66432a88e30c96 0x1bba0c3c437033e))) (q (q (w 0x135c24b84a719ea 0x19a433284d90c56 0x2054409877d1412 0x1a94475890b123a) (w 0x1be437a8a730d36 0x268c471819f035a 0x5bc28e815d02de 0x19542de88e7030e)) (q (w 0x155c2ad86510c96 0x1421f8d4b156e 0x67c0cc84370006 0x10ce3c58432830f) (w 0x223a21bc2a71a35 0x1a123c5c1870eaa 0x1d6c1718a5d946a 0x16cc2338d1094f7)))) (q (q (q (w 0x23944ce81df0c1a 0x21e44d1885111d2 0x15342a884d70ca2 0x1c442cc859b09ee) (w 0x61c0ed86f9091a 0x326e08280ed0f16 0x18364d1860d11d5 0x1941e883e10491)) (q (w 0x240c25684af0dde 0x153c60d848509ae 0x10342d486ec99eb 0x1a9438a86d9083e) (w 0x33de637819f037a 0x89c688c75304f9 0x28ec2e78a550f9a 0x61c37c88e90b66))) (q (q (w 0x109c3c581df01da 0x1c5434d8c6f1782 0x33dc2e1865d18ea 0x76c304860d19ea) (w 0xaa42e1865d030e 0x10dc45981c31076 0x6b43c580ed03be 0x326c0cf86f50df2)) (q (w 0x76c42888791aaa 0x43c08a8009020a 0x1e2e1718334886f 0x61e0c384370355) (w 0x1baa21bc48d0011 0xa9c5b14a3b8642 0x61e0c38d5e94ab 0x29c25b1c1db10f1))))) (q (q (q (q (w 0x192c4734a718b66 0x155a0c3c1871937 0x29da67ac46b08c2 0xe8c17188e90a1e) (w 0xf0c20287750eca 0x67c0d686f90dea 0x5bc45089930296 0xcbc515815f10c6)) (q (w 0x8c46b388e494ef 0x20ec03f86f904fe 0x76c0c388791186 0xac22188e299ef) (w 0x76c43c81d503be 0x164c2878d049a37 0x173c2438c5e9a0b 0x15642aa84271836))) (q (q (w 0x193c471890b1a0a 0x21e4113823111ca 0x28ac0b788a103b6 0x137c333862b0cd2) (w 0x230c0cf81c31076 0xe9a62fc9a30dea 0x83c68d8c5f15ae 0x199c12e8067005a)) (q (w 0x1fac05680af0cd2 0x24644bb87c70e46 0x33dc3a5874d0ea2 0x70c41d807f09be) (w 0x1bd44d18a771166 0x21e40cf81ad0df2 0x264c005814b03b6 0x218c461816f1142)))) (q (q (q (w 0x61c51581ab02be 0x83e69e88e8805b 0x238c2de81df097a 0x28ac323864911ca) (w 0x230c45081db10f2 0x76c43c807f065e 0x29de4618a2b02de 0x21441e1835b12b9)) (q (w 0x20ec0e181bf1166 0x6b437c86f514ee 0x5bc450814b033e 0x2576515815f10c6) (w 0x8c453bc64711c9 0xb4473895d18bf 0x5bc45081db10f2 0xb60c38a2b0356))) (q (q (w 0x22840ed8c5f10f1 0x1f124aeca2b02de 0x13042e786191502 0x23a425e85b30986) (w 0x28ac0ea8aab0a1e 0x351425ec1db10f2 0x238c32388e50b7a 0x22840cf895d0c92)) (q (w 0x28ac4c9816f1186 0x15fc3128b548983 0x4f42de88b306f2 0x2e2469f8a250876) (w 0xb5c1a885590aaa 0xd3c1a6850f05e2 0x130e0cf81ad182e 0xc143e2c31d14d5)))))) (q (q (q (q (q (w 0x22cc48988ea92bb 0x1be437a836f06e6 0x76c43c819f035a 0x1fc1404a2586a2) (w 0x2d5641d875314d7 0xe6452d81c3102a 0x21e40cf86f911d6 0xd444d188c303b6)) (q (w 0x1b4431d86e898bf 0x28940e98c5f1836 0x67c4ae8349027a 0x238c0f681d511ce) (w 0x143c0148d070ab6 0x228426181f71556 0x8c425e463b9456 0x238c2c7863b11ca))) (q (q (w 0x130426181f71556 0x230c431802d111e 0x52c0ed88791142 0x5b40af816f1326) (w 0xb60c38a2b0356 0x296a25ec1db0cb5 0x1be44758a57146e 0x2acc01644c1833e)) (q (w 0x23fa016c1871456 0x1b1c212855b0872 0xb5c349869b0a6e 0x1bd44758a57066e) (w 0x45c44780ed0df2 0x61c5158af70b2e 0x130e0cf802d0332 0x14dc34989590db5)))) (q (q (q (w 0x23fc2e98439084a 0x1d8c48884c31836 0x16f430c87e10fb6 0x165c08b8d3d0b62) (w 0x8c41cd847315ee 0x124447281db10f2 0x240cf81990b36 0x28ac016810f022a)) (q (w 0xd4436c44c3830e 0x28ac21c8cfa8c77 0x154c016819f0332 0x29424aec1871836) (w 0x109c4ae88e303be 0x21e437c8c1b0aa6 0x23a417180ed03b6 0x25760168117111e))) (q (q (w 0x1b1a4c9ccfb1455 0x10e42a9855b150a 0x16cc1de88e31326 0x185c30c83a10c56) (w 0x26443ee8977101a 0x295c19b875f0eb6 0x23a4171895d11d6 0x1be437a82310986)) (q (w 0x223c07681db10f2 0x23942398af7022e 0x67c0cc859b0922 0xb408781150012) (w 0x2282261c1871456 0x166c03184c31a86 0x6640768a2b035a 0x2408b888f033e))))) (q (q (q (q (w 0x414428810f022a 0x1baa261c187005a 0x28624aec6490c8a 0x181a4c9c6f903be) (w 0x2574324841f0db2 0x17044c988e30bbe 0x7e41db824511ca 0x74418e831b0642)) (q (w 0x21e416b8303039e 0x67c0cc80ed03b6 0x4540048117111e 0x15442a684f7021e) (w 0x130c28788e9005a 0x34c20fcc1871456 0x1bd44c887750806 0xef40cf81ad0df2))) (q (q (w 0xf4c2fb81d292bb 0xce40ea85df133a 0x67c37c8a5712ba 0x10341c745f79456) (w 0x257636c8af10646 0x17dc4c8c1df11c5 0xf44459895d132a 0x76c43c819f035a)) (q (w 0x166437283bd111e 0x914031823d0b82 0x3b40fc83bb076a 0x45c0cf8199020a) (w 0x153408781150012 0x130c287802d0aa2 0x1ca0fcc1871456 0x89c03285a107c2)))) (q (q (q (w 0xcdc3ad89770742 0x1634372895d14ae 0x70c0de8a2b0df2 0xb8c1de8a691166) (w 0x21440d6888f11d2 0x1a6c4ae45f7833e 0x283c19b868514ae 0x8c41d0876912e6)) (q (w 0x17dc2cc849111ca 0x28ac0cf86f9077a 0xb8c27b81db10f2 0x309a2fbc88f11d2) (w 0x18ac53c49958be6 0xcdc3af87dd0c2e 0x264c471899514ae 0x109447285c10462))) (q (q (w 0x166423984890922 0x3b40ed88790df2 0x454004819f0332 0x15442a684f7021e) (w 0x7e445082e30a12 0x28ac261850f11d2 0x61c0168117111e 0x9941388064932b)) (q (w 0x289632488e29433 0x21e447286451326 0x13dc07685a103b6 0x223c0fc88a105c6) (w 0x286428788e9022e 0x28ac26189950b1a 0x43c0c381150012 0x264e0cf802d0332))))))) (q (q (q (q (q (q (w 0x70c4598d1710c5 0x264c30f806500e6 0x21440d686eb1432 0x454004854d0bee) (w 0x16340828199021e 0x1a142d185a10d36 0x295c19b875b146a 0x13dc37c80ed033e)) (q (w 0x223c0fc88a105c6 0x143c474802d022e 0x26540c38a2b0986 0x1a1434d863a9327) (w 0x1be44b98a0f066e 0x1b742f988e28c77 0xcdc19d835103be 0x28de0ed88790df2))) (q (q (w 0x22cc68b8a5510d1 0x17e450c81d30706 0x1b6457886d50dd6 0x1d6c51a86850d36) (w 0x1de42d1899d146e 0x26542c689930c76 0x7e445082e30bee 0x13dc2a6850f11d2)) (q (w 0x6b437c86f50986 0x3b40ed88791456 0x45c447819f0332 0x214408781150012) (w 0xb60c3802d020a 0x28d430c8a0d0d0d 0x16cc525874b1502 0x15540118d32830f)))) (q (q (q (w 0x8460b41f98ab2 0x1d9c14144c393b2 0x18ee2ad8bd68bef 0x239c2f184c10b9a) (w 0x23943af89290c8e 0x23ac52b8a29066a 0x238c0ef80750df2 0x130c44782e310f2)) (q (w 0x143c47481db0a22 0xb40cf819d03f2 0x2b22260c8a11456 0x109460d868519ea) (w 0x23943ad8aeb146a 0x1d437c8a29066a 0x77c28484f70336 0x223c171887911c6))) (q (q (w 0x23a40ed85110986 0x67c0ce81f90a1e 0x13044508a2b005a 0x306c67a86dc8ecf) (w 0x8c40c34993884a 0xd444c98aeb11ca 0x223c17184c10ece 0x66c03a88a10986)) (q (w 0x142447181db10f2 0x7e428788e90a22 0x28ac016819f033a 0x1306152883a830f) (w 0x24459808b080a 0x1743bb83bd07a2 0x18f42cc8cfd0dde 0x6b437c86f50b42))))) (q (q (q (q (w 0x28ac0ed88790336 0x340c2cc4767833e 0x8c004805d00b6 0x306c67a85570daa) (w 0x1444284819b084a 0xb40cf819d03f2 0x1d9a3bbc1871456 0x2bac472865b0b66)) (q (w 0x238c0cd81db0eee 0x7e428788e90a22 0x28ac016819f033a 0x325432d4767830e) (w 0x76c0cd8aeb0b42 0x67c0ce81f90a1e 0x1dde3b38a2b005a 0x12545e28ac10b31))) (q (q (w 0x66c001808b0046 0x1ddc515819f005a 0x187c3b986ea9327 0x249a4cac3b7076a) (w 0x95c250869d0d3e 0x1994334868503b2 0x1fdc50482d70502 0x1dd43bd83bb1232)) (q (w 0xa9c3a48405044e 0x26541de83d11166 0x1bd447385e3097a 0x66c03a81ad0df2) (w 0x13dc47181db10f2 0x23ac0c3850f11d2 0x1ddc212844d0ece 0x67451581f90a12)))) (q (q (q (w 0x51a25ec19f005a 0x74c48b82cf0436 0xc741eb81c90cee 0xedc2d181910dce) (w 0x17402d85990776 0x76c4c98009010e 0x191c0c385110336 0x109467a8955097a)) (q (w 0x28ac0fc85090eee 0x6460cf802d033a 0x16c125877312b5 0x6441e883b7076a) (w 0x61c3b384bd0c8e 0x6740cd81db03f2 0x93a0c3c19f005a 0x10e4685419180b6))) (q (q (w 0x61a167c5590aaa 0x137c4c144bd8c92 0xc241738a2e8ecf 0x1dde34d86b30d0a) (w 0x358c1828349111d 0x1ddc375840d07ba 0x18bc0178bdf1142 0x199c05785eb0c56)) (q (w 0x28d439187eb0cd2 0xa043a587511232 0x75442881c911d6 0x155c2ef8bc50ae2) (w 0x16842d18cf50872 0x6b437c86f5133a 0xaa402d804500ea 0x1d9c47481db10f2)))))) (q (q (q (q (q (w 0xc00380871076 0x13dc2cc84bd11ce 0x1704472859b0a12 0x17438881870c9e) (w 0xb40ce8a2b0336 0x1be46b24439833e 0x29e436686e8897b 0x10944ce85990952)) (q (w 0x842e085df19ea 0x243278be30046 0xb3c28785090a22 0x66c51581870872) (w 0x61e0cf802d033a 0x61a167ccf50c01 0x2ac414044398ca2 0x223c45081df05c6))) (q (q (w 0x23a456588170b66 0x238c28980d90552 0x239c54a883b11ca 0x1d40ed86f916c6) (w 0x1954325809b0126 0x61c26a855909ee 0x18060cf802d033a 0x66c30084d10011)) (q (w 0x26c04b819f033a 0xb621c802d030e 0x61e0b480d30355 0x10e60af85a30b31) (w 0x166c06c86551015 0xb43288a6289a3 0x146c29585988c03 0x1c08d476796ae)))) (q (q (q (w 0x2dac0d547778006 0x2840bb81c88ef7 0x1c7c396808502ae 0x55e38380010206) (w 0x1bb454384d3030d 0x101c1b588eb15da 0x67c0d686f90dea 0x252c24589a30cba)) (q (w 0x185a0c3c02d14c6 0x61c3ba87d71516 0x11cc24588e50462 0x168c21c88510b2e) (w 0xf0c431815f0372 0x2d8c4a58a63033e 0x1c2a0c3c3bd005a 0x72c096812f017a))) (q (q (w 0x1dc0ec862d014e 0x9f4332866900f6 0x1d4c3958a0904fe 0x1bd452d88151026) (w 0x247205ec5e30df2 0x9ac48886eb0d36 0x84413e82d30e9a 0x1912396c65d03aa)) (q (w 0x1dcc3fbc6eb1432 0x25f4004848d0b36 0x6740cc8113021a 0x223c396834d068e) (w 0x2f41a88a57082a 0x76c37c86b50aca 0x268c32e8b63035a 0x21440de886311a2))))) (q (q (q (q (w 0x67c0e1883b0382 0x1954471865111ca 0x2f60168a631296 0x14ac28d86a50fed) (w 0x24246859b0b32 0x664089810d12fa 0x1cb6328834d033a 0xd243fbc6a50609)) (q (w 0x9ac00281130dd6 0x84416981fb03a2 0x70c1bc84150e5a 0x2444519472d8caa) (w 0x241c3a682d705c6 0x223c0ef80f704fa 0x8c405e88eb0e5a 0x195447285bd11c6))) (q (q (w 0x21441e283c70ca2 0x22cc0de81c110c6 0x76c37c83bd030e 0x2d8c4a58a63033e) (w 0xb446889a30cba 0x277447441878736 0x241c16b82e31017 0x16f447182310c1a)) (q (w 0x298c328865511ca 0x214407b89a316c6 0xb4468819f0382 0x8c430088e48c1b) (w 0x2d8c37c827d102f 0x268c4b687751232 0x1bd40c3819f035a 0x2d8c0168a631ac2)))) (q (q (q (w 0x1836447860d1166 0x52c06381570355 0xe9403a8047001e 0x1be413f83a104fa) (w 0xb44a58581130a 0x24641fb860d16c6 0x268c4b687750eca 0x1bd40c3819f035a)) (q (w 0x1346268898682af 0x298c0ab82311aa9 0x13420abcb63005a 0x67c0ed819b0136) (w 0x1346016894b14c6 0x134240bc81716c5 0x13460168a6309a6 0x23ac4c3c5651239))) (q (q (w 0x146c348869b0d4a 0x195429588e30b7a 0x2424685990b36 0x18040d58113021a) (w 0x24441d2814b09a2 0xb5c3a5874d12ee 0x298c37c84bd04fe 0x23444d18b631296)) (q (w 0x21443068187005a 0x67c0ab88b30382 0x28c09444bd902e 0x1d3439887270306) (w 0x351c09540a38e96 0x23ac48585650d86 0x9f40ea834706f2 0x1bd406f830b0146)))))))) (q (q (q (q (q (q (q (w 0x268c5b181ad0df2 0x18340c3802d11a2 0x70442881bd10c6 0x55c45981c31076) (w 0xb5c25e8817033e 0x23ac12880bc8147 0x10341ba837903a6 0x1b9420a40bd833e)) (q (w 0x2f41a381fb0422 0x2b8c348869b0146 0x22cc30681db05ae 0x19542de881702ae) (w 0x16740168a630ca2 0x924039898a8147 0xb44a5898503b6 0x23ac34d8986817b))) (q (q (w 0xf8450c872d0dd6 0x1da4488897d017a 0x14ac28d80a30742 0x4342cc859b0012) (w 0x1be407681990226 0x234432e894b03b6 0x6f430681870736 0x22cc0e088510386)) (q (w 0x1d440b819f02ae 0x19544718651097a 0x23aa051c02d14c6 0xd341a88379154a) (w 0x25fc488827d03aa 0x52c1d2876b0ed2 0x195447180a30356 0x268c5b18a630df2)))) (q (q (q (w 0x18340c3802d11a2 0x55c45981c110a2 0x12f403a8817033e 0xe840ea8ca68147) (w 0x2f63a9871904fa 0xd341a381131a45 0xd245548b5a8253 0xe841d282d70296)) (q (w 0x75413e874b12ee 0x268c5b186f90252 0x123440b860d030e 0xb4531894b0146) (w 0x28bc06f812e8307 0x764063862f014e 0xe841d286170cd2 0x1c643eb8a0904fa))) (q (q (w 0x203440987530e56 0x242c2b28a5b102a 0x60c1a8837911d6 0x122c472865511c6) (w 0x1ec03b80a308e6 0x214441d8817097a 0x6f40e081c310c6 0x1be437a81571166)) (q (w 0x252c531819f035a 0xb446889a316c6 0xd2203dc60d030e 0x2aa4663800901b2) (w 0x16642cb848d0252 0x1ec450816f14c6 0x6aa051c02d1296 0x89c03a83bb0686))))) (q (q (q (q (w 0x29e0ea827d0502 0x2d5c097c52b0a35 0x4a408682f9091a 0x2c720abc34d068e) (w 0x76c1e884150caa 0x298c05181571552 0x1ec450894b02de 0x6b437a8cf3005a)) (q (w 0x29c48c8775033e 0x5bc53180a302ae 0xb403d88a11296 0x29e37c8b631346) (w 0xbdc1a189830355 0x2aa405383bd076a 0x298c4c280a302ae 0x252c03d88a102de))) (q (q (w 0x1dbc0d540a3805a 0x5bc53182f7067e 0x1a42053c02d1296 0x146c37281578b7a) (w 0x2d5c2cc852b0caa 0x92c0868183891a 0x1d2403a86010356 0x103411382611166)) (q (w 0x29c1da83bb077a 0x76c37c86f50146 0x2d8c531819f035a 0x1ec450816f1346) (w 0x1c6a051c02d1296 0x5bc1da80a781b2 0x260c4a5807b1142 0xb44c28a630136)))) (q (q (q (w 0x22840b780a6830f 0x26c4c1894b00f6 0x29e016898514c6 0xeec13086510495) (w 0x76c04b8187014e 0x1ec450816f14c6 0x60a053c02d1296 0xeec130824b000e)) (q (w 0x9b4039418382de 0x16640dc81bf0966 0x1ce246877700ca 0x348c0808d3910a1) (w 0x60c16b83a900e6 0x67c0d681db077a 0x1804051888f14c6 0x5bc05381ab01da))) (q (q (w 0xb44a5807b1142 0x89c4838d5e80e7 0x1cc1da83b705ae 0x223c05381ab01da) (w 0x1ec450816f0146 0xb44a58a631346 0x23a2039c8e716c6 0x404004407b8d26)) (q (w 0x298c32580728147 0x143467d402d805a 0x16cc46e4073884a 0x61e230844a814f) (w 0x112a0cfc27303a5 0x1a451741db88be 0x16cc341430b80ce 0x13463528b0c897b)))))) (q (q (q (q (q (w 0xc7431483a905fd 0x18dc37486eb094e 0x16341d486288c03 0x29ba306c6e90dd6) (w 0xeac2cc46f58dce 0x187c37a86ed0e37 0x1b5c4ac860d0c3a 0x109460d846b16e6)) (q (w 0x1a4434780d90c02 0x1baa300ccdb0d4a 0xc6c0e9863907ae 0x180436c8af112b2) (w 0x1a94348868f01b2 0x183621584c88c03 0x19a230ec4450055 0x21c444346f589be))) (q (q (w 0x2644447472b9236 0x1d2654b88788e5b 0x1b6a3b7c2190dad 0x1cfa36dc46508ce) (w 0x1c2c3a347d7951e 0x18ac2ce8b828e8f 0x89c0a586170b12 0xf4437c83b3076a)) (q (w 0x205e130824c902b 0x404438c0990351 0x246e0b489b2920f 0x7f614c865703f9) (w 0x1be42c4878f098d 0x252e0e08cee8f1f 0xfcc4b182b310d9 0x258a4bec37707e2)))) (q (q (q (w 0x2c924c2c94b0566 0x178c44586690856 0x16c434688910ab2 0x11e444986290c9e) (w 0x1bba445c6f708e6 0x8c44549878b3a 0xfd403f878f0352 0x261c527888909be)) (q (w 0x223408083b30606 0xedc0a5816f1396 0xb0444a882f19da 0x226412f826b1756) (w 0x261443c83f512c6 0x1044205897d10de 0xe041bb894b0536 0x5ac1db440b8716))) (q (q (w 0x1472437c23d0f1f 0x1aca445c58f0a56 0x1bbc44cc6eb0a6e 0x25f611c81d29297) (w 0x6aa4c2c0990011 0x26124c3c0fd02ce 0x4f40d4498b812a 0x224d1cbbb1327)) (q (w 0x9841da4a0d82d6 0x3642cd4a198776 0x251e4a3889a9453 0x28ae45a842b115d) (w 0x22ca519c3230765 0x22646154a378816 0x2e8244cc3d70c72 0xf5c6184a4b837e))))) (q (q (q (q (w 0x296e295851894a3 0x1912531ca9b0d65 0x1bac12584b10c9a 0x92a534c95b0dda) (w 0x1bbc13286450c9a 0x29be53484230a6e 0xd3a542cc490dd1 0xfac4504a8b81aa)) (q (w 0xd3c17b8a8f946e 0x253c50c81d2952b 0xcf41bd8371146e 0x25f41dd4a97952a) (w 0x2a5419e8a97151e 0x6aa547c37b06e2 0x1702547ca8f1316 0x21e254ac5df0c9e))) (q (q (w 0x2a6e51b8a9787de 0x28dc1f6888f151e 0x4cc4b581a6951f 0x2a3c081810101fa) (w 0x25ae51b83ed07de 0x274a519c31b1465 0x84c14c440b8816 0x2b7c4a54a8f8432)) (q (w 0x99c13588a10206 0x28dc1f581f30532 0x2a96205837f06e2 0x2a94554c9cb1141) (w 0x2a964b58a3707d6 0xfac55280991551 0x7e24b5c96b146e 0x25ac54d4aa59712)))) (q (q (q (w 0x268e08189a292d7 0x74a54dc7af0b15 0x102c1bd837112d6 0x74c11c8a9692d7) (w 0x102c1b8837b12d6 0x28dc1f588a1146e 0x844c98d068817 0xebc004834f0052)) (q (w 0x25ae081805f02ce 0x112251bc2b50391 0xd3c0fa8a978cb2 0x15642aa845f01aa) (w 0x2ac608b800901ae 0x2b0643c83f31551 0x2ac4571c5dd1595 0x35c2ac80d5069e))) (q (q (w 0x27a558c1170012 0x1a42576c1f903ea 0xfac5544b2595aa 0x2a5c0fd4b5b9166) (w 0x2a5e4aa855712ae 0x255454b85290afd 0x11e454d880c952f 0x23ac46c88e50d8e)) (q (w 0x194c592869b1186 0x2b040a586f90dee 0x152c29484d70a3a 0x5b400383510ab6) (w 0x84c54b84f7067a 0x102c08b805900c2 0x45c4ab8aca8d8f 0x137c23c8b9692af))))))) (q (q (q (q (w 0x236441d88e51216 0x9cc31588e71186 0x1964329864d03a6 0x155c213895703ea) (w 0x17c37c86f70d8e 0xcf4109816d00a6 0x70c208836f06f2 0x1640d48b5b081a)) (q (w 0x34d2363c1171562 0x2b8c08b81f50cb2 0x45c19e86c70ab2 0x251e4a789468d8f) (w 0xa642088a3703a5 0xc6c560894f951e 0x56c0d486c7069e 0x102c558805900be))) (q (q (w 0x33d430246c7822e 0x36414b834e92af 0x2404e865703f2 0x45c3638755012a) (w 0x28de1f988788d8f 0x1b1e3638a979142 0x88467a86490c0d 0x110c1a7868d0bbe)) (q (w 0x45c60c81f71712 0xc6c1a74a9b800a 0x102c4a3839903e6 0xa64329824c9563) (w 0x86410989470132 0x2b0600181cd06ea 0x1564299843b0afd 0x2b54287868f0aaa)))) (q (q (q (w 0xc04c81ab02ea 0x6f41f98879000a 0x2ac469d840b1142 0x1b1c00281171582) (w 0x2d6e5b681d295c7 0x9ac16186290cb5 0x107c24981d304be 0x142c0ba8b5b0afe)) (q (w 0x2a942ab868d0a1e 0x6a40d280990046 0xd3c69d8ae3149e 0x2a6c00280030816) (w 0x1b1c5608ab106de 0x7cc54b4a9b822e 0x4fa54bc6c71536 0x2a6e2ab802b0ae2))) (w 0x126413284f3096d 0x2b5432c8c87049a 0x2a9614c864d0ca6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(22,95),(57,1094495119666118810),(61,134154512908402),(81,84122774159498),(83,8634058074443668545626),(94,8782738975626274227393163868626986),(148,101167352037514),(150,5679292589441038684265956960772106),(151,1089992620221554834),(159,977391082718494857),(171,1099011915446534322),(178,986391685037899933),(193,579422134970320682187058725038),(195,1049465171377447046),(200,1053944579064422543),(207,71333560143779537458888844),(229,222104838832168),(237,1035947225669755014),(252,8486470663288824971407),(254,55012618834602977764950150),(263,68312389450507019835555954),(291,837765199746654363),(327,869298093920878735),(359,9150666052579047956630),(372,14757656497436332810258),(373,34456489031063754745643026),(375,828762948898046099),(387,73146911988719982226849931),(389,15717511525130361974661126),(457,1116998273120780440),(459,1116994424628682904),(493,869295895300276381),(517,12416393279),(526,216059672625224),(534,225331384385924658206475870226),(537,25995004526041467670028294),(539,986402131471908998),(540,14698496157),(542,1040450275608486035),(547,977398780709625990),(557,124523196739434889154707464),(570,27506161805062804009533446),(573,8634067138824709456076),(603,71334740879533037279838348),(606,13651113095330943262770),(608,79169199677487),(609,599232499111764944048062873743),(616,1121529913046163639),(621,888879638002563292213115723846),(626,132505379938511),(627,118208238665875),(628,1094493471136465043),(634,131955691233424),(636,27506272503542194532073478),(641,134702725243050),(686,1824024375511933004),(688,826976288808761382545797021775),(763,153522700935622380045549748238),(768,1121529913650462902),(774,100949106390486919353589774),(782,4665484109443757495728421985124487),(797,118207567044679),(800,8892375593004521857169),(867,7932937722942905696319),(877,1121530461661241528),(890,111225898279992691517685777),(893,233105055793214),(897,213856219643910),(898,2941243),(899,216055242899462),(900,213308745809960),(901,222652312666118),(902,224851335921670),(903,224853617901608),(904,1094495120404332698),(905,7084382990303103352984),(906,9187577558973267247304),(907,2810167),(908,3547451),(909,8117553791813956362419),(910,3186959),(913,3514641),(914,3547409),(915,3449113),(916,3514649),(917,105565331505215),(918,126456051392551),(920,3416349),(921,3514653),(924,218256548134952),(925,220455571390504),(926,129661131472797063147208712),(927,237503102304318),(928,96218006110347),(929,3186983),(930,32038674276311596202786826),(931,164378196393990),(932,93698170950976262201860146),(935,166584602312766),(937,3547439),(938,118209782169742),(939,7626502960197297506168624367894600),(940,1058466323049431179),(942,69520060747405050101547142),(945,3547447),(946,3383611),(947,599229175598864247485581377675),(951,1121530463204548777),(953,136355885244595),(955,963870386017198219),(957,100615649869962),(958,3547457),(959,3187043),(960,3099395317538511470598),(961,218258695880776),(962,222656742391880),(963,1544791853705740358),(964,224306009833544),(965,93695994050526330485137446),(967,103366643761291),(968,837771247530205330),(969,181972664418344),(970,3023183),(973,3481935),(974,3514703),(976,3383639),(978,3449175),(980,3514711),(983,3383643),(984,3416411),(987,3514715),(989,824256598411174023),(990,792320313167227029267520159773),(991,7896026202252887867535),(993,3023207),(994,14765433011),(995,3449191),(996,69519986937908557633470598),(1001,198467486580808),(1003,38689094494810157191938090),(1004,94018982756491),(1006,3481963),(1012,1053937981860438171),(1014,120407261823115),(1016,2596428235151315392007591835336736),(1017,267427389981714209783853473818),(1019,9187582032882724921490),(1020,3039535),(1021,3039595),(1029,136904365719666),(1031,316949224232551299505336025136),(1032,8633918497494601515146),(1034,7343088989366660857008123862925375),(1035,1053946229137170570),(1036,176480206962750),(1037,2596428236360241211622221278478368),(1038,38689094508322055652769824),(1039,86321998798998),(1040,228707009282110),(1041,230906032537662),(1042,990912328303329419),(1043,2596433186609757704566984049025086),(1044,133605831188693),(1046,864786795631353905),(1068,1116976274834137143),(1079,103366643785867),(1080,96218006077575),(1087,1080959577744744497),(1089,9150422825756194070571),(1093,1089992620019769490),(1099,329424239422056211502017984732948494368794),(1100,9150675060874928357549),(1151,1094495120471548102),(1152,95667176218673),(1153,14832836817),(1154,3383655),(1155,96218006102151),(1156,2941231),(1157,136354877808745),(1158,8486340029205837258813),(1159,846779546229465235),(1160,3449209),(1161,21270102383926277783852954447620988960),(1162,1117012018828288152),(1163,119311441690777),(1164,3383599),(1165,120407261913235),(1166,13872496542763753201752),(1167,227057741840446),(1168,2596448042192239092483072089964566),(1169,38690090862203211029659704),(1170,316949223900487379383126261798),(1171,3099395317540793450536),(1172,3481959),(1173,1914086473058533414),(1174,38690090808160015501213752),(1175,316949224343254281396377288766),(1176,14764908605),(1177,202868486029374),(1178,116562259992721),(1179,4021867631414115401768),(1180,91277699689437103546294314),(1181,1094478076094898346),(1182,792320314938127972791786790944),(1183,235304079048766),(1184,38689094494807957900247062),(1185,8855139778499468304443),(1186,133603280773267),(1187,105565599940671),(1188,968386083359498375),(1189,1117025764334076084),(1190,91277847263391892245962766),(1191,3752691487986479014140352113344654),(1192,1094477525801844870),(1193,11437526296992653131814),(1194,118211527385238),(1195,9150634525731381903510),(1196,837771247731761298),(1197,16375980203),(1198,75264635255000071962632344),(1199,1121523864993988761),(1200,136905506832562),(1201,106115288629401),(1202,1121530463808848073),(1203,118208238657678),(1204,113811198836890),(1205,64986662719836433367130265),(1206,96718788228420168709439520),(1207,1085473625417785504),(1208,2744623),(1209,3449143),(1210,2842939),(1211,3416379),(1212,10537361542),(1213,120959232483488),(1214,842272098110234792),(1215,3481903),(1216,2596309380213084943215205592334350),(1217,80273946493006),(1218,96217066496138),(1219,102814606057614),(1220,9597206574),(1221,11745247375),(1222,73146875104243433853862034),(1223,14698111110),(1224,126447528566823),(1225,977382834233852046),(1226,9150643522483464396954),(1227,38689094494803559316766734),(1228,2810191),(1229,106114617548960),(1230,14832853192),(1231,136352327213111),(1232,136352328237113),(1233,7933045809333962743950),(1234,869293696008708268),(1235,113810192154763),(1236,113812004143243),(1237,869293696008708264),(1238,213310893555784),(1239,869293695404605486),(1240,869293695941542048),(1241,87971266240659),(1242,102815075868819),(1243,136905506881720),(1244,106114953126063),(1245,869297544769192109),(1246,106115422896282),(1247,842270997189091467),(1248,120409073827982),(1249,842269349062525062),(1250,842267148361449518),(1251,864771402401169472),(1252,102814740201606),(1253,12550627462),(1254,96217603424395),(1255,102816082477195),(1256,12214345791),(1257,12886392895),(1258,113811198787734),(1259,1085473625686343855),(1260,599232499111764944048062873734),(1261,18136064257745605194104854),(1262,136905506963634),(1263,120410952958099),(1264,3383631),(1265,1896072624640409638),(1266,136905507012824),(1267,136352327802993),(1268,16644964481),(1269,16644571265),(1270,133605831123122),(1271,1544791853705510950),(1272,257522661479598424338324570134),(1273,1085473625686253728),(1274,132504104575136),(1275,990912328639307915),(1276,8486484121853924925523),(1277,8929260079443331440723),(1278,8929206021953145167936),(1279,13208413754460270542886),(1280,121508115734677),(1281,128650578813027),(1282,869297544702107818),(1283,842274297670189203),(1284,3481969),(1285,792320313167227027617648738321),(1286,102814740267142),(1287,3449203),(1288,1418697662014308402),(1289,118208037339289),(1290,8634062630277010899082),(1291,70730241067212230855090314),(1292,102816283992218),(1293,8486484158686758821927),(1294,986406530055766216),(1295,41376927422658410936198717563786805270),(1296,12655042961844489355320),(1297,102816753819802),(1298,1974374),(1299,101716906614956),(1300,986399381082292371),(1301,8486466149785069477952),(1302,7121280982050149761170),(1303,1918659564040838266886),(1304,32340684347767820887670790),(1305,102816753819818),(1306,3416435),(1307,11677458491),(1308,91277847263391892178780174),(1309,129754990026931),(1310,1616856045618741330),(1311,977380085656101010),(1312,31131758528153741401669642),(1313,284744949599716521441556217878),(1314,2973999),(1315,120960977617083),(1316,1098998170074448028),(1317,84122707042439),(1318,13208332681418425950255),(1319,113810192121991),(1320,8929066404873380405418),(1321,1094498968963571890),(1322,6490688019973144353109767635599385),(1323,136350246838327),(1324,792320315233275877971072516128),(1325,995415378779332754),(1326,1878064824006098994),(1327,153522700935649406041897353242),(1328,120410617757896),(1329,9150688575525389566132),(1330,116009215410323),(1331,1117027414004408500),(1332,1099006964556718218),(1333,91276814245717717129936913),(1334,916185044975410292786373419106),(1335,1053959423410921610),(1336,11621966739224950030378),(1337,604188189753717385469403299995),(1338,15839494325),(1339,1974378),(1340,1117025764334338260),(1341,11474397294631538090039),(1342,94904919870141509616984090),(1343,13355929156954310008879),(1344,3416427),(1345,2974007),(1346,16376365229),(1347,1103514963975757970),(1348,869298094457880745),(1349,824250001677009043),(1350,35063092006408789468790858),(1351,833262149740863630),(1352,120409074057386),(1353,13892731023),(1354,1089998668676251814),(1355,9150553436746820280383),(1356,13651113095330943262802),(1357,5050852365374812762992500056113287),(1358,4126065296593937667808633925267422491219148826),(1359,83568722632727),(1360,134155184119995),(1361,1080943079768596527),(1362,186346119749537848113404523533037666514469472359776394),(1363,9150449786876590481433),(1364,10402971706),(1365,118211594215559),(1366,121510599164104),(1367,936862535503896711),(1369,120410952851598),(1370,134704738697353),(1371,968389382498336903),(1372,100616455241779),(1373,9150449853405299318936),(1374,7084387452663326171179),(1375,121510196502728),(1376,6863022061967673188415),(1377,8634112159971199967296),(1378,13245041498890371907606),(1379,1017933926738837618),(1380,136904768684149),(1381,8486326530506415587462),(1382,8486326528306452783238),(1383,106115020226720),(1384,8855306449626147848336),(1385,15436898479),(1386,1859759),(1387,17833685210871661313736710),(1388,74960522106096258303393944),(1389,87971266175115),(1390,134156726853683),(1391,1094477526070509718),(1392,1094477526070542490),(1394,869297544030929050),(1395,106115221528736),(1396,15839469781),(1397,129207314784410),(1398,35727262202822991638791025948517023878),(1399,1121530462063894697),(1400,136905573990569),(1401,118211594494102),(1402,8154384215269987958920),(1403,120410617782426),(1404,1094498968359362743),(1405,38689094629935189986885658),(1406,316944992291134308760995618878),(1407,130304812941480),(1408,103366643826845),(1409,120409141239986),(1410,70427603630808318149271692),(1411,1040449725315375251),(1412,287236849347507371761057022026),(1413,84122707042446),(1414,1099011914909311159),(1415,120407261945998),(1416,133604756594739),(1417,693638465322098827),(1418,102815746965565),(1419,136902151184556),(1420,8966176068551893532811),(1421,869295894494970001),(1422,1035925232752582790),(1423,100616656593031),(1424,316949224232528778208664404024),(1425,10335993889),(1426,134156727500975),(1427,8966176068551625236614),(1428,38689094494810157191938074),(1429,38689094494809606832078874),(1430,316949223531480426020239458329),(1431,118761685926023),(1432,106113609965617),(1433,1049444827861950624),(1434,972865490711117959),(1435,1085473625686343849),(1436,15975159621249294188566),(1437,8486475169637500305608),(1438,8486470663288825380953),(1439,8486331036855090659496),(1440,13208413754460270772294),(1441,824256049930616982),(1442,869295345343209638),(1443,950360688727310483),(1444,1121529913046130869),(1445,1121530463808970968),(1446,136905506963666),(1447,136905507045596),(1448,1080992019110232231),(1449,891425031574052344718489616454),(1450,130871532991395295157149734),(1451,986403780672577675),(1452,1049444828667314345),(1454,120960038035644),(1455,10738647179),(1456,827009236169686802115452338255),(1458,101167352135815),(1459,1121530462130938039),(1460,16107184193),(1461,12282159242),(1463,190773858123838),(1464,981904030141407383),(1465,9003105606939157643476),(1466,1053937981860438159),(1467,38689094508322055384334368),(1468,1085473625149415592),(1469,134156726722611),(1470,2454453832017956928785391987032082),(1471,8043618171440365387911),(1472,133603012305043),(1473,129757137608891),(1474,828762948696940713),(1475,1094492920239800467),(1476,1040449725516931207),(1477,118207634555014),(1478,1508769654561849426),(1479,100949106390483070995275783),(1480,34759974995184208725999622),(1481,106115489857593),(1482,17780534069267299817583672046115242063),(1484,869298093719552153),(1485,198463056855046),(1486,1544798451580813394),(1487,2332744531810993868252225357930575),(1488,87970997739655),(1489,120960977551547),(1490,113811735707783),(1491,40213893416909664665295346865459920922),(1492,72542670448848202592682128),(1493,1085473625619144864),(1494,1099010266179010764),(1495,120960977551387),(1496,1121526064285843656),(1497,594269556353898501132059508880),(1498,1035943925054292115),(1499,103366642786331),(1500,968389378673074311),(1501,118761685926041),(1502,14832697501),(1503,200664362090536),(1504,8929206035155875692742),(1505,1085473625686147217),(1506,118211191816345),(1507,869291496448458905),(1508,133605831139541),(1509,972895730301067417),(1510,133605830860978),(1511,133605830877365),(1512,12953518237),(1513,1012735900909727103666564030482),(1514,1067481768373346442),(1516,198465338834984),(1517,1040450275608510665),(1518,1058466873409224843),(1519,106115422830746),(1520,8966113030801762697370),(1521,1040450275608019079),(1522,1089975025887764626),(1523,73146911988722182323912850),(1524,8929066404872709161106),(1525,11437787504121840328726),(1526,133605830910133),(1527,846779545692643467),(1528,1058449279075721355),(1529,6862837375892594237487),(1530,828762947153215635),(1531,846785747288966696202599587919),(1532,1053958323832209555),(1533,73148646126798443791212718),(1534,103366958029716727928578070),(1535,70729097265498520244568235),(1536,8929206035155875668169),(1537,8929264583050610270409),(1538,1666447868389384242),(1539,70730278001249820706291850),(1540,599233709292125307270466224332),(1541,1094477526137757862),(1542,103916399657128),(1543,53173582278458661815130482076100788256),(1544,972895730502123655),(1545,1121502422705299632),(1546,134156593627341),(1547,8929061901822569136274),(1548,8929264565456209068167),(1549,136903762043084),(1550,1040450275608289415),(1551,136903761952921),(1552,1121502421899804825),(1553,103916265373864),(1554,1121523865061171353),(1556,136904768413877),(1557,129207381745837),(1558,136903963140277),(1559,8670987649120252567739),(1560,8929070911221921120426),(1561,16242270435),(1562,38689906390261073732845630),(1563,842273746773524627),(1564,1121529912375042229),(1565,1121523865061089449),(1566,1121523315305275561),(1567,1121523865061040297),(1568,136905640738984),(1569,1094498968963268755),(1570,1121529913717514440),(1571,8892393620597372199057),(1573,130306826453197),(1574,1121529912576647383),(1575,121510263660744),(1576,1094478076094898330),(1577,1121529911972421813),(1578,120409141239978),(1579,75264598451599862023159995),(1580,134156593365165),(1581,9187573055922724569288),(1582,9187573055922657452232),(1584,869297544769175725),(1585,73450729886136926427529384),(1586,195166803951656),(1587,113809990828177),(1588,1080992019110232241),(1589,136904768422005),(1590,113810192154769),(1591,1121528264047395029),(1592,134156190711981),(1593,1121526614914212056),(1594,8929206035155875651785),(1595,106115557064872),(1596,12953559208),(1597,995415378108162204),(1598,1842034374364004401),(1599,106115422896298),(1600,1121502422705299616),(1601,121510599155912),(1602,1094493471136735379),(1603,1121529913046393045),(1604,851282596369686674),(1605,106115489988765),(1606,101167352135833),(1607,13355924648406880313355),(1608,1089990971155439762),(1609,3039575),(1610,1117025764669882573),(1611,1121523315305160857),(1612,100067437764751),(1613,1695856),(1614,1080994218402029740),(1615,103367400751576146292432918),(1616,8965964399367460831366),(1617,100616052621459),(1618,12802319643320634392602),(1620,136903694680245),(1621,13651113095329265180727),(1622,1121530463473434833),(1623,133605428265141),(1624,133606502006965),(1625,2974031),(1626,15975159623998677270554),(1627,70730278001255868624650444),(1628,134153036505261),(1629,106115490054193),(1630,100616052613262),(1631,113810192122001),(1632,104575551798932480008347677),(1633,931005870027791523546487750760),(1634,116008611299462),(1636,118207835914375),(1637,972895730904776839),(1638,846779546028163211),(1639,9150404751430072582169),(1640,1058448728715903115),(1641,1747432393037717551),(1642,1819489987075645487),(1643,120410617757883),(1644,102816485294234),(1645,133605831155925),(1646,102815746990234),(1647,981904030141407378),(1648,1094478076094881962),(1649,869287647553724561),(1650,869298094323531929),(1651,1094478076094660755),(1652,1121529913046163637),(1653,106115221553297),(1654,103366643761299),(1656,8006855307475160670265),(1658,128107534688406),(1660,7933036814230610911367),(1661,120410617741466),(1663,1121523865061097589),(1664,1103514961828012178),(1667,972895730300936330),(1668,98416425296010),(1670,255045269358192319330250965014),(1671,15975159617400802197518),(1672,15975159617400802197542),(1673,941365585442832528),(1674,986406529988247702),(1676,6899906535768877908119),(1678,73148055835491134084399250),(1679,118207634620554),(1681,98416425255046),(1682,986403230916870298),(1683,8966135548799832473746),(1684,75262458390573988053221520),(1685,124258908258418),(1686,1925222),(1687,986406526632673414),(1690,8486470663288824971398),(1691,69521315270132641979064454),(1696,18438037404183536125165574),(1700,14429642890),(1701,968391031765778567),(1702,968389382498336911),(1703,968361890613936266),(1704,11179006164834193850394),(1705,128646820257835),(1706,1695850),(1708,128655343083563),(1709,14832853020),(1710,1630427866859126826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b546438499096d 0xb54279826b0ca6 0x57c0c2843b154a 0xc0e48a9b0312) (w 0x61604c81a90356 0xb562aa86d10d1d 0x143c0ba81bb0309 0x193432c8ad505aa)) (q (w 0x26460b81ab0352 0x2a5c1bc894703e6 0x1b1c00180051582 0x22820c2c40b022e) (w 0x223a24cc88f07e2 0x61424c44b787e2 0x13ce55481a48933 0x34d2363c9e1098d))) (q (q (w 0x11e42624a978cae 0x139a558c4df154b 0x17c1264ac182b2 0x34d2126c1a7151e) (w 0x2a3c0fe4ae38a26 0x69c08a89ca96b7 0x139a5b1c4990352 0x262c5b144e782ce)) (q (w 0xec25b1c49909ce 0x10441c7831b0646 0x9040feca8f03fa 0x45408b81990012) (w 0x262c5b184990816 0x2aac0148d1c96db 0x2f5e0e1883a972f 0x253a613cb6313a6)))) (q (q (q (w 0x7cc1a7831b075e 0x5ac0ae8c270012 0x102c4c58b6d0356 0x74a4a7cb630932) (w 0x103419181c907aa 0xd3c10982910762 0xa541db43d585ee 0xfb4419840d16db)) (q (w 0x6ac04883d5105e 0x2d8c4a78167021e 0x6aa1eac4990816 0x309e08a894f8132) (w 0x242888a171565 0x90c120816f184e 0x43c14a81aa942f 0x904624cc270012))) (q (q (w 0x7cc1a74c5f8932 0x28420581c8994f 0x11b409f4cc787aa 0x205209fc5570056) (w 0x13143cb87b11502 0x239a40ac6f908f2 0x230c472881509be 0xa4c09f842711b2)) (q (w 0x90c050864d0cb2 0x2424c8a1707aa 0x6640b383af198e 0x12641208c5f0336) (w 0x20565c581aa827f 0x90409f815d1891 0x26140d4413f8932 0x9042738984942f))))) (q (q (q (q (w 0x90409f84e71a9e 0x1d540fe413f8932 0x7f6001816b012a 0x24613815d0391) (w 0x2d8c0fe83d50142 0x26162058499027e 0x2404c81f30531 0xc0c3688a729717)) (q (w 0x28cc1d98529072a 0x2b5455580291a0e 0x309c547829902de 0x2e2c20681bd0132) (w 0x2d8c0fe89850822 0x312609f840b0932 0x31245ad819b076d 0x2614208840d1716))) (q (q (w 0x126409f8b6303fa 0x103467649858816 0x261424c813f16c6 0x145768c369717) (w 0x7f41ea80a113a6 0x6ac04e813f16c6 0x2614087849902ce 0xeea0fec40b1716)) (q (w 0x59c0fe83d581b2 0x4fe24c813f130a 0x21e40fec3ef1165 0x22576c13f130b) (w 0x2e2e0438b638116 0x6aa624c38303a5 0xfd44474c5f8046 0x4fc1bc8cc790f2)))) (q (q (q (w 0xc0c1da4cef95da 0x33de04f81aa99e7 0x45462f4cfd9a46 0x1264437800898bf) (w 0x33ca437caed081a 0xdbc0e94a239446 0x4fc4378cc706ea 0xbdc663486f95da)) (q (w 0x12644378167076a 0x21be576840d027e 0x299c2bf85310dd9 0x2cbc2ac8adf08be) (w 0x9945c14cf39556 0x107c1d985a903a6 0x14a428e857f05f2 0x1dcc3764d03800a))) (q (q (w 0xa456f834f1116 0x33cc681855718be 0x454002837506de 0x33bc09f840b198e) (w 0x21bc576840d037a 0x1dcc5344cf38932 0x317c1da8559132a 0x454679816f18aa)) (q (w 0x1264206886f0006 0x1baa437ccef15da 0xe5416983270cde 0x14a428e8adf072e) (w 0x840b785590aae 0x6a40d2808b0046 0x33ce10c84e7022a 0x5ac0d3805b076d)))))) (q (q (q (q (q (w 0x340c67980089a07 0x4fc20583d10832 0x21bc2738cef15da 0x19242de44998932) (w 0xc0c1dd486f8c8e 0x69c68483b495db 0x33ce12f81d299df 0x1a943754d058432)) (q (w 0x342e2d988909a13 0x2c405b84af00e1 0x340c67740718116 0x52451f8140816f) (w 0xa6251fc101006e 0x105a677c419075a 0xa245194d178796 0x348625886449a37))) (q (q (w 0x34c637686eb0486 0x502699c3d30765 0x262c6634d398436 0xf2c17983b09a77) (w 0xa1c15982b903a6 0x68406889bc850f 0xa1c20c43b182ce 0xa1e04c80950012)) (q (w 0x22ca69dcd3b034d 0x28cc20b4d3d87da 0x26414c89b90796 0x34fc1448cee9a7f) (w 0x331c04c81a9004a 0x5ac00489d31a76 0x274c1d88cef9a76 0x1c5328a148763)))) (q (q (q (w 0x331c1e8828694cb 0x274c1d88cef02ce 0xec61c4841a850f 0x33be3758d210dd9) (w 0x23414c4d21864e 0x313a046c2bb03d6 0xf5c1d94c4f8a6e 0x1b642358b509a77)) (q (w 0x1a9428e4d3f8dae 0x351621184f09a87 0x13126a3c5e30cc9 0x5926a7c5431332) (w 0xf4420a416587b2 0x1bac62786ee9aaf 0x19dc3248604989f 0x1ac41e986ea9abf))) (q (q (w 0x358e1c48d569ac3 0x355a6b2c02d1031 0xe2436b4d678592 0x35ae23c85889ad3) (w 0x17226b6c4ef0849 0x142244a3d947a 0x337a6b7c51d1782 0x11ac3034d719836)) (q (w 0x1852369c6d30442 0x25c41404d738462 0x2ef41f386f29aeb 0x35e61bc83469aef) (w 0x35ee32586550c05 0x24ae2d9892b0df5 0x106a6bec40b0289 0x6140d4834d0516))))) (q (q (q (q (w 0xde436e428b822e 0x360613381d29aff 0x1b6420b841b0656 0x15944284d8386f2) (w 0x23426c3c8eb1b0b 0x156c6c18d870516 0x106a145c4b70736 0x362615c8d8386ea)) (q (w 0x328a145c4b70516 0x22ca545c10d1516 0xc12145c3eb0516 0xc843458d8b81b2) (w 0x363e1f588b29b1b 0xde46c8cd8711a1 0x230c3ce8ab09b27 0x17343e588e51076))) (q (q (w 0x155c1a6842703aa 0x23ac46885e3030a 0x156c6c388e311ce 0xf840e941858df2) (w 0xc846cac4151563 0xd246cbc1e9051a 0x6141bc8b67069a 0x19642ad81c30332)) (q (w 0x61632b864d0ca6 0x6126ccc321068d 0x363c14584b70736 0x4fc6c9418591b2) (w 0x263c0f9834d027f 0xa2c25b81850332 0x118459d41859b1e 0xc843fb428b8aa6)))) (q (q (q (w 0x25406c80088fef 0x1d5461385550692 0xa5c1a64d93822e 0x36526cdc1ab052f) (w 0xd1c0f486b1051a 0xe6c6cd810d0fee 0x4fc6c98d9116ce 0x156c25b8d8f030a)) (q (w 0xacc1f08414827f 0xc126c9c1d3030b 0x36561a6834701a2 0x4fe1f9813f10f1) (w 0x99c194821b03a5 0x35f40a484170836 0x251c43681c10206 0x74a436c40b0ab6))) (q (q (w 0x40c6be8349063e 0x106c15982b90ab6 0x22cc447840b0382 0xfcc1f5839b10da) (w 0x1a1a09fc13f07e2 0xc7e2808c9f1926 0x1b721f8c9cb0ea9 0xeea436c55308c2)) (q (w 0x43450349478522 0x324e4e581aa940f 0xed41db82411a45 0x2de61648b789afb) (w 0x366e16082c703a5 0x367620f84230af9 0x222a5b8c54d16e1 0x71c671488b81ae))))))) (q (q (q (q (q (q (w 0x36166c288d099c7 0x327a320c4ed0c81 0x4045254c9f8b56 0x329e08c8ca69497) (w 0x30022b0c5ad0ac1 0x16b45fb4c0188ca 0x33c61fb8cf097ef 0x21b244cc1d11131)) (q (w 0x1460c486d8ae2 0x209e2d688269833 0x28fa52ac3ed14a9 0x5a45324a3f839e) (w 0x24be37e892e94cb 0x244a6a7c5af1a9d 0x16bc5ca491387de 0x2f61f980bc972b))) (q (q (w 0x2a5a63ac57118e9 0x16846174a978cb2 0xc1e0038306985f 0x28fa52ac70114a9) (w 0x16b457e4a3f800a 0x2e7e2d78b9e95fb 0x1912489c7011225 0xe5c6304d9f84ca)) (q (w 0x1842c884969b43 0x2ee600f8bb89b47 0xa626d2c1f3182d 0xf7420b4817902e) (w 0x36a615c8c769b4f 0x2dfa6d5c5b30b95 0xe5c20a4b7f8006 0x36be32688789b5b)))) (q (q (q (w 0x36c61b783dd0829 0x17326d9c36f0829 0x4341774db58856 0x36de4c781aa85df) (w 0xd2400480d91a69 0x3541824db98932 0xc1400281fa9b77 0x36fe1f98dae9b7b)) (q (w 0xd326e0c4490aad 0x1a9436b4dc3803e 0x371e3528d3e9b8b 0xdcc6e4c37d03a5) (w 0x37360ac8ca29b97 0x36ea6e7c1f51a7d 0x36ee0d583490642 0x365451b81e91561))) (q (q (w 0xcac25b83790736 0x336c2be4dd18d4a 0xd340e781171b2a 0x195c56a8dcf0c06) (w 0x21e46e9c6d708d6 0xe6c0e08dd116ce 0x106c25b837907e6 0x12dc6df83791826)) (q (w 0x37566e7834c9ba3 0xfae1f58dd11165 0x27be21589ef17ed 0x17224f8c6f913e1) (w 0x1f1c48e85430cf6 0x13243cc89110f4a 0x23a446884df0856 0x242c41d898911d6))))) (q (q (q (q (w 0x1d409f83f30df2 0x19ee6df88e687e7 0x2540d3805f0531 0x178c5108546923b) (w 0x288637c86f70856 0x247450b8b6b096d 0x2c8248ec4b71516 0x10ac26286630c16)) (q (w 0x20ec47288d109be 0x203440989e11412 0x1be437b85e30d96 0x230c1f5813f11d6) (w 0x1964329865711c6 0x12641a881c30cf6 0x205a409cd8f123a 0x204c1a68415033a))) (q (q (w 0x194c6c784b70736 0x182c5a04813923a 0x1e6c4948663098a 0x10ac2a387a71412) (w 0x23ac47288d109be 0x1be437b890b1186 0x238c41d83eb027e 0x17c0d5875501da)) (q (w 0x70c40980950532 0x363c25b867b123a 0x182e32c86530cae 0x328a177c2ef03a5) (w 0x363a331c10d17ea 0x56c0d348138836 0x247602c8008902f 0x7a4409836f1361)))) (q (q (q (w 0x204e6c7860b096e 0x230a492c6f71249 0x20ec26f8a178cb2 0x204c6c781c31643) (w 0x36e26dfcdbf11ce 0x1e226e8c10d000e 0x23a45e9854309f6 0x2e043ce87a90e7a)) (q (w 0xd443e584db0242 0x10ac49285cd13e2 0x238c42888c311a2 0x1be437b88eb1216) (w 0x374405d84b7027e 0x7d40f981d507d6 0x363c0e084b70c16 0x196433d8dbf1026))) (q (q (w 0x14744c7875497a7 0x155c6dc8529012a 0x7d40f981171a6a 0x263c210851c9b73) (w 0x34d46dc87550892 0x244688095022e 0x12dc30581f503e6 0x36da6dccbd30cb2)) (q (w 0x27bc4f888d901da 0x230c47483f30856 0x36e429d890b11c6 0xfac0fa81d5027e) (w 0x19ec25b860b03e6 0x204c6c781c30cb2 0x1b0c29189ac87e7 0x2034381873d0a86)))))) (q (q (q (q (q (w 0x3c407a81210f52 0x24943e5890509b6 0x10ac02289ff13e2 0x238c42888c30012) (w 0x3c637c86f71216 0x1ce039899d1049 0x36fc0ea813f01e1 0x7041f58bd30cf6)) (q (w 0x19640fa8d8f1026 0x23ac25b860b03e6 0xbc46c940f187d6 0x7a424c81170692) (w 0x12dc1f98d8f0c16 0x692078c0f111a2 0x3c451b40f58206 0x1f603e80ae81e3))) (q (q (w 0x3652090cbd90bd9 0x6f41ed43eb8422 0x14089898c87b7 0xfce6ca821103f6) (w 0x2226dc1130011 0xbbc2f6c12903e6 0xcae19586d685df 0x3c46c782bd1641)) (q (w 0x137c461460b946e 0x1784614467b9076 0x1aa46e783468e7b 0xdbc4dc47cb85e2) (w 0x28dc07884b71b1e 0x20960868bf49027 0xd1c3fb8dd316cd 0x1c32e839b051a)))) (q (q (q (w 0x5b425b81ab0206 0x3c46c78a37012a 0x12dc17788eb1026 0x363c15c82b31026) (w 0x2342177c0f1146e 0x23a43fbc8d9193e 0x282439e8668920b 0x4fc37b89050f4e)) (q (w 0x3b4177860b0536 0x12dc32e87cb022e 0x28dc15c82b303a6 0x23ac6c7881301e2) (w 0x1cf619081d285df 0xd341a488eb1b9e 0x363c15982b905de 0x28dc07884b71026))) (q (q (w 0xa341a642ef8cba 0x28dc07884b706de 0x28dc15c82b303a6 0x11e42c547cb81e2) (w 0x1f2e3e58d8e9027 0x230c4718bfd11a1 0x1e8432b86590df2 0x4fc37b86690fd6)) (q (w 0x182c51b80f10536 0x12dc3e5811701da 0x12de32b88e2827f 0xbbc09f85e3146e) (w 0xbbe23c8618827f 0x363c15f813f11cd 0x1552078c0f1146e 0x11bc020413f8a5a))))) (q (q (q (q (w 0x1be63f483b48c17 0x1f2e1e581d1140a 0x1bba3f4c2c91511 0xdd46ab49258c7e) (w 0x18fc5318c58931b 0x318c1088c0a935b 0x1be037827293df 0x27c614c833d0765)) (q (w 0x105251bc2ed03a5 0x2a261e58a05050a 0x10523b8c73b0ee1 0x1b12590c3890572) (w 0x28a41da4bd38bc6 0x37c1854a2982e2 0x6060c0817f01ba 0x2cba5fac50f0d1d))) (q (q (w 0x12445ab4bfd8a1e 0x30ce619862896af 0xd22631c0270699 0x363e17c8c0b004a) (w 0x940f68a370691 0x34860e88d209b27 0x36de3b9888b0dd9 0x15542ac845f1559)) (q (w 0x8fc49d88989b73 0x163c28c4dbf879a 0x252c64e86b29ba3 0x846e14dd399de) (w 0x119c23286dc9b87 0x374c135894a9baf 0x31ae63586829bb3 0x24826edc4730b35)))) (q (q (q (w 0x24861b1856501ee 0x31226eec2e3066d 0xed2624c6d71ad2 0x18c3884d6987a6) (w 0xe3c36c4ddf80be 0x378e5fc86929bc3 0x52c27b8a11074d 0x284607885990b2a)) (q (w 0x74a6f2c23919d9 0x22226f3c3230426 0x4a46f4c8c503be 0x28ba6f5c1d50c92) (w 0x2940be80df01ba 0x25fc399828300ee 0x3c41d2876b0eda 0x129433b4077853e))) (q (q (w 0x29632384950c7a 0x267437286db0ced 0x54446085990dce 0x21346f580770296) (w 0xef441a83b10382 0xe2410083e310c2 0x21cc118800b014a 0x17ec32388c70c9a)) (q (w 0xf841ee81d30592 0x10ca03bc3d1113a 0x114424f85410a46 0x185419d86870d06) (w 0x283c2e785cb0c32 0x1da449487dd12e6 0xb8c2d983a10ed6 0x23142de89dd1196)))))))) (q (q (q (q (q (q (q (w 0x7b40f8888905fe 0x227446380f103aa 0x52c6a840a58016 0x1dc6f581ab04fa) (w 0xd400b801901e2 0x227411880a5044a 0x191c463864d10e6 0xe2416483bd07a2)) (q (w 0xf740e980090bf6 0x213441a81af07c2 0x2941128037006a 0x2432688730462) (w 0xf8c430889d077a 0x17ec32388c70712 0xf841ee81d30592 0x19d436b401987a2))) (q (q (w 0x1a0a03bc4150dd6 0x2962d98d730ff6 0x1fe413e40dd85c6 0x310403b41f18d06) (w 0x1de20a82c3166e 0x36ec0ff429f98f2 0x15f401f810f044a 0x13b404f81c1000a)) (q (w 0x13943268dd7084a 0x1a9435786490cee 0x1c36b86dd0dc6 0x17ec1d883d1000a) (w 0x7fe14f82c900ee 0x2362219c0f10fe5 0x34d2252c8c308f2 0x1960018065033a)))) (q (q (q (w 0x2408a8c5f0ab1 0x196692851d00ca 0x14740ba80031a69 0x25dc51a8a9c833b) (w 0x77c2e3889689cb 0x1d2c3cb82830992 0xfd444244e589ca 0x1fc272467581e2)) (q (w 0x1b6e33a88a31062 0x139403f8a991085 0xb8c50844e58cea 0x283c272889111e2) (w 0x13dc36d83a50ed2 0x2282272c6750b2a 0x2e9c01684e50462 0x5b427b80190cea))) (q (q (w 0x66c6dd819d0b2a 0x12bc032814b0332 0x92443c84f10afa 0x13646eb8d130dba) (w 0x1abc32486770c9a 0x1b5c34d86e50dc6 0xf441de81c10c96 0xec432383e307c2)) (q (w 0x37140ff82c900ee 0x109200cc29f0bf6 0x1abc33b8dd709da 0x17ec16480770dc6) (w 0x17ec00c86d7053e 0x18fc0e94019853e 0x19600c83890706 0x77c6b98a830669))))) (q (q (q (q (w 0x1de17183f50b66 0x17bc24f85230fa5 0x1a1c34184510416 0x9f42e585cf0c32) (w 0x25fc2d9823100ee 0x28d43af87dd1252 0x77c17183350eb6 0x2c5c00c407787ea)) (q (w 0x7fe1e886ea833b 0x16a214fc6cf18b1 0x12ac5d586af037a 0xf8437586cf0cee) (w 0x1940ce82c30032 0x288c06c8a14895f 0x31540b7823d076a 0xde4323864b095e))) (q (q (w 0x6741f08d090032 0x93c03744af80ca 0x16cc17188a480df 0x232a272ca1f0d0a) (w 0x210c118828300fe 0x28d427288f71152 0xce43af875b12fe 0x29ec6ee44e583be)) (q (w 0x223c27288a311e2 0x6ac2cd80ed09ee 0x19d4028805709cb 0x64403184e48db7) (w 0x19d413a86db04e6 0x1bc0b6864b0c92 0x9d40e181bd0b52 0xb0c20c86770956)))) (q (q (q (w 0x1b3c36886af0c8e 0xde41a886eb0d36 0x6741f08d090032 0x6462578daf00ca) (w 0x12be44282311125 0x6741f081910ddd 0x3c43c5406580ca 0x9fc4b884c68323)) (q (w 0x1396688873e833b 0x23fa36dc50f1a29 0x23fa3c5c46108d6 0xa2a3e9c45d08ca) (w 0x174c0688009091a 0x20a45fe88ff0d26 0x1e2c2128c830a6e 0x165c57b86db0e22))) (q (q (w 0x1246a047f38a1e 0x104a3fcc28104fa 0x70c20c441386a2 0x210e0788b288ff7) (w 0x254c2e5869b15b9 0x24444b987c70d8a 0x218611f893a909b 0x1012439c01f0349)) (q (w 0xb8419d4897854e 0x23c635889ea9153 0x24fa47bc6ad11d1 0x1fc41d4971805a) (w 0x29ee2808caa9423 0x67e02d8051033d 0x131c215847911d9 0x20b445c4a838992)))))) (q (q (q (q (q (w 0x77c4764a999546 0x2a76140894d1126 0x23f2168c21905a1 0x2dda551c7010dfe) (w 0x194c1234add86ba 0x1a4a123c629185e 0x281c2f64b2985f2 0x2b54313824a966f)) (q (w 0x2aee0e88aba96ef 0x247a5d3cca50b11 0x2dc0d24bfd805a 0x2022617c15d016f) (w 0xaec0e94c5f98fa 0x41c1a64ca5856a 0x19e46ca410783ee 0x9fc00781e69957))) (q (q (w 0x4c0f241e784fa 0xd841ab870e8027 0xd5e0ac89b283cb 0x79e384874303cd) (w 0x18521b0c091034d 0x56c56d49b38fba 0x34562f886d69a23 0x1bd265accb50e7d)) (q (w 0x27b428c4d418562 0x9a40c94d518d32 0x37ae6c8892284d3 0x1c226f6c5230d45) (w 0xb441047438e86 0x301634d8c049bdf 0x1cfa6f8c0f117f9 0x35942014df3805a)))) (q (q (q (w 0x35966b284069beb 0xb46f54df78536 0xf0c078881c9bd7 0x29f60788a7c9bf3) (w 0x1bb26fdc02d1085 0xb8c4214dfd8d4a 0x2f1e0e08bc69bff 0x1b7a5e9c6fd17a5)) (q (w 0x11442f74e018bfe 0x2b5a701c5cb0b9e 0x8a411781dd03ae 0x3c411887d69c0b) (w 0x297e0788a5e8faf 0x1a1a703c2d70fad 0x16d46f6c6831bda 0x1c24387877f1012))) (q (q (w 0x382e2dd86009c13 0x2f42706c62f1ae5 0x17d46244e0f86a2 0x384e4ce86ec9c23) (w 0xbfa70ac22904f9 0x1aac3764e1781b2 0x386e11881e69c33 0xe826b6c4ed1ad9)) (q (w 0xb140e94e1d8462 0x31c1754e1f8596 0xbae07883a50742 0x388619383230dd5) (w 0x31a2711c5b30d0d 0x31a64db8dc508d6 0x37146fe846b1779 0x11ac36c4e25936e))))) (q (q (q (q (w 0x389e61486b10c06 0x744358831d19dd 0xd2e0ea834a9c53 0x1b1436585250d41) (w 0x1a865df86328a4b 0x135a5dfc49f0c65 0x20246f64e2b88e6 0x38be3588cee9c5b)) (q (w 0x38c62f189330cd1 0x6840a58ab9074d 0x253413e807503aa 0x1d4c38c823101e2) (w 0x208454086189573 0x1f547014e338b66 0xc8c1a34e358e1e 0x10a42e44e37863a))) (q (q (w 0x310e17d8c429c73 0x365253fc47914fd 0xb1c63c4e3b83d2 0x38fe1ae885a9c7b) (w 0x101a5f7c24117dd 0xf22156c359055a 0x10ac52643c98ee2 0x390634686008ee3)) (q (w 0x390e21285ff0db9 0x3916630825f15c9 0x1b5c298846b0af9 0x15f436e4e478db2) (w 0x216466788469c93 0x2164553884a999f 0x2166153881c9097 0x2a9e35883850db1)))) (q (q (q (w 0x1bba725c6a516e5 0x39365de84250c7a 0xf5c727c3d303a5 0x265e0ef89969ca3) (w 0x394e0ef842b1255 0x249237cc6f90765 0xd744174e5587ae 0x101420182a5108a)) (q (w 0x18c3118bd4880b 0x22b403f883297ab 0xf601e81469067 0x18320a3c3510db9) (w 0x1dc26bac1df1aea 0xf9c4924e578b62 0x39660f78d94924b 0x101c0ea83510699))) (q (q (w 0x28dc6b44e5b8502 0x38c0a04e5d83a6 0x220e44188f89cbf 0x1122730c5fb12bd) (w 0xc344a94e638006 0xf5c4304e658792 0x1d3e3a782829ccf 0x39a631c83e71a11)) (q (w 0x39ae37f82a715b9 0x250242cc70110b1 0x1392736c2d701da 0x7dc0044e6f83aa) (w 0x2e442c34e718b7a 0x1aa436c45898b12 0x77c6da4e73870a 0x39d621585ce9b6b))))))) (q (q (q (q (q (q (w 0x233271fce3f10d5 0x1b5a73bc88906ba 0x260273cc38d0bea 0x168c377498187de) (w 0x39f611882ee9cf7 0x256273fc083145d 0x3a06347869101b2 0x1c2a741c96111d1)) (q (w 0x390a0aac15302aa 0x1a2436b4e4398de 0x3a1e0e084169d0b 0x36aa744c5a90ddd) (w 0xb240e94e8b83be 0x26b2746c3d11ba6 0x8c447c4e8f87c2 0x27cc0e94e919156))) (q (q (w 0x3a4e1c089f398f2 0x3a560e883dd19dd 0x3a5e453823111e9 0x3232672c3dd19c9) (w 0x7441694c8d85ae 0x8c42fb4e99839e 0x2fce5f988a68bef 0x3a6e46482a91069)) (q (w 0x19d6143867510f1 0x3a760e886ad19dd 0x355a74fc1350699 0xb0c20a4ea1843a) (w 0x3a9672386ec9d47 0x37146ca4ea78d62 0x23ba754c1ef0bea 0xb043fd4eab8856)))) (q (q (q (w 0x25ba757c3e11d5b 0x38dc6ca496f86ea 0x65429c80e69c6f 0x2a1463b41958326) (w 0x2dca758c6a51bfa 0x11ac6bd4eb399b6 0x15f26bdcdc5136e 0x37144db8cdb0bfe)) (q (w 0x1a947238eb09d6b 0x3a3e0e88e8e9d6f 0x2b7a75cc3cd10c1 0xa469a4ebb803e) (w 0x1a6275ec34d0ab2 0x3a1275fcd790bb6 0x175447f4e858ba2 0x17742ac48ff9afe))) (q (q (w 0xd0c2a785de8bbb 0x3a145fa88ff0d9a 0x9a247fc50f1d7e 0x1b5a134c3df0822) (w 0x176c2de43df9b1a 0x44408c80089d0b 0x39660e78e589d7f 0x177a3e5c2ed0f95)) (q (w 0x242218be30da6 0xedc17b833d047a 0xf847514be3876a 0x19dc4aa8c4e9d47) (w 0x74c1f0863f0586 0x1944ab886f179e 0xdd46b349578c92 0x1a3c47f8b709acf))))) (q (q (q (q (w 0x175c2e88eb7069a 0x1a946e289b70bea 0x17645e4857e8baf 0x23fe2aa855908be) (w 0x1a3a65cccb919dd 0x3b0635289b716e2 0x15fa761c3e118e1 0x117e2aa855908be)) (q (w 0x245420f8497155d 0xc21f8d070afe 0x3b162f1892c922b 0x3b1e1a789151595) (w 0xf8431c8a631d85 0x299c09f86b294c7 0xdd46c78008827f 0x2f3c57c81d3176a))) (q (q (w 0x17c32d8eb90c4e 0xf4449d82f9076a 0x4fc6dc86ec8d67 0xd341088a369d73) (w 0x74a764cd570692 0xde42eb4ecb86ea 0x9c2a784468baf 0x3b3613582d28a9f)) (q (w 0x24ce15489330de9 0x3652767c02903f5 0x30826decb3f1b7a 0x26dc6348dc71d3e) (w 0x26747584c2186ee 0x17442bb857516e6 0x1a9461085f50be6 0x641bb8dc5136e)))) (q (q (q (w 0x375c627401986ee 0x370c0ba877a96e7 0xd3428781fb0006 0x1dee5c081171d7a) (w 0xc14003882519f9 0x269e0ad89a6860b 0x56c610cdc30011 0x136c6ebc1a50352)) (q (w 0x21c3f644db9702 0x240fb81289d3f 0x3b460898ba09d63 0x3b4e5c581170351) (w 0x2276ac68d0bbd 0x2c1e02c809f160e 0x3b5e00281fb1515 0x10276cc1691945))) (q (q (w 0x10605880b508d2 0x45c76b84c30351 0x3b6e04b81aa816b 0x182a6d1c4a71b45) (w 0x9d454c460b8446 0xe8e07883a29533 0xe9a1d2c0f10749 0x3c41d043a781e2)) (q (w 0x2536078894c8743 0x3482306c5af0c19 0x16b45524d218646 0x35063808d40954b) (w 0x298a747c0651d1d 0x6ec6884a6383a2 0x243e068890e9a23 0x351a49ec7011279)))))) (q (q (q (q (q (w 0xfbc5054d478dfa 0xab61f682ac9417 0x2e9a4d6c1d11359 0xbf46f14ba781e2) (w 0x265e1fa89969bc7 0x3aa2735c3f51cd5 0x3c45954ea986fa 0x2a760788a9c9657)) (q (w 0x2b72541c5ab1505 0x3c465a4add87da 0x16be2d78e52996b 0x602126c1cd0499) (w 0x7044b34181835e 0x37760788ddc9ca7 0x35aa49ec3ef1279 0x3c470e4d6b8b5a))) (q (q (w 0x3aa60e78ea89c3b 0xc7a544c36f1511 0x1bfc56e431f8b56 0x16be1fa85ae8b57) (w 0x35d2123c637048d 0x16b42c44add87ea 0x16b602e87668b13 0x3512502ca0503a5)) (q (w 0x108c6034d458842 0x301e50a851b0a56 0x66c0b78b9707e1 0x26c32d4b97822e) (w 0x16c17b8be30012 0x45c1db83b516ea 0x8c68e4b758eaa 0x166c7444be39772)))) (q (q (q (w 0x4a412280631b3e 0x2a1c357857d083e 0x84410e86d70dba 0xed472281d305ee) (w 0x7040de83d117be 0x74a68ec0651aae 0x3a646ec4d7584ca 0x1bac1908b3e9b3f)) (q (w 0xf7474c8db29d13 0x35443138e849dbb 0x6640b78167069e 0xf4417c893b076a) (w 0x3b7e30d85bc9d0b 0x3adc7238eb5169e 0x3b8612f824a9d6f 0xf4449d84191a06))) (q (q (w 0x360e1638d829dc7 0x10626d3c36f1b4d 0x222c6dc4ee58cde 0x1bb420a84b116ea) (w 0x4fc6cf894b0b82 0x2dd61e88edd022e 0x240fb89150cb5 0x17c537816f02ce)) (q (w 0xbe456f893b076a 0x70c08b83d116ea 0x3b2c76449158382 0x26b2773cdbf16eb) (w 0x1f2c5ba81cd12ae 0x3af25bac64707a2 0x3b2c6c5c3491b16 0xd243378a3a9dd3))))) (q (q (q (q (w 0x3ba41b783dd1b66 0x28ee5ba864b1d1e 0x3912775c15110cd 0xd2476482f7172e) (w 0x2eca776c117069a 0x105c20c826b1716 0x369c1e8894b09ce 0x130c1ba86629767)) (q (w 0x3bbe08b81a9016a 0x2c1c7578d8303a5 0x369c5d98eef1832 0x2c1e08b81a50352) (w 0x369c08b8ee71dc5 0x1643318c209767 0x308608b81a50352 0xf8c3758ecd0831))) (q (q (w 0x143c1a781750d16 0x2e2c0048bb90042 0x45c0d281a900b2 0x3b5a771cc2106ea) (w 0x2ecc771851311fe 0xddc1ba8117160e 0x192405a4b079842 0x2dd44ab8c2106ea)) (q (w 0x30841ba8117160e 0x2c1e00385ac816b 0x187c7648199076d 0x252c6ab8d9f04d6) (w 0x2ece0e18edd07a2 0x19ec25284271a9d 0x242c32a85df1186 0x1704280880f0bc2)))) (q (q (q (w 0x226419e88d911ca 0x35d40e983b318aa 0x18ac5d9835106ea 0x361c47583d11296) (w 0x240476e88e90382 0x72a407c1c311ce 0x19443c288e50c5e 0x138c1b3836d0d3a)) (q (w 0x24b436188c309c2 0x244433286f50cd2 0xd9e37d8a091046 0x1fc1b6c6551185) (w 0x242c32788e5129a 0x3c439f875306ce 0x239c480880f1142 0x23ac0e1883b04ea))) (q (q (w 0x23a40e08d8710a2 0x1f2c6b381d289c3 0x19da271c3d1135a 0xa6c26c869d8bc2) (w 0x10ac4a6860d0b92 0x192c461480f80fe 0x1854315880f1133 0x1d4c11888d10b66)) (q (w 0x2a0441187c70e7e 0x3c437d879b1042 0x2894474864711ca 0x138432384e31142) (w 0x23440e1883b04ea 0x1bac1de82ea89c3 0x24b434d862b0c5e 0x242c49781d91a8e))))))))) (q (q (q (q (q (q (q (q (w 0x1fc461865511c6 0x1fac4bf8719129a 0x139448f86fb0e7e 0x138e07888eb0462) (w 0x1e5633487950c19 0x238c485880f80fe 0x194432788c30cf6 0x9d448084e311ca)) (q (w 0x1a6c6f544e39076 0x13dc1a6868f06a2 0x151c2a181d501da 0x208c4bf87a50506) (w 0x8c403f842b0df6 0x21bc47288c311c6 0x239c323864b0c92 0x3a1445080f109c6))) (q (q (w 0x23446c384e10cf2 0x70c0e0883b11d6 0x3a344c644e1865e 0x252c5ef8d7504ca) (w 0x34b4472498d87a2 0x16a425584d69767 0xa432d8b831b46 0x3b241a68eb104d6)) (q (w 0x2aa40b7816702d6 0x6f468e81990336 0x355c65c86af0736 0x347603283d106f2) (w 0x365407882311cdd 0xde44728d1d1142 0x19447389011dba 0x150a68ec27509c2)))) (q (q (q (w 0x1f942ad878309f6 0x128c2f086310dba 0x1bd4333845904ba 0x1e943f580af015a) (w 0x1e7c3cc89e10e4a 0x19ec03f842b0c1a 0x18243288bb31186 0x9d441d89011a3a)) (q (w 0x23a44688379035a 0x70c270806511ce 0x1a942eb8eb684bb 0x13841bc825d0032) (w 0x3a5c154883e8033 0x198c758425d8462 0x128e688800888b3 0xc7a270c36f1a2d))) (q (q (w 0xf3475645d78b66 0x106c1f581d2879b 0x278621588da87d7 0xfaa68bc547193e) (w 0x105c1f5c3d107c2 0x281268ec0191b4e 0x252c6ec86391aea 0x17ac2f18e1a940b)) (q (w 0x24b4472869f12fe 0x9445318deb0df6 0x22840e98d9101e2 0x281447588e911ce) (w 0xdd41bb84190536 0x369c1978d1d06a2 0x34741ba8ab10032 0x74a2f5c0191b4e))))) (q (q (q (q (w 0x17ac68ec9f512de 0x32022f5c0191b4e 0x369c2f5837907d6 0x1f5c45043eb8032) (w 0x242c49645eb91ca 0xb5c2f54d4f9b0a 0x106c1088b450bd7 0xdd420b83bd07a2)) (q (w 0x33cc20c4d678032 0x367e6d383d11276 0x74c6c282c109c5 0x23ac46888e71142) (w 0x369c33c832f09c7 0x105c1bb8d671b3e 0x2ac41f580190832 0x359e00c8da71ace))) (q (q (w 0x230c33d880f1075 0x23444738bb31216 0x21940a888da901f 0x106c14d880e9b0b) (w 0x182400c83751b06 0x203e6b3864f0ca2 0x105c20c837709c5 0x646d38679065e)) (q (w 0x359c32786510d66 0x2ac4407827507d6 0x347400c8da7101e 0x2200cc0191b4e) (w 0x3c445043eb85ee 0x600082e889c7 0x70c174c90111cd 0x1b1409386c2901f)))) (q (q (q (w 0x1fbc3928911015e 0x49e26f86f50fea 0x1b0e47782a91079 0x249a37ac5e3024d) (w 0xfca392c62d03b2 0x2dec66047ef9d32 0x1d963b287af0746 0x39623d7c1cf1c75)) (q (w 0x1d4c4a6492786ea 0x2dee5ed84249563 0x21e23d7c3750f5d 0x36dc75c4bdb8032) (w 0x190c6ba8c7f067e 0x252c6ec81cd18c2 0xf443e5898d1ba6 0x2f6c2088eec98c3))) (q (q (w 0x359e6d98eca9a3b 0x31845318d1d1aae 0x2812630c3d117b6 0x1064270841706ea) (w 0x3a12502c3d118c2 0x92c0e68d9f122a 0x1acc1da805f0ca2 0xf4450282f91276)) (q (w 0x318632387ca940b 0xf443f489ad03a6 0x44c5ba8e849a3b 0x1a6402f8bb50012) (w 0x24ec6cf85bd076a 0x1fa468e864705f2 0x27c2502c3d1140a 0x252c4c68d750336)))))) (q (q (q (q (q (w 0xf446ab8db306ea 0x2a240cc8344931b 0xae46ec8a371ad2 0xf444c684110566) (w 0x13846ec4345940a 0x194c1e883450832 0x2d140e94345940a 0x16f45e682930472)) (q (w 0xd1432982f91276 0xd161e88a050c9a 0x138620881c30fdd 0xd1443c80191dde) (w 0x172c34f87248fdf 0x1b142b385691ae6 0x9444858ec50b66 0x238c475885111ca))) (q (q (w 0x22840e988e711d2 0x1f1c48888211502 0xddc1ba84991046 0x6420a8db306a2) (w 0x159e3f7834510f2 0x238c472890b1b55 0x7543e388e711d2 0x10342718e371046)) (q (w 0x6477783450ace 0x10522b3c34510f2 0x159c53184e11ace 0x3b2c20b44e1868a) (w 0x159c53184e11b4e 0x298c08b8ee889c3 0x21e400c85670ca2 0x138627083dd068a)))) (q (q (q (w 0x7542b3c1170699 0x2284472823109ca 0x1a7e5c28b3e8ad3 0x138c20a829b0ad1) (w 0x15a61a288790032 0x143c763868b1491 0x2f2408b81bd08be 0x196c2b483770b7a)) (q (w 0x15a627088790032 0x6f41a682110ef5 0x15a43288415022e 0x13841a288790032) (w 0x1fc34d81268d8b 0x74c41d890b1d86 0x239c47588c310a2 0x49e0d681c3101e))) (q (q (w 0x49a392cec303a5 0x1b141b7837706ea 0x49e43c85690ca2 0x6408b85eb0691) (w 0x242c499456990f2 0x70c47388c31076 0x103427185690ca2 0xd1443c8127077a)) (q (w 0x21e46108018824f 0xdd476b8ee28ad3 0xd1443c80190ad2 0xd9a093c12709c2) (w 0xf746d9890b0536 0x23a447588511076 0x364427181d311ce 0x1ebc0c281c30382))))) (q (q (q (q (w 0x106a1b3c127068a 0x49c1b38da71372 0x138633d860c86cf 0x1c641de82270741) (w 0x1cfc20a82d70532 0xae40f48b45012a 0x138c45081d30bda 0x2f3c5c08185068a)) (q (w 0xd9c09386530b7a 0x239c6a788ea86cf 0xd9c1bb84e306a2 0x36646774367868a) (w 0xae420d4569851a 0x1b161a284e28bd7 0x74c76283510309 0x15a46d8477b91c6))) (q (q (w 0x1dec1b781d107ba 0xd143d786c511d6 0x49c32988e7024e 0xdd40f485668ad3) (w 0x16f45e788eb0ef6 0x49c329856909c6 0x159e473834506ce 0x172421381170aad)) (q (w 0x3c42d988230f8e 0x238c472890b11d2 0x194c2b3855b1142 0x15a61a2812706ce) (w 0x143c2138aa511b1 0x70c2aa85570cf6 0x24fc3ce88c3022e 0x194c45088e501e2)))) (q (q (q (w 0xd142b486590ab6 0xd9e2b3812706ce 0xd9c6d38d89135d 0x49e093827511ce) (w 0x381a1b3c1511ad5 0xdd43f48349077a 0x228408b8a3b12ae 0x49c00c864711ca)) (q (w 0x27ca1a2c34510f2 0xd122b3c96f1b4e 0x2f6a093c1270c9a 0xd16093864f122a) (w 0x203c41d807f1299 0x230c39f87530386 0x21e445080f10caa 0x49c2e183451766))) (q (q (w 0x21e405a8018868b 0x19240938657068a 0xa141d94019824e 0x14cc22f40b5868e) (w 0x321417d81110d26 0xdac48941278a26 0xbe43e48ade850b 0x1244246865a868b)) (q (w 0x1b160dd8ca28ad3 0x1dee17b81111595 0x2c2a3e4c1bf1369 0x36460b47ef8122) (w 0x1b942cc4915869e 0x18c5868d511267 0x2c641da83bb0b7a 0xedc1eb8e5c927f))))))) (q (q (q (q (q (q (w 0x263604881c892df 0x397249fc2f9127d 0x24fa4b7c96f047a 0x33740e4493f800e) (w 0x6ac0d2808700b6 0x28161ec8c2e93e7 0x149251dc3eb0769 0x142c3494a8998be)) (q (w 0x2d160888c369617 0x28ea5bac5a30b2d 0x204c4564b8187b2 0x1d52409c8b71162) (w 0x6e407a4b85812a 0xfbc40c8a0a97b7 0x10842948dc09033 0xbdc4084c5f8a3a))) (q (q (w 0x33762808e22990b 0x1a6262fcc5f1a69 0x303a68ec2fb176a 0x1d9a607c91f0eea) (w 0x315451d8063000e 0x33366668a3a9a9f 0x359e00384910ecd 0x2d1a6b4c05b0ea9)) (q (w 0x28ac4564b4781b2 0x19343ae88249457 0x1a623aec0cf01aa 0xbba6c4c0d501ae) (w 0xd441a54dc18b66 0x353c6b48c548697 0x376616e8a409ad3 0x155a6f5c005182d)))) (q (q (q (w 0x147455b4e078052 0x2f8a70dc0051a96 0x5b476d4be3800a 0x2c2e3558b0a9c47) (w 0x38ee17d85130d31 0x1d9a72cca8f0731 0x16523b3c00702e6 0x8c41d24e5d8912)) (q (w 0x144402e80089cdf 0x34d40d58e858b32 0x34da746c117131e 0x5cc2cc4d378222) (w 0x1c641d24ead8912 0x3afc5c34eb78fc2 0x11ea5c3c5c10012 0x5ac4df4e5d9cba))) (q (q (w 0x37724dfc3f105f2 0x1d9a75cc0ed06a2 0x32ec3324ebf891a 0x3b1e0ef89529977) (w 0x2e82765c16f016d 0x4143f74ba1822a 0x13a608784e89daf 0x2f72771c101149d)) (q (w 0x1c4c3484bdd82da 0x1a52389c6d915e2 0x6aa773c52b0a6e 0xc940744ee98136) (w 0x2172776c1430292 0x221a777c8490362 0x7c2ab4ef19096 0x155c2248ef38046))))) (q (q (q (q (w 0x20ea224c1170eaa 0x1fc0ce4ef58376 0xf6e1c183da9def 0x6d642881b51075) (w 0x1d3e01681df0e9d 0x30ea4bac9750749 0x144c17f4ef98bf6 0x3bf604380089df7)) (q (w 0x1a3a77fc0d10f21 0x3bea780c6d50ba6 0x1b6434786910706 0x3c042a94b6796ce) (w 0x3c066e68ed29df7 0x349a2f5c3870bd5 0x3c0e2748555022e 0x279e4f38aa31171))) (q (q (w 0x155a4a4c43b1291 0x112408b81751cc6 0x2a8e57e88e48893 0x27ac46c8e638b3a) (w 0xd9c4314f059186 0x20843d888e506cf 0x3c1e4f5802d01e2 0x8c40a883c3174d)) (q (w 0xb44728863094a 0x236478388c29e13 0x3c2e0a888629e0f 0x3c441087b106cd) (w 0x16747834f0d805a 0x13dc4f58e629e0f 0x230c2d385a516f6 0x2dee78388d901e2)))) (q (q (q (w 0x3c0c27b80f11e09 0x2dee1cd8b7b0b7a 0xc4c05f835d16f9 0x94c0bf8cc10806) (w 0x207439887b10efa 0x208439f8843196a 0x22cc43181510786 0x3c433c859d11d6)) (q (w 0x2a2205fc9eb005a 0xefc32388e71216 0x23ac0788403080e 0x21440dc8dd684a7) (w 0xd444d0836b022e 0x247c3be880d04a6 0x19e4274864f0e7e 0x23ac4f58b7b01e2))) (q (q (w 0x236405f802d1166 0x94e20f8c7a817f 0x3302189c1191821 0xb4078886316de) (w 0x38c425d89fe8e63 0x223c153899703be 0x13a43298ed310f2 0xb407888230f8e)) (q (w 0x239c4858d411076 0x238c48f87eb0c8e 0x230c47588b30c9e 0x2fc0d68b7b01e2) (w 0x100205fc9eb005a 0x17542ab44bb854e 0x4141c745d5822e 0x174c52485570646)))))) (q (q (q (q (q (w 0x17544ac89dd1616 0x1a9457886d5136e 0x256434845d589d2 0x13a42ea85bd0892) (w 0xe6c12989b70d4a 0x144c3c845d5817e 0x33d42de828b0d22 0xe6c2ea8bbd0be6)) (q (w 0x2fc35286d5136e 0xe3c30d8e208bab 0x1c523c8c1170c02 0x193c35282530c8e) (w 0x1c0433d87f09513 0x22ca3f8c8b311ce 0x2f143c84b6f836a 0x169c5de846119ea))) (q (q (w 0x2bc44db85d51512 0x2fe05f86a50daa 0x29241ee844905fd 0x1a3c28986911792) (w 0x2fc1cd86490b7a 0x3c3446142ff84a6 0x3c0a224c9e911ca 0x23622eac5530bb2)) (q (w 0xbfe17f859d0892 0x11261f181bd1dc9 0xbfc05f83e30dd6 0xf8c65c8c8a8f23) (w 0xbfe05f879105fe 0x2de46af8b590ced 0x1b841298c4f0f23 0x2fc17f86ad0dca)))) (q (q (q (w 0x1fa408b89569513 0x17562ea8b3a92af 0x13dc4618aa311b1 0x16744f485d516b3) (w 0x94c544839b01e2 0x118c0c581428bab 0x2b640828bc5034a 0x62e5de85a7037a)) (q (w 0x2fa231cd5310f1 0x175435686e50316 0xb0c33b45d585fe 0x644ab89e89513) (w 0x2fc17f86e50baa 0x27a439842ff805a 0x193c59d84f711b2 0xbfc2ce864704a6))) (q (q (w 0x246888ad08bab 0xf8c27481bd0316 0x194c2ea8647165e 0x2f32274c2ff017e) (w 0x62c5168e210c36 0x144c1f181bd17a2 0x2fc17f85d509d2 0x1afc096418b8736)) (q (w 0x191c4f4412d8d82 0x2fc17f818b0032 0x14ac2a9418b805a 0x12c42f985d3084a) (w 0x31e47618d090b7a 0x2bc45b3838303a6 0x62c35289b70daa 0x22ca05fc39b017e))))) (q (q (q (q (w 0x193443c818b9e12 0xbfe32388d90b3a 0x21e434782311ab9 0x2a0432684f70d36) (w 0x3c44108afd1246 0xb447284a51186 0x22cc48b885106d6 0x2fc2ad859d11d6)) (q (w 0x236417f89eb0b4e 0xd9c46142ff8c8e 0x167441087b111ca 0x22e21b3c02d01e2) (w 0x279c1b344e99286 0x2c4442145d385fe 0x5441e184f7125e 0x218c473873111c6))) (q (q (w 0x279c07888eb1166 0x16742e9864f005a 0x236405f82ff0ab6 0xb5c4a0888e8ba7) (w 0x36e434980ed022e 0x2bf449184f70d36 0x239446180f10b3a 0x21441b585d5805a)) (q (w 0x3b1447146c191d6 0x21441b586c10c9e 0x23ac45988e7122e 0x279c05f855b01e2) (w 0xb42e985a705fe 0x333c20342ff91b2 0x74c1618d5e8ba7 0x1ab453f86a10402)))) (q (q (q (w 0xf143da8a490fba 0x2e9c6b583bd078e 0x129424d84b102a2 0x94c2d4886308c6) (w 0x21e448188c311ca 0x2fc298859d0c9a 0xf16016865d05fe 0x642ea8363111d)) (q (w 0x2b622eac02d11d6 0x6f45e884491c42 0x18fc544444987c6 0x1fa45e781d28d83) (w 0xf8c32484490b7a 0x1094481846b0d82 0x14c41e285a7122e 0xd9a1e2c2ff017e))) (q (q (w 0x21421b3c3c513d2 0x2ef42d385730baa 0x156c1e289e906ce 0x38e21b3c2ff017e) (w 0x1f1c34787570b62 0x208c34d8523101a 0x126c27b892f123e 0x16a439888e31216)) (q (w 0x3c433c859d0c9e 0x27a447585310ab6 0xd9c461864711ce 0x32ea1e2c02d017e) (w 0xd443f586eb0c56 0x24bc762891f0d36 0xf8c32788e31216 0x191c4f488e7078a)))))))) (q (q (q (q (q (q (q (w 0x156c078836711d6 0x236401682ff017e 0x277432b85bc85ff 0x1c6443c83a305ae) (w 0x35ac5d387b90462 0x239443184a502a2 0x1d921b3c02d1186 0x16741b343c582a2)) (q (w 0x1a942988a49077a 0x2ef446c80bf05fe 0xd9e05f82ff0ae2 0x137421485e508b5) (w 0x100c63e81230f12 0x191c4738b6912da 0x1cbc0bf80df01c2 0x5440d887650eea))) (q (q (w 0x214443188e31166 0x1a942ad80f11186 0x37e01683bd0aea 0x602070c02d0789) (w 0x19ec03f80af005e 0x6b40e1880f1076 0x21e447388c30836 0x384397872102a2)) (q (w 0xe24634865310c6 0x19442881d30402 0x37c1ee86a51d86 0x126c46c83bd0aea) (w 0x167432785a91492 0x2fc17f86a50a62 0xbfc2b88bbd06ce 0x381c1a240bf817e)))) (q (q (q (w 0xfbc44b40df95be 0x357c599867681c3 0x1fc36387748247 0x6064df800882ff) (w 0xbfe41e81df105d 0x20421b3cbef1941 0x46456f43c592a2 0xb5c3a4444983ee)) (q (w 0x2cec34c897319e2 0x223c55184f71046 0xb42de88b311c6 0x13760ae8a1288b7) (w 0xf3e1e781bd185d 0x17564598cf10fe1 0x2fbc1b381610011 0x372c0f7834682c3))) (q (q (w 0x19ec77b436785f2 0x2394473883b08f2 0x7141ca45e5805a 0x239c48085e4838b) (w 0x1b1e0ae8cc88bcb 0xeea390c15d184d 0x62420c472f92a2 0x1d5e1ae884c8e63)) (q (w 0x1d9629585311675 0x1e2629585371651 0x6ac004818f121d 0x63e0ae86c7034e) (w 0x1b1e47781df1129 0x14dc6298af11bc1 0x2fc45047b98a56 0x208e01688228fe3))))) (q (q (q (q (w 0x2faa417c2d70d31 0x36e434c876301da 0x167457e84f70e7e 0x39ac4734843805a) (w 0x21e244bc02d109b 0x250e44b892f8cae 0x52c5f08e6d0349 0x13dc41087b11ad6)) (q (w 0x2086016859d15fa 0xd744a181ad11ca 0x22cc47588d913d6 0x223c32487f11186) (w 0x27ac2ce845a92af 0x94c32688c311b2 0x2cf4762445b92ae 0x26844738aa309ee))) (q (q (w 0xb44f588eb11c6 0x116c461825311b2 0x116e4e9859d12ae 0x242c3bc81df0ead) (w 0x23ac1ae893d11c6 0x191c44789eb11ce 0x116c327865310f2 0x41452584f288b7)) (q (w 0x6c40d988511076 0x2fc22d81ad10c6 0x2134475445b9166 0x21e432484f3805a) (w 0x100a3bcc88f0cae 0xa743ba87631cca 0x16ac48f873f0546 0xb44668e771bd2)))) (q (q (q (w 0x236442188e48e7f 0x27ac2d3835d1087 0x21e439f88eb0b7a 0x27ac0bb80bf0c9a) (w 0x210a05fc77908b6 0x1cfe2de89eb1096 0x25240b084f310f1 0x169c05f88c30e7e)) (q (w 0x116c3f883d9177a 0x63a05fc88f0ef2 0x2fc459389951772 0xf640ae83b7076a) (w 0x2fe22d87f1017e 0xf6405f81ad185d 0x2fe459845b0fe2 0x2fc395872102c1))) (q (q (w 0x2fe3f8845b07b2 0x27a42bf8b591675 0x7041478e5282c3 0x19343b283d102c2) (w 0x1fc405f859d0cae 0x17941138bde82c3 0x208447f81c30332 0x214457e836309ee)) (q (w 0x236447288eb111e 0x19244f488790b3a 0x33bc65c8da0831f 0x63c461428f87a2) (w 0x2ee476a8c7e831f 0x2412f86070886 0x340c64c8963070e 0x394c4da8419082e)))))) (q (q (q (q (q (w 0xf44324818f0382 0x63e0b087f1017e 0x16a425584b10f21 0x16f43b2865b17da) (w 0x5840c7845b87a2 0x58612987f1017e 0x186c63f868903fd 0xb457d418f8c4e)) (q (w 0x203c37a883a89e7 0x6b447188e710a2 0x28444f488eb0386 0xf4456c81c31186) (w 0x2e622f2c6470ca6 0xf442f286078382 0x129c34d8629047e 0x2f242d48a490962))) (q (q (w 0x194c43c818f17da 0x1fc41e881610c9e 0x1fc405f83cf017e 0x31fc1448d5682c3) (w 0x15fc59d868b0932 0x2b541478bc904a6 0x1fc40b086570c9a 0x1a260b08cc7017e)) (q (w 0x21e237ac1c1050d 0x2fb4524869b0bca 0x193c329818f1792 0x2fc1e886f50d12) (w 0x2fc1e787f102c2 0x26340d540bf8fe2 0x8646344161834a 0x15d45b88160831f)))) (q (q (q (w 0x2f243478a730e2a 0x1fc432686570b7a 0x179605f82530d4a 0x694004808b0391) (w 0x1c4c5b881ab13e6 0x21bc3b2868f14e6 0x1fc412986a50c92 0x14c43dc4689817e)) (q (w 0x87c5c580b28deb 0x17440e98dc505a2 0x6ac4f98b6285a3 0xb443478a7316e2) (w 0xf5c1e981c912ba 0x282a39fc6a51492 0x12945b481b502fe 0x22cc473883b0cf6))) (q (q (w 0x37141a888c311ca 0x196c43c85d105a2 0x2dc40d2417f805a 0x5fc3478a730e26) (w 0x378c344865b0e7e 0x29241eb83d30bca 0x16a425984ab0d4a 0x5fe05f87f10dea)) (q (w 0x1d94168cc0d1491 0x94c05f86a50fe2 0x3bec29582d08bcb 0x26dc57883850bca) (w 0x1a943f8817f0aea 0x6d42ea417f817e 0x1cba168ca991166 0x2bd4043819b0116))))) (q (q (q (q (w 0x88c16883858172 0xb4625984ab0bc2 0x77c5b481b51301 0x2a6444788b311c6) (w 0x2dc40d485d580ea 0x69a2f2c1c90d26 0x7242f283ab0baa 0x87c1c283bd10f2)) (q (w 0x63c31382d11b8a 0x194c39588790c8e 0x15d42d484b30956 0xf4c1eb81d315e2) (w 0x193c12987651492 0x1a940bf86010fe2 0x14ac77d417f817e 0x306c1298a490e2a))) (q (q (w 0x1941e881ff0962 0x2fc35287f102fe 0x240b1819282ff 0x33d44a481310266) (w 0x9c44ee871305fa 0x17e47128cef0b7a 0xf6460d86d50be6 0x28cc0e941318d4a)) (q (w 0x4c430086390c42 0x1a942d38e2515de 0x2f7a098c3d9177a 0x1c946ba8cb90e62) (w 0x1b542fc81310706 0x2ef460d8e2515de 0x169c2d283d918ae 0x1fc405f86a502fe)))) (q (q (q (w 0x363c4b58aba817f 0x24ec02f80090496 0x38ec58686e518a2 0x24ea098c64d10de) (w 0x6020b1cc5100be 0x5fe05f87f10892 0x329c37281630011 0x5fc2de865b161a)) (q (w 0x2fc3f8813105f2 0x2e1c2ec8d348263 0x49c28980ff1c76 0x2fc0988005000e) (w 0x844c9857e81ff 0x2b7c1a280df0692 0x193c32982f9022e 0x1fc407f878904a6))) (q (q (w 0x57462840df817e 0x2fc3f880df07b2 0x1934129845a81bf 0x1fc400c89e90c92) (w 0x3fe01680df017e 0x1fa407f81891b3d 0xbe41da801913d2 0x37c3f883d1017e)) (q (w 0x193c35940ff805a 0xbe463f82430c8e 0x2fc06f87f101fe 0xf5c1b381d281bf) (w 0x1124004816307a6 0x3fe3528b290a26 0x26dc093cb710691 0x3fc2de8e671b96))))))) (q (q (q (q (q (w 0x1a9426882f91652 0x2fe05f80df0fe2 0x2fc59d87651add 0x3fe016854281bf) (w 0x1612098c02d0b0d 0xb42a3417f805a 0xb4601685488303 0x162a1b3c02d0a89)) (q (w 0xb42634385805a 0x116e01684c88893 0x132a262c02d0989 0xb44a044c7805a) (w 0x132e0168b2c8993 0x1bea2a1c02d1245 0xb45844545805a 0x15260168b2a8a8f))) (q (q (w 0x2d822c2c02d171d 0xb46604587805a 0x1756016892a8b17 0x37e22f2c02d1869) (w 0xb40ce4689805a 0x1ace0168ba6833b 0x1f5a2d5c02d0b55 0xb440e46f5805a)) (q (w 0x1c4e0168e328df7 0x265a272c02d09c9 0xb456e4725805a 0x1cbe0168cb48e57) (w 0x2162398c02d1cd5 0xb46ff473f805a 0x1de60168ec48ecb 0x24b23c4c02d1a2d)))) (q (q (q (w 0xb400c4791805a 0x1ee601688188033 0x38c23ebc02d1025 0xb460747f1805a) (w 0x203e3db8970805b 0x3fa409c7a90301 0x10c01547878f0e 0x206617881d28087)) (q (w 0x318a093c1270d29 0x259462d46958052 0x1a9c578481d8d4a 0x1ace0a886b28d4f) (w 0x208623c8a8311a9 0x355c1e883831861 0x210c1c1897c9087 0x2f8a425cd571ac6))) (q (q (w 0xc9c1c7484d803e 0xdcc6cc86d890b3 0x30f422385de923f 0x46466544478bea) (w 0x5cc68c82988bbf 0x33d430149238482 0x24b6102827c9257 0x25060028bb51a69)) (q (w 0x482318c2310c61 0x24b40f34121841a 0x1df43a98e5a925b 0x11845a8834c92af) (w 0x15d41bf85570dba 0xd4c1df840092bb 0x8a4117870b0396 0xa0413f81d703ba))))) (q (q (q (w 0xfb61f6877d0ea6 0x1cfa4b2c16b19a1 0x8c42a4473f87de 0x26060e081a492fb) (w 0x2e5a3ddc7bb1595 0x327c458498d9b1e 0xbdc06783ba9327 0xd240f983ea932b)) (q (w 0xdf41a44997869a 0x18344cc8bf693cf 0x27ce0f784469333 0x31441a482611bcd) (w 0x284e17c8adf15c2 0x2a0e26b86511b45 0x4540b3898d0699 0x3b0462689b6931b))) (q (q (w 0x13ce28084f29513 0x2ec2551c3710691 0x131255dc4ef09da 0x14041c244c589b2) (w 0x2b7619186ec95a3 0x2b86133826d0171 0x2e52577c7a506cd 0x129c2494af58b66)) (q (w 0x239c38088b28927 0x223a584c64b15f7 0x238c47288e900ee 0x358460686ea9623) (w 0x5444ba858a964f 0x23a443185010786 0x12eb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(12,136352395354240),(22,544732307376303407432414461984),(30,65289410679062857111486612),(32,435805674616520401644369838214),(33,4056972195766900522854823616430215),(50,16712081601),(55,321265438430319699119964784956359499186314),(56,435806883542358030671785558151),(57,1094495119397306507),(59,2434173912501107104681488659439663),(61,134154512908402),(62,673463562802440916150167601159),(70,788223404620783751),(81,84122774159498),(82,287236849716500806075570077743),(83,8634058074443668545626),(90,56826413432934087280435375),(91,103366643679386),(94,1072111691360620170398830813226),(95,1094496220117393614),(110,287236849716500806075570118703),(111,69521389070625237620080840),(112,96718788444595699669393440),(120,516155),(122,100616052621465),(127,1540279456911474758),(131,1040432681274515591),(144,36271648864101102483046444),(145,614091105973980459235259318432),(147,604188189753717388217981264050),(148,101167352037514),(150,46525596582924153230980564185069527050),(151,1089992620221554834),(152,1558296054712647706),(159,9150688575523980214422),(163,136904768684089),(170,1824007880823758854),(171,1099011915446534322),(176,7084337940011500634262),(177,1094478076094898315),(178,120409073991837),(191,1558296054712647754),(192,1540279456911376406),(193,579422134970320682187058725038),(194,106115221545133),(195,1049465171377447046),(197,4746623651378383267493345296343087),(199,9187573055373639557289),(200,11437499272096421175334),(202,465519862336850895076083253388),(206,198094285300995605387404460046),(207,71333560143779537324466315),(218,83572547919905),(226,614076596982460083579682824349),(229,222104838832168),(237,1035947225669755014),(242,1842038771873669164),(243,50180425800181033961131493015947657256),(248,2353044269853599608671035514503206),(252,8486470663288824971407),(254,12885418031),(255,134156257861819),(263,68312389450507019835555954),(291,71032730817081812624703643),(294,70729023469513376347193486),(297,121510666248348),(302,594281947880267333963476230187),(308,58337496888945382551404692),(322,299615645461891771488432029721),(323,102816552321087),(325,8597218685024632193230),(327,614092012816036212538435092632),(331,828762948495392911),(335,9187564044323275612333),(342,96718788228417418722279441),(359,9150666052579047956630),(360,1540278906820018198),(362,75264598406562216347639958),(372,131953073455153),(373,6368958884011645846577117779017768),(375,13355924648408021327914),(383,8486322008206566809616),(386,40213325509441369353630309240347426950),(387,8929066404873044705419),(389,15717511525130361974661126),(393,972895730502393991),(399,34760233285634986286137366),(405,1121523863249158325),(418,73450729886136376067539078),(421,824256598410469415),(427,87971467567251),(432,96218006110353),(435,1540279456911474710),(438,1892430),(450,1558295504352788506),(457,1116998273120780440),(459,1116994424628682904),(464,1414163272303001642),(465,1414163272303001626),(466,1414163272302936090),(467,1414162721943142426),(472,1121502421899878560),(482,73450877460084016599351430),(484,2250764014361208225820),(486,106115422855313),(487,12953542813),(490,950362337122140307),(493,136902151151773),(495,9187523499831867146419),(501,842273747645841542),(502,8782600290678451883182326737420302),(504,968376736503939206),(505,599232499111769452597506089134),(514,53174150319632040882461218977415028768),(517,12416393279),(521,869298093987987513),(526,216059672625224),(534,225331384385924658206475870226),(537,32644945066126123295170586),(539,986402131471908998),(540,14698496157),(542,1040450275608486035),(547,5050891987919620723782104919621766),(548,1504246261309063182),(556,1040432681274572938),(557,1504246261309030414),(559,9150553451042148909206),(561,128654537875499),(570,27506161805062804009533446),(573,8634067138824709456076),(585,995415378242396298),(588,14429921343),(593,86321461862534),(594,119860592730187),(599,8633913996085943459883),(603,1433702),(605,792320314938127972792055300143),(606,13651113095330943262770),(608,79169199677487),(609,599232499111764944048062873743),(610,1504317179809054790),(611,1504245711217672206),(612,4722645736836559159318),(613,38690090731581227435180057),(616,1121529913046163639),(621,8965946382770330902666),(622,118210050629785),(624,827006211235515433652044029966),(625,1523775),(626,4722645732437975711782),(627,118210050654355),(628,8855301932278463569979),(633,38689869393186286123597850),(634,131955691233424),(636,27506272503542194532073478),(641,134702725243050),(658,931043344366741608341088698420),(673,4722911482202137542712),(674,28455206974),(675,35063091961364546388115530),(676,576493191252230170),(679,119310837670039),(686,1824024375511933004),(688,100949254004974105169363023),(691,132504104657056),(692,8855473103705027756171),(706,12322888955985366491143),(707,100953275899619970961244239),(708,856689267197407851383156326406),(709,12765561280206010277917),(725,544971292731113504),(726,599229175598796675348692066443),(727,316947410622438421332469669935),(745,6490985146439753263439996122431520),(746,38689869460746876463071270),(747,284758551601751309691830812694),(750,1040449725516800150),(751,972895730905047175),(754,4722888963654916128830),(757,869290946692645017),(758,828762948495360138),(763,264937908971150434294726705166),(768,1121529913650462902),(771,106115489955993),(773,128103306305670),(774,12322888959833724805134),(782,4665484109443757495728421985124487),(792,110016271317445334008168491),(797,118207567044679),(800,1085495067303846033),(817,101167351988371),(826,100067236380735),(829,113259362263121),(836,4722659249284238802973),(842,109413756493959),(846,1085497266528452713),(847,8486331036855090684078),(848,4132561606655254822952),(851,1121529912375287977),(857,27808651491857247890653213),(864,1085495067505336493),(865,8855473062466562695215),(866,824245053807550609),(867,8855473083357954695207),(873,131957033476281),(877,1094495120403939478),(890,4722848401019082522671),(892,8633923006042299809964),(893,4722659250934311682080),(897,213856219643910),(898,2941243),(899,216055242899462),(900,213308745809960),(901,222652312666118),(902,224851335921670),(903,224853617901608),(904,1094495120404332698),(905,38689869460746876731506730),(906,9187577558973267247304),(907,2810167),(908,3547451),(909,8117553791813956362419),(910,3186959),(912,968376735967191175),(913,3514641),(914,4722830383871055749134),(915,3449113),(916,3514649),(917,255041945181199821217651351566),(918,126456051392551),(919,576493741612023834),(920,4464621008333423632416),(921,3514653),(924,218256548134952),(925,220455571390504),(926,134702188298408),(927,508942496047685664),(928,96218006110347),(929,162181455118376),(930,32038674276311596202786826),(931,164378196393990),(932,93698170950976262201860146),(935,38689426536200734379425806),(937,3547439),(938,118209782169742),(939,8539496120686536751460355525763110),(940,1058466323049431179),(942,8892366572058016112774),(945,3547447),(946,4722884429816101527578),(947,8929210537655118815371),(951,1121530463204548777),(952,108202661326189092844003375),(953,136355885244595),(955,963870386017198219),(956,38690090848697359949873208),(957,69521167570066619963170950),(958,3547457),(959,3187043),(960,3099395317538511470598),(961,218258695880776),(962,222656742391880),(963,31435871780660690543067206),(964,846820508149126327687409426454),(965,1094502817254269129),(967,103366643761291),(968,4722911475605067776056),(969,181972664418344),(970,2596428235152164041324071425015822),(973,3481935),(974,3514703),(976,3383639),(978,3449175),(980,3514711),(983,8929093428670369226921),(984,3416411),(987,3514715),(988,4722659247634904252433),(989,8486326530506415587471),(990,792320313167227029267520159773),(991,7896026202252887867535),(993,3023207),(994,14765433011),(995,3449191),(996,102814606057617),(997,8633945524040772264110),(1001,1094495120404390089),(1003,856725237389638869256136818714),(1004,94018982756491),(1006,3481963),(1012,1085473625686335657),(1014,120407261823115),(1015,96217536315537),(1016,38690090848697359413002288),(1017,1094502817254269082),(1019,12618554848791562485782),(1020,50179614501320403205255507223513284614),(1021,106115489988753),(1029,136904365719666),(1031,23287824446),(1032,8633918497494601515146),(1033,1932092624492609558),(1034,968358591810584710),(1035,87971467477131),(1036,1094475326778867880),(1037,2596428236360241211622221278478368),(1038,9187573055922724602068),(1039,86321998798998),(1040,6774904233079173723743311811403790),(1041,28186771518),(1042,101167351947411),(1043,316947410474810426097557692478),(1044,133605831188693),(1046,864786795631353905),(1047,133605831098419),(1049,7600923328665922953231),(1057,75264561364439886183399594),(1061,75264561364439886183399599),(1062,1089990971020664967),(1068,9039769388963176186008),(1072,8966176069101918019757),(1078,1121514518809747640),(1079,1974499),(1080,96218006077575),(1081,87971266158727),(1087,1080959577744744497),(1089,9150639005139001606187),(1093,133055739748507),(1099,8854982126673315880992),(1100,1974350),(1108,93694038682141518159069203),(1144,134703060787329),(1147,16443154546),(1151,74962366974176557190545558),(1152,95667176218673),(1153,14832836817),(1154,12618662937388286410774),(1155,96218006102151),(1156,2941231),(1157,136354877808745),(1158,8486340029205837258813),(1159,103366643605651),(1160,3449209),(1161,299615645461891771489036132384),(1162,8929174493463661822102),(1163,119311441690777),(1164,3383599),(1165,120407261913235),(1166,85221950218374),(1167,1121515066753458342),(1168,316949223900415307494430392345),(1169,542274261241364605049249054859),(1170,132505916514461),(1171,8929264569304701395113),(1172,3481959),(1173,8855486620552029077654),(1174,50180425800181940729301195231133532202),(1175,1892398),(1176,14764908605),(1177,1103502318786551962),(1178,116562259992721),(1179,4021867631414115401768),(1180,91277699689437103546294314),(1181,1094478076094898346),(1182,11806425149669892284448),(1183,73450730007735765633810571),(1184,69521167655635012883234963),(1185,8855477553419323367456),(1186,133603280773267),(1187,6899884020519520125071),(1188,968386083560824967),(1189,1117025764334076084),(1190,11142315338119512449038),(1191,96217603424391),(1192,1094477525801844870),(1193,11437526296992653131814),(1194,118211527385238),(1195,71948177324236739686803869238558982158),(1196,837771247731761298),(1197,16375980203),(1198,75264487744112170787610774),(1199,1121523864993988761),(1200,136905506832562),(1201,106115288629401),(1202,129205167079563),(1203,118208238657678),(1204,113811198836890),(1205,64986662719836433367130265),(1206,96718788228420168709439520),(1207,842273746907775115),(1208,28723642430),(1209,3449143),(1210,599210130515699808550756245546),(1211,3416379),(1212,10537361542),(1213,120959232483488),(1214,4722848400468722704410),(1215,3481903),(1216,106113208098966),(1217,80273946493006),(1218,12886327359),(1219,102814606057614),(1220,9597206574),(1221,11745247375),(1222,64986662715332833068671111),(1223,14698111110),(1224,126447528566823),(1225,846816880412436791966988501014),(1226,842273747041968275),(1227,6899911046515867697290),(1228,284757342233196325944519417870),(1229,106114617548960),(1230,14832853192),(1231,136352327213111),(1232,136352328237113),(1233,7933045809333962743950),(1234,869293696008708268),(1235,113810192179339),(1236,113812004143243),(1237,869293696008708264),(1238,1117025764669620397),(1239,869293695404605486),(1240,869293695941542048),(1241,1914089222441812010),(1242,102815075868819),(1243,136905506881720),(1244,106114953126063),(1245,869297544769192109),(1246,106115422896282),(1247,8966085996559346000006),(1248,120409073827982),(1249,842269349062525062),(1250,842267148361449518),(1251,864771402401169472),(1252,102814740201606),(1253,12550627462),(1254,96217603424395),(1255,102816082477195),(1256,12214345791),(1257,12886392895),(1258,113811198787734),(1259,1085473625686343855),(1260,599232499111764944048062873734),(1261,18136064257745605194104854),(1262,136905506963634),(1263,120410952958099),(1264,8486484108109022879815),(1265,1896072624640409638),(1266,136905507012824),(1267,1121496924475957398),(1268,16644964481),(1269,16644571265),(1270,133605831123122),(1271,73450729886136926427553966),(1272,465521978879489530049099808910),(1273,616563963369094326633557729414),(1274,132504104575136),(1275,990912328639307915),(1276,8486484121853924925523),(1277,8929260079443331440723),(1278,8929206021953145167936),(1279,13208413754460270542886),(1280,121508115734677),(1281,128650578813027),(1282,12550668445),(1283,102816686727315),(1284,3481969),(1285,96718788228417968880746513),(1286,102814740267142),(1287,3449203),(1288,79170139185167),(1289,1094477526070411414),(1290,8634062630277010899082),(1291,1433678),(1292,102816283992218),(1293,8486484158686758821927),(1294,986406530055766216),(1295,41376927422658410936198717563786805270),(1296,2454451367623817491130021256298518),(1297,73146948904731627220058258),(1298,1974374),(1299,101716906614956),(1300,986399381686542483),(1301,8486466157489234174016),(1302,7121280982050149761170),(1303,1918659564040838266886),(1304,32340684347767820887670790),(1305,102816753819818),(1306,3416435),(1307,842273747646120104),(1308,91277847263391892178780174),(1309,6936818045460759527558),(1310,35063091988392191936053318),(1311,6789163015433541066887),(1312,31131758528153741401669642),(1313,284744949599716521441556217878),(1314,2973999),(1315,120960977617083),(1316,1098998170074448028),(1317,10268844167),(1318,13208332681418425950255),(1319,113810192121991),(1320,8929066404873380405418),(1321,1094498968963571890),(1322,96718234826095207838384153),(1323,136350246838327),(1324,792320315233275877971072516128),(1325,995415378779332754),(1326,1878064824006098994),(1327,18136064262251954405949466),(1328,120410617757896),(1329,1117025764267008173),(1330,1053962723153674387),(1331,1117027414004408500),(1332,1099006964556718218),(1333,91276814245717717129936913),(1334,916185044975410292786373419106),(1335,1053959423410921610),(1336,11621966739224950030378),(1337,604188189753717385469403299995),(1338,15839494325),(1339,1974378),(1340,1117025764334338260),(1341,111829918476942290041921591),(1342,11585073225236054728730),(1343,109411771653779054783848495),(1344,3416427),(1345,8154397743114857177230),(1346,16376365229),(1347,1103514963975757970),(1348,9187573047676051587223),(1349,100616455323795),(1350,35063092006408789468790858),(1351,833262149740863630),(1352,120409074057386),(1353,13892731023),(1354,1089998668676251814),(1355,968389380350853254),(1356,1080969473349263407),(1357,5050852365374812762992500056113287),(1358,747786514375139103323181146126),(1359,83568722632727),(1360,134155184119995),(1361,824258249557745814),(1362,12322906976431257542726),(1363,136903694655641),(1364,10402971706),(1365,118211594215559),(1366,121510599164104),(1367,936862535503896711),(1368,15975362285431414972430),(1369,120410952851598),(1370,134704738697353),(1371,968389382498336903),(1372,1072111388281020389706378379311),(1373,9187564045974623625361),(1374,7084387452663326171179),(1375,121510196502728),(1376,118208238690451),(1377,8634112159971199967296),(1378,13245041498890371907606),(1379,1017933926738837618),(1380,136904768684149),(1381,8486326530506415587462),(1382,8486326528306452783238),(1383,106115020226720),(1384,12765664862997775466522),(1385,15436898479),(1386,1859759),(1387,17833685210871661313736710),(1388,74960522106096258303393944),(1389,87971266175115),(1390,134155184054453),(1391,1094477526070509718),(1392,7674696810111240904840),(1393,73450730012249808406995078),(1394,869297544030929050),(1395,106115221528736),(1396,15839469781),(1397,129207314784410),(1398,73146911988722732079726738),(1399,1896063827473743894),(1400,136905573990569),(1401,118211594494102),(1402,2332742055024220923773504356761679),(1403,120410617782426),(1404,1094498968359362743),(1405,16107700353),(1406,38689574245281106435366974),(1407,130304812941480),(1408,103366643826845),(1409,120409141239986),(1410,70427603630808318149271692),(1411,73148092724462484783751307),(1412,13893107841),(1413,133605092925618),(1414,1099011914909311159),(1415,120407261945998),(1416,4908922549542039583741427319242799),(1417,693638465322098827),(1418,102815746965565),(1419,136902151184556),(1420,8966176068551893532811),(1421,869295894494970001),(1422,1035925232752582790),(1423,100616656593031),(1424,1121502422705234089),(1425,10335993889),(1426,134156727500975),(1427,1121530463473066152),(1431,118761685926023),(1432,106113609965617),(1434,972865490711117959),(1435,842274297670393994),(1436,15975159621249294188566),(1437,8486475169637500305608),(1439,8486331036855090659496),(1440,13208413754460270772294),(1441,824256049930616982),(1442,968376736504135827),(1443,116010826260627),(1444,1121529913046130869),(1445,1121530463808970968),(1446,136905506963666),(1447,136905507045596),(1448,1080992019110232231),(1449,891425031574052344718489616454),(1450,130871532991395295157149734),(1451,1058466323049701515),(1453,55919534564749182701256838),(1454,120960038035644),(1455,10738647179),(1458,101167352135815),(1461,12282159242),(1462,846779546028163215),(1463,105563317993505),(1465,1121526063614623928),(1466,120410617389210),(1467,124806113878154),(1471,981886983818403975),(1472,6899906528621179781254),(1473,129757137608891),(1474,968374536943911051),(1476,1040449725516931207),(1477,9799082127),(1478,1508769654561849426),(1480,34759974995184208725999622),(1481,106115489857593),(1483,599227965676834873488524402834),(1484,869298093719552153),(1485,198463056855046),(1486,1544798451580813394),(1487,284758853980834210783664201807),(1488,118208238592135),(1489,120960977551547),(1490,113811735707783),(1492,72542670448848202592682128),(1493,1085473625619144864),(1494,1099010266179010764),(1495,120960977551387),(1496,1121526064285843656),(1497,868454),(1498,1035943925054292115),(1499,103366642786331),(1500,118211594018951),(1501,118761685926041),(1502,14832697501),(1503,1639371844329496620),(1504,8929206035155875692742),(1505,1085473625686147217),(1506,118211191816345),(1507,106114684625049),(1508,133605831139541),(1509,972895730301067417),(1510,133605830860978),(1511,133605830877365),(1512,12953518237),(1513,13872496542763753201720),(1514,130305953980587),(1515,12953329680),(1516,198465338834984),(1517,100615851294873),(1518,129207382007947),(1519,106115422830746),(1522,1089975025887764626),(1523,73146911988722182323912850),(1524,8929066404872709161106),(1526,133605830910133),(1529,8855274904080005603375),(1530,1099011914909573335),(1532,1053958323832209555),(1533,73148646126798443791212718),(1534,27717009470),(1535,70729097265498520244568235),(1536,1089990971021205705),(1537,8929264583050610270409),(1538,1666466566462398514),(1539,599233709255209296722970951818),(1540,599233709292125307270466224332),(1541,1094477526137757862),(1542,103916399657128),(1545,1121502422705299632),(1546,134156593627341),(1547,8929061901822569136274),(1548,1089998115900416135),(1549,136903762043084),(1550,1040450275608289415),(1551,136903761952921),(1552,118209849516192),(1553,103916265373864),(1554,1121523865061171353),(1555,118209245298823),(1556,136904768413877),(1557,129207381745837),(1558,136903963140277),(1559,103366643679389),(1560,8929070911221921120426),(1561,1090000867967975594),(1563,842273746773524627),(1564,1121529912375042229),(1565,1121523865061089449),(1567,1121523865061040297),(1568,136905640738984),(1569,1094498968963309715),(1570,1121529913717514440),(1571,8892393620597372199057),(1572,1121530463204679852),(1573,130306826453197),(1574,1121529912576647383),(1575,129756399468732),(1576,1094478076094898330),(1577,1121529911972421813),(1578,120409141239978),(1580,134156593365165),(1581,9187573055922724569288),(1582,9187573055922657452232),(1583,599232500292500697545736077446),(1584,8892199941072705986734),(1586,195166803951656),(1587,113809990828177),(1588,9187573055373639614641),(1589,111834825837838182355058738),(1590,113810192154769),(1591,1121528264047395029),(1592,134156190711981),(1593,1121526614914212056),(1594,9187568539678377894089),(1595,106115557064872),(1596,12953559208),(1598,1842034374364004401),(1599,106115422896298),(1600,1121502422705299616),(1601,121510599155912),(1602,70729060353993773749002378),(1603,1121529913046393045),(1604,851282596369686674),(1605,106115489988765),(1606,101167351930931),(1607,13355924648406880313355),(1608,1089990971155439762),(1609,102814404690054),(1610,1117025764669882573),(1611,1121523315305160857),(1613,1695856),(1614,1080994218402029740),(1615,12618090910408166268950),(1617,100616052621459),(1618,98967926202513),(1619,968374537145409671),(1620,136903694680245),(1621,6863017558368784269427),(1622,1121530463473434833),(1623,133605428265141),(1624,133606502006965),(1625,2974031),(1627,70730278001255868624650444),(1628,1099010266178748593),(1630,100616052613262),(1631,113810192122001),(1633,931005870027791523546487750760),(1634,116008611299462),(1635,12215238719),(1638,6936818045462168944774),(1639,1116992773347090489),(1641,1747432393037717551),(1642,1819489987075645487),(1643,120410617757883),(1644,102816485294234),(1645,133605831155925),(1646,111829881547431942942285874),(1647,981904030141407378),(1648,1094478076094881962),(1649,106114214731921),(1650,106115020095641),(1651,1094478076094660755),(1652,1121529913046163637),(1653,106115221553297),(1654,103366643761299),(1655,1099010266178748588),(1656,977399328853729337),(1657,98967926169768),(1658,128107534688406),(1659,62266099870727869073277062),(1660,7933036814230610911367),(1661,120410617741466),(1662,62266284428242797739458694),(1663,1121523865061097589),(1664,1103514961828012178),(1665,103366643679371),(1666,101716906614955),(1667,972895730300936330),(1668,136905507045564),(1669,8486321992267675230262),(1670,255045269358192319330250965014),(1671,15975159617400802197518),(1672,10537279627),(1673,941365585442832528),(1674,1121530463808970936),(1676,6899906535768877908119),(1677,842274847292006575),(1678,8966153571994233585811),(1679,118207634620554),(1680,131957100322997),(1681,98416425255046),(1682,986403230916870298),(1683,8966135548799832473746),(1684,75262458390573988053221520),(1685,124258908258418),(1686,1925222),(1687,986406526632673414),(1688,73753330280427306270163115),(1689,102816485359786),(1690,8486470663288824971398),(1691,69521315270132644193656966),(1692,55617118610871343442477204),(1693,102816283992234),(1694,12885418039),(1695,9187577558973266985127),(1696,13577312602188029632529),(1697,9187582050477058711698),(1698,117112015798416),(1699,13577348635934797389872),(1700,14429642890),(1701,968391031765778567),(1702,968389382498336911),(1703,599229175598801197092744413318),(1704,8966135553199758000274),(1705,128646820257835),(1706,1695850),(1707,106115422945456),(1708,128655343083563),(1709,14832853020),(1711,74962293209714411527602344),(1712,136905036882101),(1713,1121502422638133417),(1714,4722659250934043246624),(1715,73148683042805687247913099),(1716,599229174639565999459250823302),(1717,12765628834750780792858),(1718,132505379938449),(1719,4908912642396202648349303235002568),(1720,9187460452737296728210),(1721,13355929156955920621615),(1722,130304208887976),(1723,1099008064873668765),(1724,1121502422369714342),(1725,1121529911771070632),(1726,6936818041062713122950),(1727,1121523865061171383),(1728,103915929870504),(1729,869295344739156113),(1730,8486484144393913065499),(1731,136349643120727),(1732,133605830647955),(1733,4908912641489139218137072927146134),(1734,134704335896755),(1735,1094477526137757831),(1736,136353804386393),(1737,6899911046515666509959),(1738,8929061902373466046630),(1739,74053827723371437601710247),(1741,106114953126033),(1742,119311374590104),(1745,128657693171867),(1746,73146875099735434166681735),(1747,106115154485408),(1748,869298643811033260),(1749,13208386729564038815782),(1750,74960522106096258035064984),(1751,1974318),(1752,106115154485424),(1753,869298094457921712),(1754,108202698242195238399959087),(1755,9150675047680855924891),(1756,995413729243398294),(1757,74055635513298410416554126),(1758,599232499111769452597506064552),(1759,9150643512587792605357),(1760,109412029908202684592807978),(1761,101167351849095),(1762,136905507012792),(1763,9187573055373639614631),(1764,1121498024323219628),(1765,136901614297260),(1766,100616052646035),(1767,75264635363083714307678375),(1768,8154424767462272884882),(1769,74962330121231250302075052),(1770,75264635363083714307678358),(1772,2332732137901572505995236178280458),(1773,120410617364555),(1774,11437499272096421175318),(1775,1094495120404078731),(1777,9003105611335123452051),(1778,846779546028318867),(1780,8486430115490425069607),(1781,8929061901822569136263),(1782,112443752355270242096021554),(1783,27918336062),(1784,27717009467),(1785,28992077886),(1786,4722659250934311747616),(1787,6530723898583773806624),(1789,576493741612089370),(1790,136905506914492),(1792,9187577545777181294761),(1793,891425031574052344718489354278),(1794,2176963526717933445159),(1796,7504788693721075031186426613301288),(1797,1121529913650503862),(1798,109411956121223638827786285),(1799,12953296953),(1800,9187577554022981533865),(1801,134155117068476),(1802,91276187042908412123127846),(1803,950361788171845811),(1804,133605428469948),(1805,8929206034605582499975),(1806,11585037196439035723823),(1807,132503232192657),(1808,15839207605),(1809,120410416005259),(1810,1121529910496002205),(1811,75264487744095128357609640),(1812,1121528264315543731),(1813,936862535235256395),(1814,123324084731801904668377138),(1815,9187559541273404022956),(1818,7261399777570449922909246547361830),(1819,8929075414271926919334),(1822,106115557105809),(1823,9150404801458388541468),(1824,9187573052623585460403),(1825,75264487744112721952964777),(1826,869297544769151130),(1827,9187577548526832779416),(1828,75264192524147749270519960),(1829,9187573047676253159636),(1830,1085484071852146845),(1831,103916399591592),(1832,12685107368),(1833,118210453250190),(1834,132505916629165),(1835,108207236141237370949656623),(1836,614076294750996169974489481358),(1838,8634067138824709456011),(1839,55617266144289887205113992),(1840,9187564034427402395801),(1843,1094503914618151085),(1844,1121529913650028701),(1847,11585037196439035699226),(1848,8634098644228005576842),(1849,1121529912375025817),(1850,13208332681419566997542),(1851,9150512902143969075257),(1852,1121530463137374361),(1853,129757070459037),(1854,109411734719758510718410799),(1855,195610243976937196917075599370),(1856,9003105606937009922230),(1857,136903291977842),(1858,66499000721098818089771142),(1859,106115490054297),(1860,584377218714131865593621889192),(1861,108203104088588605979025455),(1862,69521352181640139468365958),(1863,133057081778349),(1864,9150639005135377129515),(1865,8892199939972187553945),(1866,1099010266178789557),(1867,8855491099955487432747),(1868,1080963428250927248),(1869,8855364976073895190575),(1870,1094506666551378101),(1871,120407261847691),(1872,1049444828600271017),(1873,132504104665261),(1874,9187577544676797251736),(1875,9187442422394056515736),(1876,1121523313292009641),(1877,8855473044873370263623),(1878,990912328303599755),(1879,12953428113),(1880,1040432681274458250),(1881,9003105606939157668054),(1882,75264598406561664846864536),(1883,1634839654044090394),(1884,11437814574651831443511),(1885,8965959893569615552647),(1886,69521167673662056447795350),(1887,8929210537655454359691),(1889,134156190752941),(1891,93696215596106098189680687),(1892,7121285486749557293206),(1893,120409141239968),(1894,8855504605810728960144),(1895,1035937327380496551),(1896,100616052547719),(1899,118209245290641),(1900,120408805474451),(1901,113809789468811),(1902,8855306450726129352848),(1903,15906685155),(1904,1053939631262097546),(1905,113810192146567),(1907,1094498969097773234),(1908,113809789468807),(1909,8633778846318163615771),(1910,534854175943384603354314457224),(1911,6862891440529069260833),(1912,9150449851754151936057),(1913,118761685377159),(1914,10805813264),(1916,1121528812863414441),(1918,80274080784518),(1919,102266997989527),(1920,968374535937302673),(1925,85768014356507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217a594c5fb164d 0x30c24bac9750d66 0x16cc4744b2b9466 0x239411888e30c2a) (w 0xb8c4534b2d9142 0x2cf62fc8c729667 0x3baa5accdcb1621 0x62a5b0c8dd1c3a)) (q (w 0x27ac5848c1b0b4e 0x230a5b1c59d11b2 0x14145cd4b679612 0x3fc5a98081001e) (w 0x1e943e3894d04fa 0x2cb43f087db0ea6 0x27ac35a86f70462 0x16cc1cd8afb0cba))) (q (q (w 0x238c21588e511d2 0x1a947594b2d96ce 0x156c46c8b9f11d2 0x2da64688b6713d6) (w 0x92c5b8c0630ecd 0x1a943708c0896f3 0x74c1be895896f7 0x2774347831b01b2)) (q (w 0xd445ac8b7d93d6 0x19744f586b50dae 0x21e443786470c92 0x2d664508afb0c9a) (w 0x30c25b8cb7114d1 0x1b9c5b88a331b92 0x191c5bd863f1812 0x2dc658489eb15f6)))) (q (q (q (w 0x1eac3b18749111d 0x2c3416b84f701fe 0xd445b889dd0d1e 0x18fc5bd86d716b2) (w 0x27ac2ad8b090dee 0x10ac326886f0c8e 0x2bec32488e311a2 0x1dbc593474996ce)) (q (w 0x2de462a476f93d6 0x2bec3268647039a 0x74c12f8c54964f 0x30243728b2716e3) (w 0x2c246b0876f0d4a 0x1d2457d864713d6 0x2dee1338b58964f 0x228459686a51a12))) (q (q (w 0x1d2433b829b164e 0x11ac2b888d116d2 0x156c20f8421089a 0x1924471886f13d6) (w 0x193443c864711ca 0x19ac5ac444d95f6 0x2bec4ce86e9150a 0x306c5b18c148e93)) (q (w 0x21bc4f5874916d2 0x191c472864911c6 0x228457d864d10f2 0xb5c34f888e8e93) (w 0x18f406e80a50cee 0x1b34368842511d2 0x1d2434d86af0d4a 0x192447189eb1142))))) (q (q (q (q (w 0x193443c864711ca 0x1e02052c44d15f6 0x173c11980830852 0x1d4c3e3827d0502) (w 0x2a343f087db09fa 0x16cc37b84790c26 0x3ab40b788108e93 0xb943a488d9133a)) (q (w 0x126c32388e516ce 0x192447181df0536 0x1d2657d864d10f2 0xa042e784bf0c25) (w 0x1ff43a989290fba 0x77c3a486831002 0x21e45b3869f111e 0x238c2d986f70c9a))) (q (q (w 0x2bec32388e50c92 0x1c6c37744bf8536 0x11cc23c88d9133a 0x1a0c3fe87dd0c26) (w 0x16cc33b84bf05ae 0x1b4421288e90c7a 0x1a6c35786a50d9a 0x19244718b6713d6)) (q (w 0x113457d864711ca 0x19bc3b744bf814a 0x19da38dcafb0ce2 0x1d2657d89eb1652) (w 0x10945b48531196d 0x1c6c3a4863d1836 0x2c2422680a5097e 0x1924471886f13d6)))) (q (q (q (w 0x29657d864711ca 0x11e44688e4b12e9 0x228446c823116c6 0xef42ce85a70b42) (w 0x1bac3748749084a 0x27ac33b86cd08d6 0x191c472886f16ce 0x2ba457d864d10f2)) (q (w 0x1baa226c0a50c56 0x2bec338871b16f6 0x77c17181f0897f 0xfcc44741f18dee) (w 0x21e4450823103e2 0x238c47485b30536 0x1d4c508827e87e7 0xb5c70f86831002))) (q (q (w 0xa6c5b38afb0dee 0x23442b88a608e37 0x1dc423988d909ee 0x1f1c30c82ef0d02) (w 0x1d2c3a68a81146a 0x1a7c44781df04fa 0x193443c8b670e36 0x1ac434d829b0dee)) (q (w 0x1a9447485b30da2 0x294315844d097e 0x239432488e313d6 0x234238dcafb0c8e) (w 0x12840418c1b0e56 0xb6c3508a310936 0x197434086830196 0x23a42d9829b16ce)))))) (q (q (q (q (q (w 0x223c43c822b11c6 0x89c52881d30402 0x1a9436883f30e36 0x193432388e50d36) (w 0x12fc3588afb0c92 0x27ac052862b089a 0x32c5aa88008197 0x29440ef81d30596)) (q (w 0x21e44718b67111e 0x1b441f9829b0dee 0x1a6c4f586b10d4a 0x1134052862b097e) (w 0x1924326864711ca 0x32e38d822715f6 0x23421f9ca1116cd 0x10ac1a68749822e))) (q (q (w 0xfcc14084c703aa 0x20043fe87530f36 0x1a7c16b8e1f0d06 0x16cc38d860f0196) (w 0x1ac435286d111d2 0x113414d84bf0d36 0x239443c80a50c56 0x1924323864d11c6)) (q (w 0x2d9c57d89eb0dee 0x23a44cc88d8814b 0x19245a78abb11c6 0x13645b38afb13d6) (w 0x35b42b688d10cda 0x2bec2ad890313d6 0x39bc45040cb814a 0x1a0440087191746)))) (q (q (q (w 0x52c1de869b0b66 0x313c37488e509ee 0x344c32385951a4a 0x316c47484f1095a) (w 0x27ac57d8b091a8a 0x191c6a983a4889b 0x12fe4508afb077a 0x8c42248cb30c31)) (q (w 0x191c47285b308f2 0x1c6e5b38afb1142 0x1a8416d8c21111d 0x186430986830456) (w 0x11243cb8a81146a 0x191c47285b308f2 0x72434d86d10402 0xf5c1ec86e903a6))) (q (q (w 0x15d4377871b07a6 0x113446c899911a2 0x12b4474864911c6 0x35142788c5b0936) (w 0x27ac2ad8b090196 0x13645b38afb0cba 0x32e05284651206 0x2ba457d866d0149)) (q (w 0xfcc57d80a51ada 0x29657d8daf0196 0x32e12d82570749 0x3fa1f9cccf1de1) (w 0x17442de4465973a 0x15842d98b8c8e37 0x1fc0ce476f8a02 0x16cc0ef8d0c833b))))) (q (q (q (q (w 0x223c47288e306b6 0x2b123cbc6f710a2 0x16cc43685cf06a2 0x192445a8b3b03be) (w 0x1bdc43c8b09116e 0x15540768553084e 0xa2c36a4975814a 0x2cea530cb4b1333)) (q (w 0x1e5c4ba4abb8c92 0x21e455d86471806 0x154c21386790c9a 0x2eec584888f01da) (w 0x1e5e0528555022e 0x2bec28089eb11a2 0x1a3a2c0c58109ee 0x25d647486a510de))) (q (q (w 0x13dc57d858113d6 0x23a453884be8b03 0x18f4118881d0dde 0x11ec47288e30846) (w 0x29458486470c92 0x165c0a5859508e6 0x18d423d481d9142 0x207443c4a718c7a)) (q (w 0x34a240eca470c9a 0x17413981a7058a 0x164424a806300ae 0x11c427781c880af) (w 0x130c014801b0352 0x5b400481131bd6 0x74c02b859b02d2 0xd445888ef906fe)))) (q (q (q (w 0x1b7443c86b10dca 0x1924323864d0daa 0x168435a865d1612 0x26742fc89e50b46) (w 0x15e45080a5103a 0x2944788e210dbd 0x27ac02b88d891e3 0x2aee57d84f70b02)) (q (w 0x3154031823f1429 0x2b160b7859b07ae 0x2bb6003806315d9 0x3be457686471429) (w 0x5bc2cd8ac503a6 0x279458488f11576 0x236440e899d0bf2 0x13dc2c089eb014a))) (q (q (w 0x26742fc8c7315f6 0x16044f588d9103a 0x160657d80a509ee 0x15c4f580a51679) (w 0x27ac57d881d133a 0x2bea55dc59b02de 0x3be40e94b278c8e 0x27945848ac515da)) (q (w 0x1644052899d0bf2 0x23c402b89eb103a 0x2c9c24a899d0bf2 0x2bec4f5881d0b42) (w 0x17e46398abb1612 0x2bec052881d133a 0x16cc546405793d6 0x192436a88e30d36))))))) (q (q (q (q (q (q (w 0x279447488e50c56 0x18d423989eb014a 0x27ac05286d4903b 0x223c06e88789577) (w 0x3be4450864d11c6 0x1b840e98ba30c92 0x207455d869b0d62 0x27ac05289e511d2)) (q (w 0x18d4472863f0c56 0x3762c08afb0cd6 0x1864063804f1bb1 0x1f7425f83a10b96) (w 0x20043fe87191252 0x228443c86810462 0xf5c32685b304a2 0x1a6c47281d3077a))) (q (q (w 0x191c53a86ef11d2 0x267462e88e3182a 0x17e42fd85f11762 0x21e2027c9eb0bc2) (w 0x238c33b864d089a 0x1904377864904ce 0xe3a226c41f0b42 0x155c36e8bc5022e)) (q (w 0x19dc323845d1812 0x279458486ef04ce 0x10840e688f1014a 0x11764f5844d1762) (w 0x1eea25fc6e50da9 0x2ed428d8755022e 0x1b7443c83511622 0x197432486470c9a)))) (q (q (q (w 0x27ac05289e50d6a 0x12fc3758d8d0c83 0x2ec4210845d1116 0x27ac05289e5089a) (w 0x222c320444d9142 0x3be418088a10b3e 0x2944f2844d03a6 0x190225fc9eb11e2)) (q (w 0x1bbc35783e902be 0x3be418084bf0dd2 0x23c4450844d03a6 0x15c06e804f13ca) (w 0x27ac0528afb0b02 0x2fe46808810889b 0x3be457686470c9a 0x1ba422e8ba303a6))) (q (q (w 0x13c47880a513ca 0x37457d858100ae 0x1176226816f13d6 0x3be44b783130011) (w 0x2fe45fd86e51446 0x191c32686d50dba 0x11744ce859f13ca 0x374027844d02de)) (q (w 0x160457d80a500ae 0x2044450404f93d6 0x36432686470c82 0x14ac445851d000e) (w 0x15e4f580a513ca 0x35c5fc86411141 0x1ba4357851d01b2 0x2944f286470c9a))))) (q (q (q (q (w 0x13c57d805713d6 0x3766b7851680af 0x2d3c37483138d5e 0x17e402780a51612) (w 0x27ac57d80570be2 0x2fc4378e4a889b 0x17c4226852b01ba 0x29458480570bf2)) (q (w 0x15e02789eb15f6 0x27ac0528b7d136d 0xe142178154889b 0x1f1c3db88070b92) (w 0x2a343ed87df0d46 0x113447485b30c26 0x14ac1848c2d1142 0x238c2de85210d5e))) (q (q (w 0x17ec2f8842503a6 0x1ad457d85e10bf2 0x1136472847913d6 0x11e42d98ac91519) (w 0x27ac05289e511d2 0x23942268a2508bb 0x18ac31f863d0c6a 0x23642c08afb00ae)) (q (w 0x192457d4057809e 0x99c34e8a3c889b 0x234434d81d30856 0x1e5c37786e914ea) (w 0x191c47285b30b02 0x15c4ba844d11c6 0x12fe57d804f13d6 0x1ba4468869b0edd)))) (q (q (q (w 0x12fc26c85178f2e 0x191c47288e311b2 0x27ac02b8975089a 0x236225fcafb009e) (w 0x191c47288e30a2e 0x27ac02b8975089a 0x19da28bcafb009e 0x17ec28b84d9187e)) (q (w 0x2bec4f580a5097e 0x2bd42f086d4897f 0x1e5c2a388d10d36 0x11e42d984bf0b3a) (w 0x1604052864711ca 0x25d422688e311b2 0x2bec02789eb00ae 0x10ac53088d0897f))) (q (q (w 0x1a6c3ed87c70b92 0x117454686130bc2 0x18d447284790b66 0x113447184bf0c56) (w 0x13c46c805712ea 0x2bec0528b0913d6 0x11c381404f8b02 0x24a43e88b5280af)) (q (w 0x115c23b87fd083a 0x119454686810d7e 0x2962d9842b147a 0x6aa124cb790491) (w 0x1404f8acb01aa 0x2d9a20ec10d000e 0x5ac4b7404f809e 0x228c3928884889b)))))) (q (q (q (q (q (w 0x14041684457953a 0x22843de886288bb 0x305a232c04f1166 0x208a25fc0050226) (w 0x151228bc683141e 0x39dc45645479412 0x17c615886668b03 0x3592320c7a905a1)) (q (w 0x2084224469d854e 0x1dbe52e8dee8d7f 0x166a3cbc4271529 0xc9c1c8448b8916) (w 0xc8c19547d18da2 0x1b5442c86dc8647 0x1f6e3ee85448657 0x391a353ccdb0d4d))) (q (q (w 0x1f7e35289b7183e 0x1a7240ec0d90605 0x3424595469d8e02 0x74a410c25f04d6) (w 0x33bc1908dd31642 0x74471748598472 0xf4c28186ea91e3 0x27ae1988e0292eb)) (q (w 0xe5a51ec79d12e1 0x36246e84a5d8382 0x19da53ac3b50d32 0x35c28c4a8d9ada) (w 0x1f5a54ec52b0b1e 0x11e41c247d793fa 0x223444488930a02 0xa0c12e8bf293fb)))) (q (q (q (w 0x341420b425d8502 0x13d45244abb8832 0x10ac409897089eb 0x13e627c80fe9027) (w 0x374a562cae7009d 0x1f6c30c4ac99a42 0x22ac1ae889a8fb7 0x25941228be695cf)) (q (w 0x2bd659c8df295db 0x2bee0278e8f13d1 0x1522584c6791359 0xa9c13e454985c6) (w 0x2c9e0868c369623 0x1c5e0c087171bb9 0x2852594c23109c9 0x2cb6003817117f2))) (q (q (w 0x2ce61ec815d076d 0x2ab259dc5311491 0x2cf60a0814508da 0x1e3a580c3d91601) (w 0x283c635478f848a 0x231466e88be9697 0x2d4e46088cb118e 0x1cfa501ca0311c5)) (q (w 0xc7c46c4b55877a 0xfaa18fc8e911a2 0x10ac22e4b598226 0x2cc131824a88bb) (w 0x264e4c988ae96c7 0xfc31e84ed0ced 0x8942368137156a 0x238425e88dc807f))))) (q (q (q (q (w 0x12f625e8866826f 0x21f443d85d710ed 0x20da2ebc88110ea 0xd9a43bc83d1026) (w 0x2d4c468881313f6 0x7f441187a5141e 0x191c523804f0bae 0x1b94325854f152a)) (q (w 0x19408b80ed076e 0x1fc43b454f8ab6 0x21dc3258b5290ef 0x37cc507875304fe) (w 0x353c2eb81fd1046 0x89c1d482450c92 0x2a1c14d82cb0a9e 0x13c36b855b007e))) (q (q (w 0x113403285fb1df2 0xb5c326811702d6 0xcfc07682f705f2 0xfe5ac80030686) (w 0x153e41187a51209 0xb5c4748a03063d 0x45c2ad82f901da 0xbe40768904863f)) (q (w 0x7f44b84877822e 0x3a840e9487b809e 0x21dc3d4887b1c8a 0xb5c2eb831f0dba) (w 0x5ac19f80ed05da 0xbe408b8b590cb2 0x35fc750844c863f 0x19a22ebcb59067e)))) (q (q (q (w 0x135c26c89351532 0x31bc2ff8425090a 0x1fac2ad8097089a 0x178402781fd17fa) (w 0x1b744738003030e 0x2d6419f85d70ab6 0xc7c2ad8117007e 0x61e32a865910f2)) (q (w 0x196a18fc44d16b1 0x5ac01f83d11afa 0x2d64001831f13e6 0xc7e08b82f90b82) (w 0x196c223c4470899 0x61c2e081170006 0xbe41a18b59007e 0xaec59c81c88baf))) (q (q (w 0x333415dc26703a6 0x90404a87410532 0xd0c176831f0bae 0x2d640b581030006) (w 0x140409b4187830e 0x49448241378d0a 0x1dd43d4840110a2 0xa9c39f8bfd10f6)) (q (w 0x1e3c1de887903fa 0x2f7c47388b3009e 0xbe40c382450ca6 0x40c08b803f01da) (w 0xc7a092cb5902d6 0x45c75f816b1ace 0x61e5ac812505f2 0xc1a184470ad1)))))))) (q (q (q (q (q (q (q (w 0x5ac6b385c1007e 0xbe408b8ebf0ece 0x248a01fcb59024a 0x69c0c3803f0576) (w 0x4946a783a90b5a 0xbe408b810302d6 0x2d6400182ed05ee 0x496296851c807f)) (q (w 0x23420c3c67b11cd 0xaee47488d909e6 0x2a8a18fc90f0011 0xde40c2434385e2) (w 0x111e37a88e48753 0x15a6108818f1b29 0x17da223c4471141 0x228441d88e500fe))) (q (q (w 0x170623188a08b5b 0x3452090c4550241 0x30e222ac3730d52 0xdcc17886a9024e) (w 0xbc607b8180824f 0x1ffc2ce87b70261 0x140413586870dde 0x10544748a0311a2)) (q (w 0x195470d8d9311b2 0x19440b783ab05f2 0xb5c46188a11552 0xde40788349069a) (w 0x175e0a586f70032 0x3c42eb81131551 0x1aa61e88c808baf 0x3c4450803f1379)))) (q (q (q (w 0x1d9e2eb86f70032 0x370c45082f71305 0x175c3b381ab0692 0x1bdc078801906f2) (w 0x196443c8cc703fa 0x365c6ea45d79186 0x641bc834d0692 0xea61d480188ecf)) (q (w 0xde40f48c411b9d 0x180a1d4c3a90032 0xc8436b846b0cae 0xde415c89b9123e) (w 0x208a3ffc0191af2 0x156c34784f715de 0x2a244db86a5117e 0x105471b86530b7a))) (q (q (w 0x175c1d487ff0cae 0x1d9c076801906f2 0x33ac48043a98cb2 0x240459488e48ecf) (w 0x33ac43c88a111ce 0xde43288655163a 0x9601281d50032 0x1ffe6c18d810835)) (q (w 0xb0464088191c6d 0xde467581c3058e 0x32e240cc0191af2 0x365432888778d4a) (w 0x641bc8c131d32 0x111a40cc0251032 0xb5c40c83bd0ca2 0x21e401280191af2))))) (q (q (q (q (w 0x106c1088ba8804b 0x20660ea8b28888f 0x941a689011aaa 0x239c450801906f2) (w 0x70c65f487d90f2 0x230c012887d1103 0x3202012c5d70752 0x70c1bc8da70ffe)) (q (w 0xf841608c128753 0x941d489e88583 0x239403a85f68753 0xb5c0ea8dbb1142) (w 0x1ffe1a688790692 0xef43ff86511185 0x7bc20a8d3f1b8e 0x175c1a681e90422))) (q (q (w 0x1eac48247ff86ea 0x8c428d8597017a 0x239408681170332 0x230c32889011142) (w 0xef437286af0ab6 0x105469f8dc71876 0x7bc10b8879088e 0xdd41d481e90422)) (q (w 0x15f210bc7ff01da 0x19442de8a890d4e 0x106c09a846b0bea 0x230c6e2821d136e) (w 0x73c3ff82171b2a 0x944f488e706ea 0x964f48024842f 0x3b7432a8d7b1b79)))) (q (q (q (w 0x85c1d488c306f2 0x1ac474a43a9804a 0x614353c1d3088f 0xea43ffc65306f2) (w 0x230c3258025042e 0x1f2c327869e804b 0x85e6d882ed06de 0xb5c34d8a030a2d)) (q (w 0x27bc34f8cb911d2 0x304c46186550ca2 0x941e8801906f2 0x2a0a1d4c5d7142e) (w 0x39146e18b8316e6 0x84476781fb04d6 0x1a7c01f834d1d92 0x304c1bc88c30caa))) (q (q (w 0xea44f4802507a2 0xfc1a64025942e 0xea61bc8d7903f7 0x2fa012c8990049) (w 0x1bbc6288a750b1e 0x27b457c83d70c7e 0x9c56f451785f2 0x399c0e947cb8052)) (q (w 0x8475d487d9466 0x2654130890e917f 0x9845bb8af884c3 0x986003899501a6) (w 0x362456a85db0689 0x14130834f1426 0x189c43e426185f2 0xd2410985db0b7a)))))) (q (q (q (q (q (w 0x303243ec2f9069e 0xd241098691064e 0x1bba470c2f9069e 0xe6248fcaf9153a) (w 0x247c2ef86d112d6 0x24ec4308d750cb6 0x284c0fb81d311c2 0x1a44193834f0426)) (q (w 0x58a430c2f90692 0x218400481d307ae 0x84c1308899004a 0x21f43488327069e) (w 0x24ea430c2f90692 0xc9c4308293181a 0xd24109887d0d22 0x22430c2f9069e))) (q (q (w 0x45c1b68a0d127e 0x98643082610226 0x380c042871d0f9d 0xa9438985b30096) (w 0x9f414188c50546 0xd3c0ea81f71622 0x89c35a800b16d6 0x37cc3a988ad1196)) (q (w 0x9402788230f8e 0x17c46389c90bae 0xdb61d9823f076a 0x1c7656580cf0011) (w 0x2a640598a6f1269 0x1eec0ea801b09ca 0x195438e8113069e 0x97c131836d0c96)))) (q (q (q (w 0xecc113805f047e 0x984012804f076a 0x22c2131c5d710f2 0x22d445788bb19ba) (w 0x14b4604436d916e 0x294238ecc9508f6 0x168464a47bb83a2 0x325450e847a8f9f)) (q (w 0x5c46424861933a 0x10843578e1282e3 0x7ee0fd834690fb 0xa9447a8a8d107d) (w 0x1c0b848bb854e 0x26408981aa82e3 0x7ea463c16f118b 0x23860f688cb86fa))) (q (q (w 0xc7a48fc90f0355 0x10e40e4431f82c6 0x24fe1ee8e9c9247 0x1dea4b5c2a71d2d) (w 0x564362477b800a 0x260e0028d368d8b 0xd5a070c70101c1 0xfd449c47018372)) (q (w 0x159e2b3804e9273 0x39722fbc0f10bed 0xc4df499593ee 0x1d76002875c937f) (w 0x32124a4c41f1291 0x3c43de49c9800e 0x27be1f78b108f7b 0x91a4f9ca210bad))))) (q (q (q (q (w 0x145664247890e 0x20861338820890f 0x35a23f8c6fd0fe1 0xfbc20249f782d6) (w 0x28367738a74880b 0x1d9a50ec00715d9 0x62c46c47678536 0x95e12b86308317)) (q (w 0xc4a318c29b1175 0x1bfc3ab43138d9a 0xfbe1f789568eaf 0xb242cc24310b1) (w 0x60c581402d8dfe 0x1bfe324875c8307 0x1d3a37ec6fd0ef1 0x2634610474f87ea))) (q (q (w 0x1de61b98e268ebb 0x2e5a45dc173160d 0x4444a0495782ce 0x42e085895c9283) (w 0x253a189c6a50625 0x17d42de494f8202 0x207e0af881e92bb 0x24f44c6c65910f1)) (q (w 0x10e402e81a29443 0x10d62e28434948f 0xa0a2e2c3971375 0x1e1a4ddc617148a) (w 0x18ac05286b70d72 0x302450186e90a42 0x12e432e88e50e3a 0x1f3c46888e30856)))) (q (q (q (w 0x11cc26240a591d2 0x52c2fe85990cee 0xf8420783a503a6 0x159c01286ef077a) (w 0x1e9c3cd87ab0e32 0x14863f481d2898b 0xe9235bc63f0dc6 0x131438c80730296)) (q (w 0x7b400482d10f56 0x74c1a3834901da 0x1bbc1de83e1081a 0x13dc2b3868b0d6e) (w 0x9432488e30856 0x3644076803c80e7 0x1ea407f82d10ab6 0xe8407481d30eda))) (q (q (w 0xf8c1f0840d084a 0x1bb460a82d7077a 0x19342e080730d22 0x2942868bcf1886) (w 0x10ac27b88a10ace 0x16f401288d111c6 0xf632480190c8e 0xf8c3158f0b0865)) (q (w 0x1bb437488a1077a 0x171c26340739542 0x70c41d807f0506 0x25fc3cd87dd05de) (w 0x218c0a883a50ed6 0xef41f188a10b82 0x1cc35b86ef1706 0x239443c8bcf094a))))))) (q (q (q (q (q (q (w 0x12e4323864d10de 0x642b386f7004a 0x1ce46c864911c6 0x118c0a88eb705dd) (w 0x74c45088630f5e 0xef41ee83d107c6 0x1a7a052c8e5004a 0x36cc3e2843393ae)) (q (w 0x2943f481d306de 0x3a3c47486471406 0x1ce32488d900e6 0x1dcc1b784331b65) (w 0x1bbc3768a710d6e 0x29632480250972 0x1544336821508e1 0x38dc2fe8a790a9a))) (q (q (w 0xf443085091b16 0x9425c87cf08f6 0x159c20683d10c92 0x2941ee83e103a6) (w 0x143c01e421593d2 0x263c0f68128807b 0x85401e8597132a 0x74c2b3840d07a2)) (q (w 0x27a405283dd07c2 0xf600c89e90c8e 0xf400c807313d1 0x36fc2de8516807b) (w 0xf4401284b9135a 0x3b740e18da680e7 0x8564f48018814b 0x2a046b9862b1d11)))) (q (q (q (w 0x9fc474874b0b66 0x16f42e088e5179e 0x1924471839b0c8e 0xa6c1ee836f039e) (w 0x36c4166883b00fe 0x1bdc3268879004a 0x22821b7c2150032 0x854326836f18c2)) (q (w 0xf44039852086df 0x1ce1b782150c92 0x20ec26c807f0c19 0x1b242f081c30d82) (w 0x1e9c3d0879b101a 0x23446c8842b01fe 0x1a6c34c8a5309ee 0x6aa219c3e118b2))) (q (q (w 0x70c037819f02da 0x16842d18433067e 0x21e42b388e3004a 0x2bec1f0863f0586) (w 0x191c01e86490b7a 0xddc1a8864d00e6 0x23ac00c81d31d46 0x357a037c21506de)) (q (w 0x6f42d482530956 0xb0c31f882900de 0x159c01e81d315f6 0x6432385bd06de) (w 0x1be10a864911d6 0x67e46c84a50d65 0x214423b812d0b95 0x70422485b3029e))))) (q (q (q (q (w 0x1e7407688e9074a 0x1a444bb87270f8e 0x1d2c3a687510692 0x1fc2d6828305ae) (w 0x35b4112883b03aa 0x17f433b84d908d2 0x218c0cf859f133a 0xef41f186e70dca)) (q (w 0x1bc1ba87e90592 0x22842de85c111ca 0x193443c80730c8e 0x192437b856711c6) (w 0xf42ce82150032 0x6601284b911d6 0x1afc22d89e1119d 0x1be1ee8cae807b))) (q (q (w 0x7ea039c0510329 0x31a41408dbd03aa 0x61420a88790536 0x1bdc00c837907c2) (w 0x1382096c1cd03a2 0xb0409687510f3a 0x170c00c80250972 0x641bc8568825b)) (q (w 0x156c0c04195839e 0xd346ca80ed136e 0xb4a0cfc01906f2 0x7ec6ab8211051a) (w 0x74a10ac01906f2 0x2404140436f8ef2 0x67c0ea81e910f2 0x1e643a987a5042a)))) (q (q (q (w 0x12e433d860d0f3e 0x73c012842b0dee 0x70c00c85c306de 0x369c0ca81d2833f) (w 0xde40cf86a90836 0x4b609685c30032 0x249a0cfc4b90cf5 0x641bc85f51b8a)) (q (w 0x74c471821506eb 0x238c6ab837486ef 0xde40e98377058e 0x327437943778032) (w 0x71c723857d0c9e 0x3b720e3c01906f2 0x1de42f981c70cae 0x1ac46148ca907ba))) (q (q (w 0x641bc8377039e 0xdd40ca41c78a76 0xdde6d381d3032b 0x71c35484338836) (w 0x71e096801906f2 0x7ec5ef81f71551 0x118e00c83790736 0x21f42cd8b470a35)) (q (w 0x239423984a5131e 0x12e433d864f0892 0x7dc00c8379004a 0x75414087510f3a) (w 0x342447184631b2a 0x21e4766829b04be 0xb041f08185082a 0x744096853b0dee)))))) (q (q (q (q (q (w 0x641bc81c7039a 0x39146848956825b 0x355c1e8821504d6 0xde40fd81c311a2) (w 0x306418241c78032 0x6141358d091b16 0xd2401284b903a2 0x85600c8379022e)) (q (w 0x85416981f506dd 0xd340e1840f0422 0x85600c8379022e 0x7a46e3841d13b1) (w 0xf840e9837503da 0xd3410a8c131b62 0x9425c81c3022e 0x856468801906f2))) (q (q (w 0xdda096c12d038e 0x1aa40e3c41b158a 0x4b600c8379025a 0xb4e00c8379038d) (w 0x6141608a1110f1 0xc1600c8379004a 0x1eba10ac21505a5 0xde41ba85bd1d6a)) (q (w 0x21e432986a70032 0x7040e1883b00fe 0xb4e00c8025060a 0xdbe00c83790865) (w 0x85429d82d3038d 0x85a0e3c01906f2 0x84451b81d3016a 0x7ec6ab83d1060a)))) (q (q (q (w 0x641bc812d038e 0x11ac544857c816b 0x371466d834d026a 0x1ebc0f485bd136e) (w 0x61432981d306ea 0x3ad2096c01906f2 0x2fc72341c79512 0x71c30d8b4f188a)) (q (w 0x26dc6e2846b0cb6 0x12e41a68d950d4a 0xdd400c8379004a 0x2d605a88e6838f) (w 0x365420a8ecd1a11 0x7341f081850582 0x641d4837903a2 0x26dc09a81c6842b))) (q (q (w 0xde41a68d9503a6 0x641d4821506de 0x74c0c28dbc838f 0xde463481950ef2) (w 0x240453542158032 0x25fc0e182c19076 0x239c45080f10a8a 0x2d443c81c703aa)) (q (w 0xde46ab8db10836 0x355c09680250032 0x641bc841b1b62 0x6543ff8018825b) (w 0x2960528195825a 0x193c0e3881911c9 0x21e445080f1014a 0xa6c05a8215032a))))) (q (q (q (q (w 0x84422640a5825a 0x64096837903f6 0x33b40fb8009014a 0x844146821719e6) (w 0x4b400c837903f6 0x124a05ac0a507a2 0x196c619878f0b22 0x24ec1358b83016a)) (q (w 0x85c67981d317be 0x7ec1e88211051a 0x9425c812d014a 0x64032801906f2) (w 0x28d409b89fa8033 0xdac45540258ede 0xd8c2a140a59092 0x4b61088b42816b))) (q (q (w 0x4de6fe8aff169d 0x239c475890b1985 0x2b9c442419593d2 0x22e41ae88fc838f) (w 0x9bc5a74215912a 0x19ec22442179bfa 0x268401688ea851b 0xb4e1938adc805b)) (q (w 0x3b42182c42b01fd 0x4bc2cd436f8376 0x36441b3412f8b32 0x23221bbc7a906eb) (w 0x307c61243799d56 0x22cc0d9883a8753 0x3544b0443390c6 0x21fc37d446381ae)))) (q (q (q (w 0xd4408b834888d3 0xd166c7834488e3 0x1e5223dc0ed0991 0xaa439544c58bc6) (w 0x296447c44e180fe 0x35aa286c8b71126 0x11e42244517901e 0x10ac2d98b408a43)) (q (w 0x52419281428acf 0x5263528af08287 0x15a6027880f0fad 0x29ea2bec2310e5d) (w 0x28d44bb8a7d1262 0x641f18ad88b23 0x17060a481d28b5b 0x17c230dc1ef03f5))) (q (q (w 0x337447745f189be 0x235c47d88df11ea 0x13cc5db876e8cf7 0x20bc6fd469f8a02) (w 0x5442c583c309ee 0x162e07889710f6e 0x173a083c37f020d 0x2b8a354c43103c6)) (q (w 0xbd455d46b3800a 0x1c2235bc3b5076e 0xd4c1ac8cd31c2a 0x8bc040874e8d73) (w 0x1b2607c88a88d7f 0x127624e84a10c25 0x81610682050b95 0x37f44db81491845))))))))) (q (q (q (q (q (q (q (q (w 0x16ee2dd8d888c27 0x15be285856f0aa9 0x1b62379c5a51c31 0x6c4431471d9d02) (w 0xfa2393c8511166 0x2f3c10b8dfd09a2 0x22942d988a289a3 0x1e5668588928f0f)) (q (w 0x1a3c295858f0b51 0x8c449c47998dda 0x18443e387708f3f 0x28f4263874f1046) (w 0x143c5dc46118856 0x184e10b86128f43 0xbbc026842f0f01 0x1274227850709fa))) (q (q (w 0x2bf42d98d6b098e 0x1f743cd84790a42 0x10be4b887b70a8a 0x7943c8853f0671) (w 0x24a42e585b90f82 0x7966f987630a8a 0x113e0d68b0f0865 0x1cba1e5c3cb19c1)) (q (w 0x358a24ecdfb1c0a 0x13f61e581d3031e 0x13c468984ab0b29 0xe82278c7d30a1e) (w 0x21cc58745078e32 0x64459453f82be 0x172e0d68ba48b2b 0x3ba23c0c52d1759)))) (q (q (q (w 0x151c33447918226 0x1e9e0b787908a8f 0x127c12d87930901 0x87c17683988903) (w 0xac1a7834d0066 0x3b845b140338032 0x1eae557834c8f27 0x21e43c98b150e7d)) (q (w 0x135c01387aa8f5f 0xc3c06180008f57 0x2a642e58d648003 0x165400c804f0bae) (w 0x1f5e4c683510972 0x1eaa012c0251bdd 0xef43768da309ea 0x1e440ae81ad0e7e))) (q (q (w 0x9434d809b174a 0x165443c87d711a2 0x19646f78a350cf6 0x195400c804f0bae) (w 0x23a425c82610f4e 0x2d9227ac4b904c2 0x19443eb84f505ae 0x21fc6b244f58c96)) (q (w 0x23ac48988e68f23 0xa1614288508f57 0x364447388e311d6 0x21441b587aa8faf) (w 0x36442e5859511d6 0x292c325887911c6 0x44c01947ab89ea 0x23c3d581f70882))))) (q (q (q (q (w 0x2d72019c65909ea 0x135c3d784971506 0x1abc33d85cb126a 0x37bc69f8a3507ae) (w 0x12e42eb86510c96 0xc2ca8019009e 0x1e9c34a84f5011e 0x7ec6c9801b1b1e)) (q (w 0xcc4708b3f05ae 0x24f4328867a8037 0x28d46f9877d05ae 0x13c25c85d71bde) (w 0x192c43c82f90032 0xd442e587a70b2a 0xef4131408f8036 0xdcc0e9808f1bea))) (q (q (w 0x64027801b06a2 0x12e42eb88e10b2a 0x196432a80330b96 0x229c1b784e88037) (w 0x1e446fa8d65054e 0xce43c8019009e 0x34fa047c01b1141 0x26c08984bf1b76)) (q (w 0xef41e188631c4a 0x165404788e70e7e 0x23e00d865910f2 0x165404783510065) (w 0x6c25c85d70cb2 0x23e3d483668067 0x3242131c0051b49 0x2afc24184a9169e)))) (q (q (q (w 0x12a625c82608883 0x4a41a48b5107bd 0x4a632586550006 0x1b4419e865102ad) (w 0x195404d81291536 0x46455b843f0952 0x33e2094c5df0ae2 0x2adc00289350882)) (q (w 0x306c2b881191a96 0x4a464841578bbe 0x46455b85df000a 0x24c42f2412982ae) (w 0x135c2d984691206 0x4a4287848311d2 0x64027865111ca 0x10fc32a88e30c96))) (q (q (w 0x175c32c85df1836 0x46455b84f70972 0x192c019809b02ae 0xce2e585950caa) (w 0x1bc2094c3711cbd 0x55e1f3819704e2 0x9c63768a8507d1 0x354406b80d31425)) (q (w 0x155a1b8c2f915f2 0x12c433b43df9d9e 0xa6c3cf43e98956 0x32243728692887f) (w 0x56c04381a28883 0x13d608289808953 0x222e5c5751775 0x6ec25445df939a)))))) (q (q (q (q (q (w 0x1a4e0de88168cf7 0x1a561a781f31395 0x2dfa22dc79708b5 0x4540d481ab037a) (w 0x1e9e0de8ac08f2f 0x6aa017c02f00f9 0x2484475407d81da 0x230a3d5c88f10a2)) (q (w 0x27ca28bc8e50a2e 0x64a3d7c36b0aca 0xef45c94193864a 0x381424e84c9064b) (w 0x37cc3a9827f0502 0xd4424e83388fd3 0x127620c841b077a 0x37cc3b187e90536))) (q (q (w 0x37cc3b1849c8fd3 0x9b45828676893b 0xa7c33b426d84de 0x128449b426f8c7e) (w 0x1ffe5ea86ee853f 0x232a178c56505e1 0x140c51b8dd303d2 0xa62407ccef0766)) (q (w 0x1cc0d34819844e 0x20be54c894c80e7 0x1e0c16f84ff0d0d 0x1a843f187e50e06) (w 0x96410586610c66 0x1394228804b0022 0x37cc3a98dab0506 0x37bc51a85451252)))) (q (q (q (w 0xb7e2d987db093e 0x2a9227fc019051d 0x10f43bd4633947a 0x10f67798009013e) (w 0x223c1c62b14fd 0x34443f1cba11582 0x212630088e88fcb 0x1112430c19b16d9)) (q (w 0x2e0c0158645083e 0xebc6c48a0d0012 0x2d2222c1ab07a2 0x23ac47388e313e6) (w 0x3b44f4888f10a2 0xa641208d91088a 0x1a94109821f10c2 0x258c67781d30d36))) (q (q (w 0x106420a835111a2 0x193432c83d10ca6 0x6432b8ad517da 0x37f454e8b4c888b) (w 0x2a743458aa08c8b 0x2b943228a5c90c3 0x6456a84450472 0x11161e88419082a)) (q (w 0x74c1e586ad1a61 0x111415f82b90566 0x194c67743cb87a2 0x140a222c2bf07a2) (w 0xae40e984450512 0x90c3268ac8888b 0x111420a884b1656 0x90e1e583d10032))))) (q (q (q (q (w 0xf2c12182390f75 0x280c34142438032 0x223c19b875b146a 0x19544478a9f0032) (w 0x23a400c84b90bae 0xb5c00283cd19fa 0x8f446889bd1446 0x7444a5838b0d36)) (q (w 0xf4412f841506a2 0x1eec11f895b04ca 0xaea11ec2430032 0x67215dc14b198e) (w 0x239c4618901094a 0x21e40c388e51076 0x5bc15d86f7033b 0x89c7478243079a))) (q (q (w 0x2e0c11e859d047e 0xaee00c87bb04ca 0x280c07b8501143d 0x223c42888d90e5a) (w 0x21e40b786550032 0x8f415d84b90bae 0x8fc12188d111d2 0xe2c4ad86d10d9e)) (q (w 0x10540e882651296 0xf4400c87bb04be 0x97c3528dac847b 0xaee1e8801912b6) (w 0x105c20c882115b1 0xf2e0e883d10032 0x1aac2bd8b3512a1 0x5bc1d986eb04a6)))) (q (q (q (w 0x2aec1c5826b1402 0x105c20c8d030d6e 0xf440e083cf12f6 0x2142222c23d03a2) (w 0x23ac44785038996 0x9ac68489e9198e 0x644688d571d46 0xaec1d982d70486)) (q (w 0x9ae1e8823d088a 0x242ec85db0085 0x5ac0cd819904a6 0x33b40e683cd18aa) (w 0x3b0c2de8ae50312 0xe546fe86a5169a 0x2b941d9886104d6 0x8f422282bb0796))) (q (q (w 0xf4400c81d1039a 0x180431084fc8087 0x1a946848cef1c16 0x19402183d10032) (w 0x14e406680e4847b 0x9ae1c1832c81cb 0x86410e85310dbd 0x9ac0e98a491ac6)) (q (w 0xf3c1da8b0301ca 0x335c59d40e587a2 0x86410e86230dbe 0x74c618881d1ac6) (w 0x33bc0ff83cf0032 0x3b32135c06507a2 0xc6c6ab84170386 0x7fc072826b039e))))))) (q (q (q (q (q (q (w 0x33f2072c06507a2 0x94c724426b8916 0x14003824b04d6 0x14dc680881d075e) (w 0x194430e800884d7 0x66c0cc82530c9e 0x1be4581896502ce 0x86c0e1826b076a)) (q (w 0x358c10c821d0422 0x1ac40e98c311576 0xf4400c83cf01ca 0x39611e80430486) (w 0x90c021861f0df1 0x3946168c311706 0x8461e8823d0032 0x20ec47384e11185))) (q (q (w 0x61c43c88e3111e 0x1c30f824a8437 0x30b461882111a02 0x8f40728aa11706) (w 0x10c12183d10032 0x239c2f187aa81cb 0x27a4475872d11c6 0x6446888790423)) (q (w 0x64663824301ca 0x64663423d8486 0x234454f888e84d7 0x10ac44c432d8032) (w 0xce43b087a90302 0x238c447885106c6 0x9ac43c88eb0e5a 0x23440728d91047a)))) (q (q (q (w 0x60619682430032 0x8f60b78a29025d 0x602196c019111d 0x3dc48243cb8c92) (w 0x331c28143cd90a2 0x193c37c82d711d6 0x10c12183d111a2 0x27a419681810032)) (q (w 0x25d2072c3cb01ca 0x19bc0e986f9075e 0x6061e882c90c8e 0xf44021860701c9) (w 0x39628088d08087 0x289a121c065009d 0xf4420b84191466 0x30c21e5c04f1756))) (q (q (w 0xf44478841910ee 0x646ac83cb13d2 0x27921e5c227009e 0x62460d87990e36) (w 0x1a946848dfd0962 0x10c5ef88f11862 0x13c00c89e907a2 0x35641e582270313)) (q (w 0xb36166883a888b 0x9d422282c30301 0x13c6ac822717be 0x2a843b9845e8303) (w 0x192c43780bf1792 0x6640c08d571656 0x10c63f8bdf18aa 0x89c00c81c107a2))))) (q (q (q (q (w 0x13c6ac84450796 0x7e60fc81aa8303 0xf2e19d807500f9 0x13c22280650301) (w 0x24e44848e8a8303 0x122e7438850888b 0x1d344b98a570669 0x223c14d86f704fa)) (q (w 0x13c20b801900ca 0x13840ef8a2489c3 0x640c0888f05ae 0x3dc24544e1809e) (w 0x122e0278019111e 0xb0c0e9831b09c1 0x3b82270c04f0592 0x23c46188d01000e))) (q (q (w 0x21dc02780191972 0x13f4478830089fb 0x13c00c89e910ee 0x2f5a270c4e104ea) (w 0x140e14184fd80fe 0x77c19a875f12fe 0x192432588e31186 0x13c00c888f0dee)) (q (w 0xd4420c82d70302 0x15ee270804f082a 0x3dc4688c1b0aa9 0x18543f08763066e) (w 0x256406c8b4d0b62 0x18ac6ba81891dfe 0x1bdc6fe8d090962 0x239418d835105ae)))) (q (q (q (w 0x21441c48019111e 0x176602789e90716 0x243c4ad86d10aa9 0x2074021884303a6) (w 0xe242ec83010606 0x60400c857b13d2 0x13c20a831b0832 0x109c71544e189c2)) (q (w 0x37144ae8b4c8af7 0x16f470881d28bb3 0x3643528b4d0bb7 0xf441f08c890602) (w 0xc74027801913d2 0x77c1e585f68603 0x1da44b9864911c6 0x223c45080d50742))) (q (q (w 0x6437b83d11912 0xc0402783bd05ae 0xf2e0c084e111ca 0x25cc49c8b310321) (w 0xe843b5876912fe 0x13860ef804f05c6 0x73475181c513e9 0x716032801903a2)) (q (w 0xe82300c3270829 0x181e1718dab0e0a 0x105a30ec3d10df1 0x188e02781c11d26) (w 0x70431189f518ed 0x31e40274623809e 0x1ade74786f88c8b 0x194367c6791295)))))) (q (q (q (q (q (w 0x183236fc1cf009e 0x13c43a888d10f3a 0x322c03f85a90506 0xfa426c8d6d1076) (w 0x14dc20a82210cee 0x1b7c47486ef0dd6 0x77c16484b90dee 0x64447864911c6)) (q (w 0x1c4446c4221809e 0x14840a588d108e6 0x1e741d2860d0892 0xa0c3a5875112ee) (w 0x13646b6883b00fe 0x6444781df0dee 0x3c2c46c44f1809e 0x52c46887f30a43))) (q (q (w 0x25dc3e383a51b6a 0x64447874b0e9a 0x48c28185e1009e 0x27b427886770bfa) (w 0x16f416483cb0dee 0x223c32488e303be 0x22841f183bd0032 0x2264472822107a2)) (q (w 0x48e02780650302 0x138417184fd0bed 0x13c00c888f03be 0x13c409188e889e3) (w 0x22841de864911c6 0x2264472822107a2 0xe92091c04f0302 0x11e44bb88d9175e)))) (q (q (q (w 0xa0c4dd874b08e6 0x1b843fd883b00fe 0x60437b86910dc6 0xb2447288990796) (w 0x223c0ef81230c56 0x170c2de804f0032 0x1fc3fd883a8443 0x364418243a5809e)) (q (w 0x1a6420a84f7070e 0x1e9446c8a5311a2 0xa0c4dd874d08f2 0xf2c0c086f7074a) (w 0x18ac16488e51132 0x19444781df0246 0x170c2de804f0032 0xf4411088a089e3))) (q (q (w 0x289402784f1077a 0x18542d98a248443 0xb8c1d0876b0fba 0x223c1de83d11142) (w 0x1852278c04f0032 0x77c2d98283148a 0xe9451284fd8dee 0x18ac11088e909e2)) (q (w 0x22640c082c90246 0x13c00c888f11ca 0x8860e083948247 0x19b420c84151c42) (w 0x48c32280190ce6 0x122a164c04f00ca 0xc141688d910702 0x74c356869709ee))))) (q (q (q (q (w 0x10ac6da85e10d82 0x1f1c46c8a5311a2 0x23a43a684790f4a 0x77c27e82831376) (w 0x60437b85bd11c6 0x223c47288990796 0x19409186450032 0xb2632482c9009e)) (q (w 0x13c03f82cd0749 0x1be40f888a0859b 0x238c2d986eb0d36 0x23941e582750c92) (w 0x60414d8019111e 0xb0c0e98cb111d2 0x226416682c90c56 0xe5602781230c8a))) (q (q (w 0x3a3c375860103a5 0xe9633c804f0c8a 0x74c7518623072d 0xe541d288e91962) (w 0x191416682c90c56 0x13c03280190246 0xe244f441239132 0xb2602784150246)) (q (w 0x2b5c1d381790741 0x61c146847d015a 0x77439686551186 0x48c44788e503ae) (w 0x25dc41d804f0032 0x1d443ce87230e96 0x1bdc13a890104fe 0x143c52441798302)))) (q (q (q (w 0x234458586a512c2 0xce40c880f711d2 0x9fc3a6897302f2 0x2284431890104a2) (w 0x60413a86f703a6 0x6444781ad0796 0x23c41c587fb10a2 0xd44164812313d2)) (q (w 0x5e60278419082a 0x6f40bc812311cd 0x15520bcc04f0832 0x1bbc368888b0332) (w 0x1be4132895b0576 0x5e40218c7f137a 0x105420c89e90716 0x48c1e58275009e))) (q (q (w 0xaee5ff8c7e82f3 0x21b426a899d0339 0x3dc03e88d10ab2 0x223c4f486f701da) (w 0x28ba164c04f0032 0x2f44431814f078e 0x75c0ee83510622 0x1d344b9833b066e)) (q (w 0xe9c0278019111e 0x9fc3a589770742 0x2362166c1810dee 0x218c16481510b2e) (w 0x10440e181bd10a2 0x52c02781a51302 0x13dc06482cd01da 0x228417183a70d0a)))))))) (q (q (q (q (q (w 0x27a4447887711d2 0x48c65c869b0032 0x9fc3a58a3512ee 0xaec0c086f70536) (w 0x13c13a83cb02f2 0xb2643b88e882f3 0x13dc2d8867f1a55 0xe5609189e8859b)) (q (w 0xe5e4ee871b1b89 0x116c74d43a591d2 0x1b0c32a85f5030e 0x1e6c13f829b19d6) (w 0x1dac0ea81df12fe 0x23a417183a10bee 0x22840e98389072e 0x6437b88e5111e))) (q (q (w 0xef409183cb0302 0x5e41ee83e107a2 0x5e609189e9009e 0x74a1c4cd9b009d) (w 0x70c75783890762 0xec44d84397809e 0x66470d43c7809e 0x10c4de8b031396)) (q (w 0x27744748077114e 0x232432a85bd11de 0x1de35a884100fe 0x1114540865f0c29) (w 0x24e4474874b1406 0x19542de88e313ba 0x240441d807f1186 0x5e41e5818104ea)))) (q (q (q (w 0xe5c00c888f11ca 0x48c1ca804f088e 0x10541a880768823 0x223c47281790796) (w 0xf1c20883970032 0x48c1ca804f088e 0x17845a5876880ef 0x228417186070742)) (q (w 0x1dc1de83d1081a 0x1b1c4478181078e 0x277447485b30032 0x23bc47283cb0b7a) (w 0x210403f88c90caa 0xe540278447072e 0x1de208812302f2 0x7c445383d10575))) (q (q (w 0x109c26b8cad0d36 0x18542e784730c56 0x178454087c70c32 0x9f4222874b0e9a) (w 0x23a42d980770536 0x16f436388ef13ba 0x210403f88c90caa 0x223c22383970822)) (q (w 0x5e403a839511ca 0x9d402780190dee 0x1de09183cb0302 0x176a091c32d009d) (w 0x23a40bcc9dd0d4a 0x7c62ce85908303 0x2ab215dc5ff03a5 0x1bac376846b0c6e))))) (q (q (q (q (w 0xe0c1ee86b10dae 0x6f41294395809e 0x105437786d101be 0x7441f08ec3078e) (w 0x13c03b864f0ca2 0xf2e58b804e81bf 0x1ccc0be830b1075 0x3bc1aa811d0eda)) (q (w 0x276c52f83a301e6 0x74c0a88201072e 0xf740d682e310c6 0x106c45083bd07c6) (w 0x37c1e58d57082a 0x193c47181df11b2 0x13c00c888f00ee 0x47605f8b4e81bf))) (q (q (w 0x31bc1f082bb01b9 0x15d455384150516 0x37c428838b12be 0x1944027811d11d2) (w 0x37603b82430c9e 0x306c20a86e30db1 0x37431c86370796 0x74a06ec077009e)) (q (w 0x37e65486dd043a 0x18e431b83cb1836 0xf2c06f417d80ee 0x3bc1aa8a2e81bf) (w 0x297c114822f01e6 0x54417184e113b6 0x103c1e888631142 0x223c0ef83bd07c6)))) (w 0x79c04f0032 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,35363220289262872636243974),(9,10847144907794660253719),(12,1581239),(13,963884132261617799),(18,40213893525859268897552254628077748274),(22,614084757489996848774097911840),(23,673463562802440916150704545799),(25,136903090692231),(30,827014676889565655717609332750),(31,1121499123834839191),(32,435805674616520401644369838214),(33,14362878139),(39,1572993),(43,1751915099662180358),(50,16712081601),(55,133605428306101),(56,435806883542358030671785558151),(57,465519862336850895076083253387),(59,15704530991),(61,134154512908402),(62,10335928343),(70,788223404620783751),(71,1932092624492707862),(81,84122774159498),(82,9150422813657874776121),(83,8634058074443668545626),(90,38690090862199910749888537),(91,103366643679386),(94,1072111691360620170398830813226),(95,1094496220117393614),(101,1414190210337841178),(110,9187460451635435675695),(111,1121515066350731393),(112,11806425149670160719904),(114,117655462436947),(120,516155),(121,3833813684856173632372881416847385),(122,100616052621465),(127,1540279456911474758),(131,1121523313090437255),(133,9187559539076192723097),(142,9187573053173811306702),(144,36271648864106050285371436),(145,1056822),(146,1103514964244193426),(147,9187573047676252905653),(148,55315034689386229911437448),(150,100617193595030),(151,8929210537655118545042),(152,1558296054712647706),(155,1121529912643453096),(159,9150688575523980214422),(161,7969808679346279465096),(163,136904768684089),(164,136905506881705),(170,1824007880823758854),(171,9003001995006777204884),(176,7084337940011500634262),(177,1094478076094898315),(178,120409073991837),(184,8634062617631083839635),(188,75264598442578916725375148),(190,9187546020028422823983),(191,1558296054712647754),(192,75264266216530858271408242),(193,70730241085244223765495982),(194,106115221545133),(195,131955220938833),(196,8855491100509136494721),(197,579421832443650301207683489839),(199,9187573055373639557289),(200,11437499272096421175334),(201,56826339632434347766923404),(202,113648177709826069652488308),(206,594281949061138241086078566442),(207,79172421165135),(218,83572547919905),(226,132504104575133),(227,9150449853955188408377),(229,222104838832168),(237,1035947225669755014),(242,1427412408315198748150301729971113497651937318),(243,50180425800181033961131493015947657256),(248,1032476752812825342963425402906),(252,8486470663288825004182),(253,1121499123901980838),(254,12885418031),(255,134156257861819),(258,1612345298024603689),(263,68312389450507019835555954),(264,614090803521047506707745849391),(266,9150666030035837517881),(267,136905506914477),(269,72544035606993247350685783),(272,74960522092585459421348001),(286,8929210537655118823611),(289,16712081537),(291,8670987648569556959387),(292,73148646149317538956542123),(294,70729023469513376347193486),(297,121510666248348),(299,13429720619805338624043),(302,6125881982250684735367682497757198),(304,133603213631566),(305,8929061901823173116039),(308,58337496888945382551404692),(309,12953436223),(310,596749970051835241733584781457),(311,75264524538506283131994285),(312,9003002005453882687644),(322,376370346118227025904720535584),(323,102816552321087),(325,8597218685024632193230),(326,100952906644960378473758734),(327,614092012816036212538435092632),(331,828762948495392911),(335,4021867634162894471208),(342,96718788228417418722279441),(352,747768377314694165829284913190),(356,9187559541273403990130),(358,97863179329587),(359,9150666052579047956630),(360,1540278906820018198),(361,14765465781),(362,75264598406562216347639958),(367,21269980679566345038796327002541735974),(372,131953073455153),(373,6368958884011645846577117779017768),(375,13355924648408021327914),(376,12618117929805699014681),(383,8486322008206566809616),(384,1080992566114410625),(386,12618036865563303231567),(387,8929066404873044705419),(389,15717511525130361974661126),(393,616568194867789459060589969608),(399,8965964399369407094918),(401,136904768463029),(402,106113609998393),(405,75264192533143952200892568),(406,1581110),(417,1094475326912929942),(418,73450729886136926427529366),(421,824256598410469415),(427,87971467567251),(432,96218006110353),(435,1540279456911474710),(438,7505090787060779112545626662371378),(439,100615851221127),(440,8966135553199758074039),(442,103372308125965243355119638),(443,129666444702583427904978966),(444,8855473096552094556231),(450,1558295504352788506),(452,98967925956737),(457,1116998273120780440),(458,1121525514395623553),(459,136901278441601),(464,1414163272303001642),(465,1414163272303001626),(466,1121524962425192562),(467,1414162721943142426),(468,1121523864255864985),(472,1121502421899878560),(482,73450877460084016599351430),(483,1121495275074224257),(484,2250764014361208225820),(485,136901614207105),(486,846824134927031063122482487351),(487,12953542813),(490,950362337122140307),(493,136902151151773),(495,69521204589650608743833750),(500,1085495068377850032),(501,842273747645841542),(502,8782600290678451883182326737420302),(503,8782736489774992637541603795533838),(504,968376736503939206),(505,1116998272919207993),(514,6490985146439458115534816635379744),(517,12416393279),(521,869298093987987513),(526,8486430116046624153744),(534,225331384385924658206475870226),(535,2596433187819015570080188353462286),(537,105563586428961),(538,98531328466168114862940166),(539,986402131471908998),(540,14698496157),(542,534855083633995103040919691402),(543,91280430010248384808935471),(544,73450397948329140065583250),(547,1121528264315642037),(548,1504246261309063182),(550,102816619495563),(551,986393881175244833),(554,9187573055923462529205),(555,6125867125761287662362824324538382),(556,1040432681274572938),(558,103367400792108542871592982),(559,9150553451042148909206),(561,136905506381971),(562,96721149956649935203401760),(564,594263812443374558039622778912),(568,118209782366265),(570,27506161805062804009533446),(573,5571493205101207019570),(576,269898132273184108093777444874),(579,1035928531287408787),(585,995415378242396298),(588,14429921343),(590,32071195498580838613010323904523354134),(593,86321461862534),(594,119860592730187),(596,720662262109577355),(599,8633913996085943459883),(603,1433702),(605,792320314938127972792055300143),(606,916146356987535491015058538524),(607,1089973376687325319),(608,79169199677487),(609,599232499111764944048062873743),(610,2596448044912875701541385454092302),(611,1504245711217672206),(612,4722645736836559159318),(613,38690090731581227435180057),(616,75264598406564963918733468),(621,8965946382770330902666),(622,118210050629785),(625,1523775),(626,4722645732437975711782),(627,118210050654355),(628,8855301932278463569979),(633,38689869393186286123597850),(634,118210453258393),(636,6936809416135599331503817682403334),(639,74962403908207545475883160),(643,1950091627960090666),(646,53174150448392314070508254043566374944),(651,70729761082525511001292826),(656,119857236893723),(658,931043344366741608341088698420),(671,120407261945991),(673,4722911482202137542712),(674,28455206974),(675,4722875446807511941168),(676,4722884429266077171738),(679,73148055830941897341779990),(686,1824024375511933004),(688,100949254004974105169363023),(691,886401642377635721902182555727),(692,4908922545916147892858507464523802),(695,1094492921246458006),(701,936862531476611143),(702,4722848401019082498074),(704,9150512907648506642489),(706,12322888955985366491143),(707,100953275899619970961244239),(708,856689267197407851383156326406),(709,601707168124283904216850194461),(714,1499200),(725,544971292731113504),(726,9150454354254805311640),(727,316947410622438421332469669935),(733,1094503917570711699),(736,1121529912375017644),(738,74960522101592658541912216),(741,136903627784345),(745,6490985146439753263439996122431520),(746,38689869460746876463071270),(747,639039),(748,9187573052073762554025),(750,1040449725516800150),(751,788214607252701318),(754,4722888963654916128830),(757,869290946692645017),(758,828762948495360138),(760,111225898279994890541080593),(773,128103306305670),(776,2596413379568870830008062401961998),(777,136905506914520),(781,9187518983037966016681),(782,8633945524040436662444),(792,584378429263391017159820189743),(793,38689574240771459292643390),(797,118207567044679),(800,1932092074401251350),(817,101167351988371),(826,100067236380735),(829,86321730297995),(836,4722659249284238802973),(841,106113409335435),(842,6899906540167461298326),(846,4169256928722756689952),(847,3813556033751113162182670510907454),(848,4132561606655254822952),(851,9187559541273739493544),(852,13208332681419566800903),(857,8966153565948462940307),(859,599235825428701359049748660398),(860,7870322661647908724924154431004710),(863,38689426612764127604891659),(865,8855473062466562695215),(866,100615851237521),(867,8855473083357954695207),(868,93694961032858202682998803),(871,1117022462577901683),(873,131957033476281),(877,1094495120403939478),(889,133604958503069),(890,4722848401019082522671),(892,8633923006042299809964),(893,4722659250934311682080),(894,4464621029226359275576),(895,132503433339027),(896,10537345171),(897,213856219643910),(899,216055242899462),(900,213308745809960),(901,222652312666118),(902,224851335921670),(903,224853617901608),(905,38689869460746876731506730),(906,9187577558973267247304),(907,284752808613717738307371589654),(908,3547451),(910,75264635376617605148655798),(912,968376735967191175),(913,3514641),(914,4722830383871055749134),(915,105563586494497),(916,3514649),(917,255041945181199821217651351566),(918,126456051392551),(919,576493741612023834),(920,4464621008333423632416),(924,218256548134952),(925,220455571390504),(926,134702188298408),(927,508942496047685664),(928,96218006110347),(929,162181455118376),(930,32038674276311596202786826),(931,164378196393990),(932,12282159190),(935,4722830383870988599310),(937,3547439),(938,118209782169742),(939,1042418959786412277015595376678),(940,1058466323049431179),(942,7932942225992777425031),(945,3547447),(946,4722884429816101527578),(947,869295894830129201),(951,4722888963653842223154),(952,108202661326189092844003375),(955,963870386017198219),(956,9187559539074045223080),(957,8486470650642897944723),(958,3547457),(959,3187043),(960,8855491118653964443852),(961,109416530913750071848165423),(962,222656742391880),(963,8634112156672665083962),(964,846820508149126327687409426454),(965,1094502817254269129),(967,129205234262155),(968,594263812443374558039622746144),(969,579418808948415062281202778248),(970,8634112154473641828406),(971,8043748796172604653703),(973,3481935),(974,3514703),(975,91277847448039477437923375),(976,1094495120403849351),(978,3449175),(979,118210453282963),(980,3514711),(983,299615645461887267889878343702),(984,3416411),(987,3514715),(988,4722659247634904252433),(989,1089973926376087722),(990,96718788228419618752167965),(991,7896026202252887867535),(993,3023207),(994,14765433011),(995,3449191),(996,102814606057617),(997,1094484123408851079),(999,1117025764669874381),(1000,9039881982802352586920),(1001,1094495120404390089),(1003,614090803521191621894345187360),(1004,94018982756491),(1005,4722848421910810181674),(1006,3481963),(1007,9187573044927205572792),(1009,968361891352158346),(1010,118208238690449),(1012,32070870900779070285297078533353553934),(1014,120407261823115),(1015,96217536315537),(1016,4464621029225822404656),(1019,12618554848791562485782),(1020,50179614501320403205255507223513284614),(1021,106115489988753),(1023,990905181343809707),(1029,136904365719666),(1031,4908937406031658490628455280246954),(1032,8633918497494601515146),(1033,38689426653311919024750614),(1034,968358591810584710),(1035,87971467477131),(1036,792729752825872427),(1037,2596428236360241211622221278478368),(1038,1089987120515678387),(1039,120407060586646),(1041,28186771518),(1042,101167351947411),(1043,316947410474810426097557692478),(1044,133605831188693),(1046,864786795631353905),(1047,747788326361744865268194467854),(1049,7600923328665922953231),(1057,75264561364439886183399594),(1060,1121525514999611506),(1062,1089990971020664967),(1068,599235521684590922799842189483),(1078,1121514518809747640),(1079,1974499),(1080,96218006077575),(1085,28724166703),(1086,136903896244412),(1088,113812406714513),(1089,9150639005139001606187),(1093,133055739748507),(1099,8854982126673315880992),(1100,1974350),(1117,8929210537654111821963),(1119,1094477526070321287),(1122,100617059254407),(1123,986391135013691527),(1136,1121499123834757255),(1144,1121528264315601077),(1147,16443154546),(1151,74962366974176557190545558),(1153,14832836817),(1155,96218006102151),(1157,136354877808745),(1158,8486340029205837258813),(1159,103366643605651),(1160,3449209),(1162,8929174493463661822102),(1163,119311441690777),(1164,3383599),(1165,120407261913235),(1166,85221950218374),(1167,846779544618819726),(1169,8080583736973434486928),(1170,132505916514461),(1172,3481959),(1173,8855486620552029077654),(1174,50180425800181940729301195231133532202),(1175,1892398),(1177,1103502318786551962),(1178,116562259992721),(1180,11142297321521979711530),(1182,11806425149669892284448),(1183,1094506666551419061),(1184,8486470661088258408595),(1185,8855477553419323367456),(1186,133603280773267),(1187,6899884020519520125071),(1188,118210990121095),(1190,11142315338119512449038),(1191,96217603448967),(1192,1094477525801844870),(1193,11437526296992653131814),(1194,118211527385238),(1196,837771247731761298),(1197,16375980203),(1198,1121524965713928361),(1201,106115288629401),(1202,129205167079563),(1203,118208238657678),(1204,113811198836890),(1205,72544183090809514660061227),(1206,96718788228420168709439520),(1207,842273746907775115),(1208,28723642430),(1209,3449143),(1212,10537361542),(1213,120959232483488),(1214,4722848400468722704410),(1215,3481903),(1216,106113208098966),(1217,8486488680436113793171),(1218,12886327359),(1219,102814606057614),(1220,9597206574),(1221,11745247375),(1222,1695790),(1223,14698111110),(1224,126447528566823),(1225,846816881224440323224990384150),(1227,6899911046515867697290),(1228,75264635318065312367788238),(1229,106114617548960),(1230,14832853192),(1231,136352327213111),(1232,136352328237113),(1233,7933045809333962743950),(1234,869293696008708268),(1235,113810192179339),(1236,113812004143243),(1237,869293696008708264),(1239,869293695404605486),(1241,1914089222441812010),(1242,102815075868819),(1243,136905506881720),(1244,106114953126063),(1246,106115422896282),(1247,1094492919501873291),(1248,120409073827982),(1249,842269349062525062),(1250,842267148361449518),(1251,864771402401169472),(1252,8633918500243380584595),(1253,12550627462),(1254,96217603424395),(1255,102816082477195),(1256,12214345791),(1257,12886392895),(1258,113811198787734),(1260,599232499111764944048062873734),(1263,120410952958099),(1265,1896072624640409638),(1266,136905507012824),(1267,1121496924475957398),(1268,16644964481),(1269,59822521210098784730594229708680224808),(1271,11142342363015744405542),(1272,465521978879489530049099808910),(1274,132504104575136),(1275,73148092607368896418242694),(1276,8486484121853924925523),(1278,7018293144695921571928420030791706),(1279,13208413754460270542886),(1280,121508115734677),(1281,128658296430691),(1282,12550668445),(1283,102816686727315),(1284,3481969),(1285,96718788228417968880746513),(1287,3449203),(1289,1094477526070411414),(1290,8634062630277010899082),(1291,1433678),(1292,102816283992218),(1293,8486484158686758821927),(1294,8929282580404407320715),(1296,11806848514423748231200),(1297,73146948904731627220058258),(1299,101716906614956),(1301,8486466157489234174016),(1302,7121280982050149761170),(1303,1918659564040838266886),(1304,32340684347767820887670790),(1306,3416435),(1307,842273747646120104),(1308,91277847263391892178780174),(1309,6936818045460759527558),(1311,6789163015433541066887),(1312,31131758528153741401669642),(1313,284744949599716521441556217878),(1315,8080394566547161661579),(1316,1098998170074448028),(1317,10268844167),(1318,13208332681418425950255),(1319,113810192121991),(1322,96718234826095207838384153),(1323,136350246838327),(1325,995415378779332754),(1328,75264635367604908268863694),(1329,1117025764267008173),(1330,1053962723153674387),(1331,1117027414004408500),(1332,1099006964556718218),(1334,916185044975410292786373419106),(1335,1053959423410921610),(1337,604188189753717385469403299995),(1339,1974378),(1340,1117025764334338260),(1342,11585073225236054728730),(1344,3416427),(1345,8154397743114857177230),(1346,16376365229),(1348,9187573047676051587223),(1349,100616455323795),(1351,833262149740863630),(1352,120409074057386),(1353,13892731023),(1354,1089998668676251814),(1355,968389380350853254),(1356,1080969473349263407),(1358,121510397894811),(1359,83568722632727),(1360,134155184119995),(1364,10402971706),(1365,118211594215559),(1368,15975362285431414972430),(1369,120410952851598),(1372,1072111388281020389706378379311),(1373,869298094256513184),(1374,7084387452663326171179),(1376,118208238690451),(1377,8634112159971199967296),(1379,1017933926738837618),(1381,8486326530506415587462),(1383,106115020226720),(1384,12765664862997775466522),(1385,15436898479),(1386,1859759),(1387,17833685210871661313736710),(1388,74960522106096258303393944),(1389,87971266175115),(1391,1094477526070509718),(1392,7674696810111240904840),(1396,15839469781),(1397,129207314784410),(1401,118211594494102),(1402,4722645736286467702806),(1403,120410617782426),(1406,38689574245281106435366974),(1408,12550815901),(1409,120409141239986),(1412,1117025211356913779),(1413,133605092925618),(1414,1099011914909311159),(1415,120407261945998),(1417,693638465322098827),(1420,8966176068551893532811),(1421,869295894494970001),(1423,100616656593031),(1424,1121502422705234089),(1425,10335993889),(1426,134156727500975),(1427,102816619479187),(1430,8634062628076712738963),(1431,118761685926023),(1433,8855274888140710928435),(1435,842274297670393994),(1436,12550750365),(1438,66800678634040638034854036),(1439,8486331036855090659496),(1440,13208413754460270772294),(1442,968376736504135827),(1443,116010826260627),(1444,1121529913046130869),(1446,136905506963666),(1447,136905507045596),(1448,1080992019110232231),(1449,7505090787060779112545627602010162),(1450,851242456342454304),(1451,1058466323049701515),(1453,55919534564749182701256838),(1455,10738647179),(1456,52176945458194211648724393209652174875),(1461,12282159242),(1463,105563317993505),(1464,8080520683831147503784),(1466,120410617389210),(1471,981886983818403975),(1472,6899906528621179781254),(1473,129757137608891),(1474,968374536943911051),(1476,1040449725516931207),(1477,9799082127),(1480,34759974995184208725999622),(1484,869298093719552153),(1488,118208238592135),(1489,120960977551547),(1490,113811735707783),(1494,1099010266179010764),(1496,1121526064285843656),(1497,868454),(1498,1035943925054292115),(1500,118211594018951),(1501,118761685926041),(1502,14832697501),(1503,1639371844329496620),(1504,8929206035155875692742),(1505,1085473625686147217),(1507,106114684625049),(1508,133605831139541),(1509,972895730301067417),(1510,133605830860978),(1511,133605830877365),(1512,12953518237),(1513,13872496542763753201720),(1516,198465338834984),(1517,100615851294873),(1518,129207382007947),(1519,106115422830746),(1522,1089975025887764626),(1524,8929066404872709161106),(1526,133605830910133),(1530,1099011914909573335),(1532,1053958323832209555),(1534,27717009470),(1536,1089990971021205705),(1537,8929264583050610270409),(1538,1666466566462398514),(1539,599233709255209296722970951818),(1541,1094477526137757862),(1546,134156593627341),(1547,8929061901822569136274),(1549,136903762043084),(1550,1040450275608289415),(1551,136903761952921),(1552,118209849516192),(1555,118209245298823),(1556,136904768413877),(1557,129207381745837),(1559,103366643679389),(1560,8929070911221921120426),(1561,1090000867967975594),(1565,1121523865061089449),(1570,1121529913717514440),(1571,8892393620597372199057),(1572,1121530463204679852),(1573,130306826453197),(1574,1121529912576647383),(1575,129756399468732),(1577,1121529911972421813),(1578,120409141239978),(1582,9187573055922657452232),(1583,599232500292500697545736077446),(1586,195166803951656),(1587,113809990828177),(1590,113810192154769),(1591,1121528264047395029),(1592,134156190711981),(1594,9187568539678377894089),(1596,12953559208),(1598,1842034374364004401),(1599,106115422896298),(1601,121510599155912),(1603,1121529913046393045),(1605,106115489988765),(1606,101167351930931),(1607,13355924648406880313355),(1608,1089990971155439762),(1609,102814404690054),(1611,1121523315305160857),(1613,1695856),(1615,12618090910408166268950),(1617,100616052621459),(1618,98967926202513),(1619,968374537145409671),(1620,136903694680245),(1621,6863017558368784269427),(1622,1121530463473434833),(1630,100616052613262),(1631,113810192122001),(1634,116008611299462),(1641,1747432393037717551),(1642,1819489987075645487),(1644,102816485294234),(1645,133605831155925),(1646,111829881547431942942285874),(1647,981904030141407378),(1649,106114214731921),(1650,106115020095641),(1651,1094478076094660755),(1652,1121529913046163637),(1653,106115221553297),(1655,1099010266178748588),(1656,977399328853729337),(1657,98967926169768),(1658,128107534688406),(1659,62266099870727869073277062),(1661,120410617741466),(1663,1121523865061097589),(1664,1103514961828012178),(1665,103366643679371),(1667,972895730300936330),(1668,136905507045564),(1671,15975159617400802197518),(1672,10537279627),(1676,6899906535768877908119),(1677,842274847292006575),(1678,8966153571994233585811),(1679,118207634620554),(1681,98416425255046),(1682,986403230916870298),(1683,8966135548799832473746),(1684,75262458390573988053221520),(1686,1925222),(1687,986406526632673414),(1689,102816485359786),(1690,8486470663288824971398),(1692,55617118610871343442477204),(1693,102816283992234),(1694,12885418039),(1695,9187577558973266985127),(1696,13577312602188029632529),(1697,9187582050477058711698),(1699,13577348635934797389872),(1700,14429642890),(1701,968391031765778567),(1702,968389382498336911),(1707,106115422945456),(1709,14832853020),(1711,74962293209714411527602344),(1712,136905036882101),(1714,4722659250934043246624),(1718,132505379938449),(1720,9187460452737296728210),(1721,13355929156955920621615),(1722,130304208887976),(1723,1099008064873668765),(1726,6936818041062713122950),(1730,8486484144393913065499),(1731,136349643120727),(1732,133605830647955),(1735,1094477526137757831),(1736,136353804386393),(1737,6899911046515666509959),(1742,119311374590104),(1748,869298643811033260),(1749,13208386729564038815782),(1751,1974318),(1754,108202698242195238399959087),(1755,9150675047680855924891),(1756,995413729243398294),(1757,74055635513298410416554126),(1758,599232499111769452597506064552),(1760,109412029908202684592807978),(1761,101167351849095),(1762,136905507012792),(1765,136901614297260),(1766,100616052646035),(1770,75264635363083714307678358),(1773,120410617364555),(1774,11437499272096421175318),(1775,1094495120404078731),(1777,9003105611335123452051),(1778,846779546028318867),(1780,8486430115490425069607),(1782,112443752355270242096021554),(1783,27918336062),(1784,27717009467),(1785,28992077886),(1786,4722659250934311747616),(1787,6530723898583773806624),(1789,576493741612089370),(1790,136905506914492),(1792,9187577545777181294761),(1796,7504788693721075031186426613301288),(1797,1121529913650503862),(1798,109411956121223638827786285),(1799,12953296953),(1801,134155117068476),(1803,950361788171845811),(1805,8929206034605582499975),(1806,11585037196439035723823),(1809,120410416005259),(1810,1121529910496002205),(1812,1121528264315543731),(1814,123324084731801904668377138),(1818,7261399777570449922909246547361830),(1819,8929075414271926919334),(1822,106115557105809),(1823,9150404801458388541468),(1824,9187573052623585460403),(1825,75264487744112721952964777),(1827,9187577548526832779416),(1829,9187573047676253159636),(1830,1085484071852146845),(1831,103916399591592),(1832,12685107368),(1833,118210453250190),(1834,132505916629165),(1835,108207236141237370949656623),(1836,614076294750996169974489481358),(1840,9187564034427402395801),(1843,1094503914618151085),(1844,1121529913650028701),(1848,8634098644228005576842),(1849,1121529912375025817),(1850,13208332681419566997542),(1852,1121530463137374361),(1853,129757070459037),(1854,109411734719758510718410799),(1855,195610243976937196917075599370),(1857,136903291977842),(1858,66499000721098818089771142),(1861,108203104088588605979025455),(1862,69521352181640139468365958),(1863,133057081778349),(1864,9150639005135377129515),(1866,1099010266178789557),(1867,8855491099955487432747),(1868,1080963428250927248),(1871,120407261847691),(1873,132504104665261),(1874,9187577544676797251736),(1875,9187442422394056515736),(1876,1121523313292009641),(1879,12953428113),(1880,1040432681274458250),(1882,75264598406561664846864536),(1884,11437814574651831443511),(1886,69521167673662056447795350),(1887,8929210537655454359691),(1889,134156190752941),(1891,93696215596106098189680687),(1893,120409141239968),(1896,100616052547719),(1899,118209245290641),(1900,120408805474451),(1901,113809789468811),(1903,15906685155),(1905,113810192146567),(1908,113809789468807),(1910,534854175943384603354314457224),(1911,6862891440529069260833),(1913,118761685377159),(1914,10805813264),(1916,1121528812863414441),(1918,80274080784518),(1920,968374535937302673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1406382db145d 0x19c0348b910b12 0x2bc056828d0062 0x230c41d802f00fe) (w 0x28d4391879d11ce 0x9f43a587510f62 0x6b43148863044e 0x105c2ce8c830b4e)) (q (w 0x1b5c34d80f30dde 0x2144100821d030e 0x15d42b881d30712 0xf2c06f8c1b072a) (w 0x223c0ef80770dee 0xa6c02780190486 0x39c134403182fa 0x494145886d0752))) (q (q (w 0x18460d85a9084a 0x30cc24984a7000e 0x3b0c12f86ef0d5e 0x16fc01881d107c2) (w 0x3740be811d11d2 0x13c328864f11c6 0x210a018c8d900ee 0x3b0c3528019047e)) (q (w 0x6643ac800880cf 0x13dc5978555021e 0x6443ad8a350d0a 0x23a403388a105c6) (w 0x3b0c34d86a50da2 0x105420c83510796 0x1dc32788e303be 0x13c00c888f0062)))) (q (q (q (w 0x1a61238aea80cf 0x16fa057cc1b1c85 0x107c31b8069188a 0xf741e581d3015e) (w 0x193c121804f07c2 0x22034c03100ee 0x1244597809f1566 0x37c12f8c330b1a)) (q (w 0x1ac44ce83890ae2 0x5f437586ef1a12 0xc4328806900ce 0x86a018c07704ea) (w 0x234413a8651072e 0x1dc0e880310032 0x1dc3278243009e 0x1a6328821a80cf))) (q (q (w 0x105c20d83dd0712 0x64468807704ea 0x19c1e5804f0062 0x70c03440678486) (w 0x234403b827500ce 0x13c12180310032 0x1da018c0770c9e 0xc601889e90c8e)) (q (w 0xc443c864d13d1 0x1a647881d280cf 0xc443c82390311 0xf6c4d58c8a80ef) (w 0x13c01888791642 0x66c2c38988818f 0x3dc0ea88d10532 0x1e6c6ee819101da))))) (q (q (q (q (w 0x223c40087fd0ec6 0x13c0e088510032 0x12da06ec03110f2 0x1b4406e86830b66) (w 0x6141a8899b0d36 0x21e41598659030e 0x223c1718eaf0062 0x37e027801900ca)) (q (w 0x15c42b68e131491 0x1d8c6ee80f711a2 0x31c447880101ba 0x704428818506a2) (w 0x19640c380191336 0x19401888790566 0x3760278eaf00ce 0x1c5c073c42b1185))) (q (q (w 0x190c60d88d101ee 0x223c32b86eb11c6 0x6141a880670032 0x156c027803110f2) (w 0x19644cd81c110a2 0x3ce027803110f2 0x1d7c49480e70b91 0x154c46880f71bba)) (q (w 0x16cc230868709ee 0x178432b88e30c06 0x37c06e80f30daa 0x239444788e905c6) (w 0x21440c283511142 0x19432c899b0382 0x21e403380191642 0x1c7206ec04f0062)))) (q (q (q (w 0xc443c801915aa 0x256206fc6a5009e 0x2b54592868f0a2a 0x37f406f85311492) (w 0x31c00c80dd0d4a 0xc443c818500ce 0x52c03e40c7809e 0x1d8c38c8ddd074e)) (q (w 0x1a6c2d986831002 0x195c534829511c6 0x35d468488e905c6 0xd4406382270476) (w 0x21e459081d1030a 0x239400c888f0062 0x1a402780671142 0x19401888791642))) (q (q (w 0x266a034c04f00ce 0x1a422381d300ee 0x19401888791642 0x32a2034c04f00ce) (w 0x194c03440779836 0x2142034c03110f2 0x290a063c04f178e 0x194c43c40dd8dee)) (q (w 0x21e2073c03101bf 0xf741f08031134a 0x1a8a079c04f00d2 0x1e146ee880706aa) (w 0x230c2ac842901da 0x17842e48659084e 0x1ad405786d70936 0x13dc4b9876b1252)))))) (q (q (q (q (q (w 0x1a6c06386870a46 0xb8c3b48a0f0d06 0x239432b88e30b66 0xc040bc88e914fa) (w 0xc443c83bd01ce 0x19c03281d30796 0x13c03483dd07c2 0x11f4461417d81e6)) (q (w 0x1c0c11a86190cb2 0x37741aa8ded1006 0x2344354850501ee 0x283c34380c702fa) (w 0x1da449487dd12e6 0x1ad41de8a7d0ed6 0x238c2d982e301e6 0x239401888790cae))) (q (q (w 0xf840e9817911d2 0xf7403380650602 0x5f602780e700d2 0x37b411685071001) (w 0x78c38188030e12 0xb8c10086b5077a 0x21e432b88e30b66 0x5e447488e50062)) (q (w 0xf7418083e103a6 0x5f40a6814f01ce 0xf8c033806510c6 0x1c0a0c4c04f00d2) (w 0x8b43e687090d52 0x62419d80dd0ec6 0x16cc1718201077a 0xc443c865711c6)))) (q (q (q (w 0x5e447488e50dee 0x5340a780e70602 0x218c0be80c701ee 0x19c03281d307c6) (w 0x13c03483dd07c2 0x156c70040dd81e6 0x28d4536812b133a 0x1d843ad87dd0e52)) (q (w 0xc5418c8ddd0ebe 0xf1c0d683cb01ba 0x21e432b88e30b66 0x5e447488e50062) (w 0x23640a580e70602 0x5f406380f702a2 0x1940e983e310c6 0x1a41ee83e100ce))) (q (q (w 0x372095c0f3009e 0x20043b18ddd06aa 0x39c180817911d2 0x1940e980c701ee) (w 0x1a41ee83e100ce 0x4aa063c0f3009e 0xb8c06386830d36 0x21e432b88e30b66)) (q (w 0x5e447488e50062 0x19c032830107c2 0x13c073806907ba 0x14442448008818f) (w 0x309c2d08af70b32 0x236406388d1015e 0x195c0be814b02a2 0x1941e5886303a6))))) (q (q (q (q (w 0xf84018887900ce 0x13c03483dd07c6 0x1a41e888a10246 0x5b43a04031809e) (w 0x19e0188df2809f 0x23a2034c33b0ec6 0xc425d40af8d66 0x3760188546818f)) (q (w 0x2bd2073c03108f5 0xfd42a482e304f6 0x1fc6f440f38062 0x18dc03b412385fe) (w 0xe0c2238d610086 0x4ae28788e880ef 0x23a20a7c2f511d1 0x254447441798d22))) (q (q (w 0x62634688e882fb 0x1022100c031080d 0xc4200421d8062 0x8ee33c8302846b) (w 0x23a2121c6790a39 0x1aac47442478d4a 0xaee01886ca84d3 0x146a17ac50b11d1)) (q (w 0x19e428f42ff8cf2 0xc0e28a88e88603 0x23a218ac51311d1 0xc433343198d16) (w 0xe2601886648707 0x23a217cc2f911d1 0xbec47442fd85fa 0xe56018840285f7)))) (q (q (q (w 0x19a21cbc94511d1 0xc44b643a98062 0xf2e33c8a66878f 0x13221edcb1911d1) (w 0x2d3c47443f58062 0x100e56f88e88803 0x29e2203c0310995 0x19e45e044098cf2)) (q (w 0x103e5e488e8881b 0x150a208c03117f9 0xc441144298062 0x111e0188dee888b) (w 0x151222dc03112e1 0xc457e44618062 0x11ee41488e888d7 0x300a244cc8711d1))) (q (q (w 0x3134474448b8cf2 0x129e33c8c008937 0x209a25dcc5d11d1 0xc46f844c98062) (w 0x138666d88e88997 0x2762278c67918e9 0x19e460b44fd8cf2 0x141667488e88a07)) (q (w 0x23a2183c679060d 0x19e4261450794e6 0xb5616a88e88987 0x1752285c6791115) (w 0x339c474450f8062 0x145633c8a228a27 0x23a228dc0310bc9 0xc4344451d964a))))))) (q (q (q (q (q (q (w 0x148e5fa88e88a3f 0x23a22a1cd8f11d1 0x302c4744545961a 0x154e68488e88a8f) (w 0x23a22b6c6791b75 0x19e46db4571979a 0x16266e288e88b0f 0x23a22c8cc5311d1)) (q (w 0x377c47445bf9a4e 0x176e62288e88bab 0x23a22f2c0311bf5 0x1b6c47445f78fa6) (w 0x18065f688e88bfb 0x30ca303cde311d1 0x1e2c474460d8cf2 0x18a601886f48c47))) (q (q (w 0x23a2321c0310df5 0x26dc47446459bfa 0x199671288e88cbf 0x23a2333cbcf11d1) (w 0x382c47446699692 0x149601885248cdb 0x1392339c0310e25 0xc450544e58062)) (q (w 0x1a2601887248cff 0xab2345c0310e5d 0xc42d742ad8062 0x1a3633c8c308b5f) (w 0x36f2347c0310ec9 0x19e409f46918cf2 0x1a5e33c8a62827f 0x38da26dc4db11d1)))) (q (q (q (w 0x19e474746998cf2 0x1a9675a88e88d47 0x22ea354c8ff11d1 0xc43dc46ab8cf2) (w 0x1ac668e88e88d5b 0x1f3a359cb0b11d1 0x19e442646c18cf2 0x1b6e33c89148d97)) (q (w 0x317a36fc6791c35 0x19e44fb46e18cf2 0x1bd64df88e88dc7 0x23a237bc6791d7d) (w 0x2fc47446fb9b12 0x1c16018874e817f 0x23a22e9c0310ba5 0x39a4474416382c6))) (q (q (w 0x1c4e73388e88e23 0x23a238bc67917c9 0x3904474471b8eae 0xf161e288e88e4b) (w 0x12fa0c7c18f11d1 0xc427944bf8cf2 0x1ca633c8a9489e7 0x301a124c6790491)) (q (w 0xc46b2472f8cf2 0xfbe01883ee8e67 0x115a1f6c03107d9 0x392c47444578062) (w 0x1d365a688e88e97 0x23a23a7c9e511d1 0x19e468047519512 0x152601885488eaf))))) (q (q (q (q (w 0x10123acc0310f79 0xc440944058062 0x1d7e01887da8eb7 0x28723b2c67910b1) (w 0x98447447698cf2 0x115622a88e884c3 0x2d4a1b6c67906d9 0x284c474476b8cf2)) (q (w 0xc7e18f88e88edb 0x32423b9c67917d1 0xc43b747858cf2 0x1e2e45f88e88edf) (w 0x23a2092c6790249 0x1f2c4744127824e 0x1eae33c87ba8f33 0x23a2097c679025d))) (q (q (w 0x118c4744217842e 0x15a633c856888c7 0x23a22e0c5c111d1 0x4dc474406f80de) (w 0x11a60188468826f 0x13123dcc0311be9 0xc440d44c58062 0x17c601885f08f77)) (q (w 0x2d23dec03112f9 0x52447440b58062 0xd161a288e88293 0x23a234fc0310d3d) (w 0x14322c5c0310b16 0xc435f450d8062 0x1f2e0188df68d7f 0x23a2379c6f311d1)))) (q (q (q (w 0xc424e47cd8fbe 0x15f6018857c893b 0x23a22ddc5bb11d1 0xc428b44418882) (w 0x1e4601887908a2f 0x1842217c031085d 0xc401246118062 0x19e413140258cf2)) (q (w 0x184e30988e884c7 0x1fa22b7c56f11d1 0x19e440e47cf8062 0x1c7638e88e88fa7) (w 0x23a2268c4d111d1 0x19e42a7437186e2 0x1e84474454f8062 0x79601881e48f43))) (q (q (w 0xb7a3edc679101d 0xc431942df8062 0x8f633c823c8063 0x23a21e6c6790799) (w 0x19e435b45d98bb2 0x19e649f88e88c67 0x23a208ec11d11d1 0xd0c47446b79ce6)) (q (w 0x13a627488a68687 0x35023efc4cb0ee9 0x43414b47e19216 0xa5e04c80950012) (w 0x140788c931141 0x6b439947e9821a 0x64459810d0352 0x1f7c23247f38fd2)))))) (q (q (q (q (q (w 0x1b140d681671552 0x1400c81a90356 0x1fcc158883b021a 0x1f7e3f480191166) (w 0x1f7c3f4c64d11cd 0x20940d547df86a2 0x28623efc10d0fbe 0x144508aa905ee)) (q (w 0x1ccc15887e885ef 0x3c41a8883b1166 0xdcc0da81d305ee 0x24414b837f06fa) (w 0xa5e00c88b30fbe 0x111c24c8d5713a5 0x239425283850f62 0xbde0b7814b11b2))) (q (q (w 0x141c18c8d3b03a5 0xbd41498ad50c02 0x2aac3c281eb0e42 0x341c613816f000a) (w 0xa620f5c0030052 0x2c844dc81d30472 0x1c5203bc3d100ee 0x15d44a48c6f1a86)) (q (w 0x1c8400280770392 0x4540d48c2702de 0x7ac32b864d0132 0x19340f580768527) (w 0x2cbc2ba81c90132 0x4540d487210526 0x11b401540778132 0xae22f857f0a96)))) (q (q (q (w 0x640158533051d 0x23dc4dc82f68057 0x155427b828f024a 0x1400c8e530056) (w 0x5bc3298099022a 0x196432681eb184e 0x90c28e402b80ee 0x1bb45d683ab0846)) (q (w 0x652147c6530c9a 0x1414781958d36 0x195c208880d0c9a 0xb445942938b3a) (w 0x16741498b2f0ab6 0xb428b88d8805b 0x274c32c86530296 0x142c092828e805b))) (q (q (w 0xb41a684031346 0x1403b802b0392 0x4540d481ad0e42 0x7ac613816f0132) (w 0xc6c1d78e588057 0x33ba016c34d194e 0xa6404682b50e7a 0x393a03bc3ab075e)) (q (w 0xa641d9808d056a 0x117c1218600851f 0x140018a6f03a6 0xa4c01a82248527) (w 0xa3c1448239075a 0xb3c016839300ee 0x194c32b864d15aa 0x1fbc0f58c2702de))))) (q (q (q (q (w 0x4540d4802b0386 0xc4c2aa402d8132 0x1b4459740778d9a 0x202c03b8125044a) (w 0xd421d800519de 0x23c409281d30ab2 0x8e41d68cef1016 0x193456a80050512)) (q (w 0x1de32c86570ca6 0xad4495832303a5 0x1dc14c83b3011a 0x195c3268c2702de) (w 0xac016809903d6 0x346c36b4077822a 0xad4495873d03a6 0x1dc1d78299011a))) (q (q (w 0x7ac32b864d184e 0xb404c81150056 0x9043b2817c8057 0xac5ef83d1137a) (w 0x270c1db402d8c9a 0x272c01640778a26 0xac004402d8056 0x7ae0b3816b011b)) (q (w 0x2852112c35b07e9 0xca407542898256 0x36c09c8535031a 0xf5454b40db8aaa) (w 0x23408781ab052a 0x36a015c02b03d6 0x139c17e8513062a 0x1df410e408d821e)))) (q (q (q (w 0x27443dc40db8fea 0x2a3c3a883f31166 0x4140168ad503a6 0x33641838741035a) (w 0x2e144e78095077a 0xac12083b707ae 0x309c2ef402b83d6 0x11842d989b281d7)) (q (w 0x11542de81268273 0x219c2878864824f 0x229428788a2831b 0x387418b876e83d7) (w 0x876033871905ba 0x4861c181210711 0x1de2147cc7d1c59 0x3a2c4424293839e))) (q (q (w 0x221a14ac8a51146 0x20146f642cf9d16 0x22d416788b685eb 0xbde17183f4859f) (w 0x13ca18bc2e30f79 0x1e94222432382a2 0x2cf21c9cc9f0653 0x22ca1d6c4230a72)) (q (w 0x10443ba43d58e66 0x11b62d588b288ab 0x22f428f8c551155 0x99c219846d10d6) (w 0xa6c16282c319e6 0x11b62d181cd03a2 0x7444fa82211d45 0x19da110c32f039a)))))))) (q (q (q (q (q (q (q (w 0x1fc2f0883b09de 0x238c22286110e36 0x22cc47288c30e5a 0x21e4283cd3d065e) (w 0x193432488eb0442 0x234423686470c96 0x16fa110c99d0c7e 0x34433b86e516e2)) (q (w 0x188c2fb8523158e 0x21bc110812b1b72 0x7340e8832f133a 0x165a110c5a10c7e) (w 0x39fa236c5bf0df6 0x1b2435f82d90546 0x238c31482351472 0x268447288c30e5a))) (q (q (w 0xcbc46888a11166 0x19c3b187530efa 0x193443c82511a7a 0x191c437846d0256) (w 0x39541f083bd0c96 0x18fc11086ef065e 0x32b433b42218c92 0x16841338bb10bf2)) (q (w 0x88410b82470aa6 0x51c3e542218c7e 0x51e2fc863f0cee 0xadc43c807f0d11) (w 0xd4433f42b78536 0x20ec32686dd10f2 0x167c45981471ada 0x19c3be899d0bf2)))) (q (q (q (w 0x11b611086a31a7a 0x2144459835b0f95 0x11b44818c1f0cee 0x18fc4ce85f90b42) (w 0x11b611086a31a7a 0x11b2277c4ef188d 0x26742fc84ef0866 0x88435185a30c7e)) (q (w 0x52c27b8cfa88db 0xa54171868f0d0a 0x17842fc864d10f2 0x283c3e3869b065e) (w 0x191c3518d3d088a 0x1bbc1de8a850c92 0x8842368e550c7e 0xf1c31486308a27))) (q (q (w 0x190a299c2e31166 0x14cc44d8831054a 0x35b4326843310f2 0x19c3be85130cee) (w 0xef413386af0c8e 0x1bbc4928e55150a 0x1a8c69e863f08da 0x3b1c476446d8442)) (q (w 0xe843148883116e 0x1d8c38c88a105c6 0x1934323887900ce 0xf5c1de86a31a7a) (w 0x1924110846d1612 0xfd417188a08443 0x10241f3825288db 0x1026210863f1612))))) (q (q (q (q (w 0x228429e82e30edd 0x2344475842908da 0x10a60d689f51a7a 0x16746d7818b1141) (w 0x18fc6bb864b150a 0x1a6c0d689f50442 0x102611084090852 0x1b3a214c3e71611)) (q (w 0x1022236c1d107ae 0x102631f846d0c8e 0x230c41d82b711c5 0x141a289c64b0c92) (w 0x9a4212864b0c92 0x21e4323863f0dd6 0x322c32688eb0a0f 0x1bbc2d388d10a26))) (q (q (w 0x27d421984090c7e 0x30bc1274513835a 0x1b603682731a22 0x16a412984ed1abd) (w 0x18fc326806c849f 0xb1412782c50c8e 0x88437786eb04d2 0x102428981cd0c7e)) (q (w 0xec6af406d835a 0x99c0e6826d15c2 0x3441d687268077 0x1ba4295844100f6) (w 0x10cc01d8d6d04d2 0xf5c1f383e10722 0x744197840900da 0x1b60d6863f039a)))) (q (q (q (w 0x245c0a2852f1775 0x1c9c6b68105035a 0x18fc219803b09da 0xf841c883e7035a) (w 0xee19781cd03a2 0x1ee377864b017d 0x1b401d863f1612 0x56c0d2403b8442)) (q (w 0x1ac3ec827280db 0x1ae31f82c5010e 0x6b44fa89a10075 0x395c2c5403b865e) (w 0x22cc46c886311c6 0x85c08e859d11a2 0x34f446184450f8e 0x93e3148b60828b))) (q (q (w 0x514171868f0c8e 0x21e403387191142 0x88431f864b0c9a 0x19241de80651a7a) (w 0x51601d83d707ce 0x26d4133ca4b0011 0x1bbc2ce818a84db 0x1ac43c826d1142)) (q (w 0x192c39381ad0c9a 0x1940a284330c8e 0x1ae31f82210076 0x24920c5c5f909dd) (w 0x9b631f818b177a 0x19dc01284a711a1 0x17e42a986490c8e 0x122c07242738d36)))))) (q (q (q (q (q (w 0x9cc15b88e30ede 0x307c44c86eb0d36 0xb8c49285a7177a 0x22cc46c88a1036a) (w 0x1ac1368a051076 0x154c0328d3d035a 0x88401d863f028a 0x1940a388b28077)) (q (w 0x19469e803b177a 0x1034468406b924a 0x238c0188561084e 0x11843cd88d911ca) (w 0xf9c31f85530c8e 0x136432488990b4a 0x19469e822100d6 0x1e941e6406b924a))) (q (q (w 0x306c60f88d1088a 0x24942d3806b0ab6 0x18fc03285531a7a 0x10a4035c3e70442) (w 0x1ec28388d081cb 0x884459835d0f96 0x39437785a70076 0x193469e863f07ce)) (q (w 0x17846da88d080f7 0x192c27788cd017e 0xd4c3cf83c8828b 0x211433f82a5055a) (w 0x1d4c3e38145080a 0x393403384450efa 0x1ec45e88f911e6 0x944197864d10f2)))) (q (q (q (w 0x1ac0bb803b0442 0x18fc07286ef0de6 0x191c3248d3d07ce 0x313c6af406b838a) (w 0x18fc0e686ef04a6 0x8841f082c300ca 0x34f41ea406580d6 0x1f544f58dec80f7)) (q (w 0xd6439d870f100a 0x9e421740e586a6 0x193444e887905de 0xef4377859d0c96) (w 0x227c07287330f72 0x18fc128865d114a 0x111450787c70076 0x19469e84610fba))) (q (q (w 0xa8c71a41458442 0x1ccc326887903be 0x11143e382510cba 0x1a0c16d80e51a7a) (w 0x5141eb86eb0d36 0xec31f82510cba 0x34f42228a0f0f8e 0xc4c145414580ca)) (q (w 0x18c42fc81478d9a 0x1a7c11388d109ca 0x77c44c84b90f56 0x167434d86af10f2) (w 0xf5c37786eb0c9a 0x5142d9878711ba 0x19469e863f065e 0x51611086470d6a))))) (q (q (q (q (w 0x22dc17782270d19 0x22dc1eb85b31132 0x191c0a288b11136 0x11843ee81d1065e) (w 0x51611080651a7a 0x71c1de87b91135 0x5de31f8b0908da 0x1a7c33b814711a1)) (q (w 0x20f4325818b1ada 0x167446d87cb0d5a 0x1bac357869b0dde 0x23420a3c3d70c7e) (w 0x11ac27b89f90b96 0xd6c429889911b6 0x19342ce8879028e 0x23b445a83d70dde))) (q (q (w 0x5dc32381451146 0x34f401d863f065e 0x1a3a0a2c22100ca 0x361443288b50786) (w 0x191c05380e4828f 0x1d6453e835d02a2 0xec128865d0786 0x1f1c03387190efa)) (q (w 0x51c69e8445141e 0x8840358065028a 0x219a053c0651166 0x191c25e41778b66) (w 0x62e31f86eb0d36 0x191c1ae817701c9 0x217c0c583bd0f72 0x1f1c5078147014e)))) (q (q (q (w 0x19740a282e3088a 0x34f4035803b04a2 0x1192053c22100ca 0x192405341459342) (w 0x1ac1108520814f 0x23942be8878828f 0x51e0a386470c9a 0x16a41f4829b0c85)) (q (w 0x34f4129847b0c0a 0x39540e387b882ef 0x192443788b302ee 0xec11081cd065e) (w 0x29c0328d3d00d6 0xf5c4504177828e 0x18fc0a381770aa6 0x1944cf4147814e))) (q (q (w 0x18fc0a383bd0aa6 0x357c14d807b014e 0x14dc12985a90956 0xef437786eb0aa6) (w 0x1ac03280a7028e 0x73431f82210076 0xb601680428077 0x4e19b80130669)) (q (w 0x2282032c651017d 0x19c3b18e0f1bba 0x10c44780f709c6 0x1ae46888510032) (w 0x54c633842d1185 0xb44098817f0296 0x6d422d87a90f6e 0x157c46c88b30a02))))))) (q (q (q (q (q (q (w 0x234442880f10ac6 0x153c035859d0b46 0x2eca03dc5a301e2 0x32fc46184c908d6) (w 0x23644598501036a 0x3c403d80ed023e 0x234442881ad1142 0x1ee035859d0b46)) (q (w 0x19d44478a9f0449 0x22c04380911702 0x2c0416b815d035a 0x11ac47240a7836a) (w 0x270c69189850f1e 0x36443fb411f81a2 0x1d5c1948e470263 0x47c08982870a2a))) (q (q (w 0x29c0d080ed01a2 0x6b40da8c671186 0x2ce41ec815d1602 0x1ec03588d90a02) (w 0x23442ce85a310a2 0x22035c06b1166 0x2ee4004407b8f2e 0x1e9c12183cf00f6)) (q (w 0x29e03585a30b4a 0x205c028819300e5 0x1e9c5e880a702b6 0x29e1f1806b035a) (w 0xb8c3f180e70951 0x39e07881ad06b6 0x22840738f01111d 0x214445981b5140a)))) (q (q (q (w 0x1ae0d6806b014e 0xd441fa40a78e4e 0x47e1ee841701cf 0x2c6058821f19d5) (w 0x39e16380e719d5 0xb8c073811f03a5 0x10c07b88a101e2 0x6444781ad11a2)) (q (w 0x34ba073c0a71d5e 0x34d208fcba11d3e 0x3c428b81478c9e 0x6940a580d71552) (w 0x2e846a480091102 0x1f3a0a9c11f11b2 0x223c0d6887901e6 0x33aa079c0f10032))) (q (q (w 0x3b407982bd16b6 0x6a40a5805f1552 0x2e840a98087034e 0x642ce81ad01ce) (w 0x218a02fc851014e 0x29e41d8851035e 0x28a02fc06b00be 0x4bc4c081a700ba)) (q (w 0x52c290805d9236 0x2e62035c0431142 0x23942f28697077a 0x21e47768317183e) (w 0x263c48381010072 0x26742d0891b00ba 0x10c45082e30b3e 0xc8c46c403980d6))))) (q (q (q (q (w 0x10c45080f10072 0x17c2ce81ad11a2 0xe64318019111e 0x26047298bb91551) (w 0xc5c472405d820a 0xe040e989af0d2e 0x34e2035c3870716 0xf841ee81d31402)) (q (w 0x17403584170836 0x4144c0814b0a16 0x223c02f81ad0072 0x20b201cc4330032) (w 0x17f202ec27504ce 0x83c56386fb01a2 0x13ec293851a80bf 0x28e36883ca80d7))) (q (q (w 0x266c20b8da90835 0x39e0b5830681a3 0x5020a9c3c11c11 0x1ab44594037806e) (w 0x62e1b588ea82ef 0x8d20d0c35d0729 0x30820dac0670efa 0x190c06381ad06a2)) (q (w 0x98a0e2c455054e 0x46436f41c78232 0x7360698a928233 0x12e413086f70601) (w 0x22449a84d6841f 0x229c34e889a8113 0x11143d283748443 0x116a112c4b90bae)))) (q (q (q (w 0x74411d42518c82 0x94e3b988110496 0x108c131c6511759 0x3494275892284db) (w 0x1e02139c16d034e 0x9cc28c8a5b0846 0x640698651099a 0x2dac04b81170206)) (q (w 0xa1e3098d9084e7 0x1d7a156c52d0e29 0x109c2e384d708e6 0x1954471825109ca) (w 0x239445082a70462 0x25c10788b311ce 0x34c27b80ed0ca2 0x21e43a481170032))) (q (q (w 0x9cc25c85d70cb2 0x296a107c64b16d6 0x115451042738b1a 0xd6c64d84b90bae) (w 0x83c44788b310a2 0xb0e63782fe856f 0xc0621184830a31 0x195422d871506ed)) (q (w 0x1084294852d0c96 0x13dc07684b90bae 0x3b4112431391a2 0x184a112c8d109ee) (w 0x116c3d483670ab6 0x9cc18982ff044a 0x3b425c85d711a2 0x10da112c0d309ee)))))) (q (q (q (q (q (w 0xe12139c11501a6 0x236443188a102a2 0x54622d87b70776 0x54416b872d0675) (w 0x21e4447844512e6 0x195425c85d70cb2 0x18403181a7037a 0x13dc0768d49012e)) (q (w 0x8941398473041e 0x123c0044151856e 0x8960a8810101a6 0x190c0bf817b0709) (w 0x218c43d82a50f6e 0x21e445988d91076 0x11cc25c85d70cb2 0x69c0e081bf0372))) (q (q (w 0x125c030809709ee 0x34c0a881050602 0x5440808437044a 0xaa43cf415181a6) (w 0x20ec47188a111ce 0x19c3a9888f11ca 0x9c26b893502f7 0x1664295820f198a)) (q (w 0x175c43c864b0caa 0x19440a886590972 0x119c36a821082ff 0x40426b8d251206) (w 0xf1418c88d1004e 0x5fc12988110256 0x192c328859901a6 0x12e42eb865910f2)))) (q (q (q (w 0x5fe10781510caa 0x5de41d89a102ed 0x4d409983190db2 0x4bc0c181c1037e) (w 0x19440d380d30236 0x83c0a8865910f2 0x1852099c17f0006 0x238c39685cf05be)) (q (w 0x1f1c54088e51406 0x1dcc2228447044e 0x194406981330256 0x12e42eb865910f2) (w 0x5ea099c20f0caa 0x12e42eb85510112 0x4d6107852b02a2 0x6fc25c85d702f5))) (q (q (w 0xc09981350236 0x1954325887902fe 0x34c0d386510cb2 0x7340a88599041e) (w 0x46c0b68cc48237 0xd9c2ad82868267 0x12e42eb845b0f52 0x156c6c882c309ee)) (q (w 0x234422d87a906ce 0x195409981150202 0x3b425c85d70c96 0x46c2c780d309ee) (w 0x154412888d08237 0x19542254133884e 0x34c08d85190842 0x1fc209ac0270aa2))))) (q (q (q (q (w 0xe9447589a10ece 0xce419d835105ae 0x223c471872d11ce 0x175c222897310f2) (w 0x194426b84d90972 0x196432a80970c96 0x3b41078151026a 0x1464296826c826b)) (q (w 0x4540a8c64b14b6 0x46c0698135198a 0x4943258262826b 0x4d4121852b0846) (w 0x69a08dc0d30236 0x6b43f641258b26 0xc0209ac0970236 0x69c03084971a92))) (q (q (w 0x46c0d680d309a6 0x108428c40618ca2 0x34c2a880270896 0x9c0e684d6804f) (w 0x135a013c65500c2 0x12e42eb81cd0266 0x492030c4f701da 0x6b4013806109a6)) (q (w 0x4d400440278236 0xab449a406181a6 0x156c6c880a709d6 0x45427b88d106ce) (w 0x116c3d480610202 0x3b425c85d7161e 0x9c267864b0caa 0x1272030c11b035a)))) (q (q (q (w 0x23944718aa9087e 0x175c03387530296 0x45439381ad0972 0x83c44780ed020a) (w 0x196443c86510caa 0x6b401384cf034e 0x56c6a440a78236 0x69c0308151014e)) (q (w 0x46c0d68027099e 0x25c349402781a6 0x19c0918d0e80c3 0x192439640a789ca) (w 0x21e411884e501a7 0x3c4472829b057e 0x34a08dc8a10032 0x15f2069c8790032))) (q (q (w 0x2f0c0d383bd0296 0x230c03f883b0386 0x34c51c80750c96 0x19c3a9887911ca) (w 0x34e450864d01e2 0x1a6c5e9880b11d5 0x2b5416b82e30a3a 0x1292091c65711c6)) (q (w 0xa340048d350a22 0x1f44e680750132 0x66c40c83a680fb 0x3dc468807d0296) (w 0xcd41fa81d501da 0x196432b81231186 0x25cc488845b0f3a 0x223c0338719088a))))))))) (q (q (q (q (q (q (q (q (w 0x7040e1885101e2 0x34c47380191142 0x2994252407d91ca 0x264048828d0012) (w 0x116c3ce8075012a 0x230c45080f111ca 0x106c12689ae8247 0x15c2092c275159e)) (q (w 0x3b40678ddd145a 0x644478ad50352 0xacc4b981d31142 0x3c409284450572) (w 0x27409140cf9142 0xb406980cf11ce 0x34c09188e6819f 0x69c01680cf12d2))) (q (q (w 0x1e405640cf819e 0x81c0e5830b0e16 0xe0c0c880ef0c5e 0xc2433c802f1bba) (w 0x74c39189730fd6 0x116c222841101ba 0x61c14d82b90566 0x34c03e80f111ce)) (q (w 0x1964461802d1142 0x70c43188511076 0x33c0d681bd0382 0xbe00c888f11ca) (w 0xd440c282b90d4d 0xbc00c888f14ae 0x1c2a03cc02d01a6 0x195c0e588e30b0a)))) (q (q (q (w 0xe84026814d045a 0x1e420a83bd0d1e 0x214441d835f06aa 0x218c0e081c3033e) (w 0x1e74017835117a2 0x239c033871908b6 0xb8c07888e501a6 0xb44508019111e)) (q (w 0x60470b85d880f3 0x1f600c867903a6 0x295c03e8079142d 0xb40c280d301a2) (w 0xbc1a88019111e 0x1e62d087cc805f 0x7441b98d9303f5 0x12342428d7080fb))) (q (q (w 0x33e2a581da815b 0x1d12068c3bd0765 0x305460d40ef84aa 0x265a091c2470c26) (w 0x23840e94125939e 0xdbc251407d80fa 0x48e05f81228267 0x1f92099c6c50265)) (q (w 0x15a445741358376 0x54604581aa829b 0x5fe0b7817b822a 0x117a0c0c1bb1e01) (w 0x16220c1c5550a62 0x1a820c2c6a512ba 0x67e12c82a70546 0x1c00286c519ed))))) (q (q (q (q (w 0x1d620acc10d02b2 0x8543dc41b18362 0x7f4208877501c2 0x23242c0869c837b) (w 0xfdc4d0869c839b 0x20c040870283b7 0xe7406888a68107 0x334c0418283044e)) (q (w 0x16ac16b80c3061a 0x23f410a8339066a 0x7340ed88950d8e 0x11844bf844512e6) (w 0x9aa068c3f7037a 0x138a0e6c4e30056 0x24ba0e6c1cd0086 0x26120edc1cd03fa))) (q (q (w 0x81e27181cd0056 0x494107c1cd1309 0x2cdc107412589c6 0x138c226821589c6) (w 0x272a112c20f03d2 0x138c092824d8226 0x35043e1856684a7 0x178c3d7882b10aa)) (q (w 0x238c0e688b30bae 0xdac06d8d4084c7 0x234c42788370bc6 0x6b46be83bd04c6) (w 0x69c14d8ca511ce 0x194c14c864d11d6 0x94c10a8241012a 0x7ec2a3834705da)))) (q (q (q (w 0x138c45985d7044a 0x3b4107820703b6 0x73409281030226 0x36e12684e2812b) (w 0x2092c9cb09c5 0x337426386810092 0x3c423c85b305de 0x175c21581cd1a7a)) (q (w 0x1e6c3ee8a0f0a02 0x11e456887b50f66 0x2c0a588e50bae 0x2392000c653024a) (w 0x1e8c3d8838508f2 0x52c280800108ba 0x5bc46c85d70ca6 0xbe434a400189c6))) (q (q (w 0x83c27180db0002 0x425b820e8003 0xe6415a8d288003 0xeac54782990fb6) (w 0x6a434a82ed075e 0x7cc32984030c9a 0x21d40048b6b0132 0x5ac0b3815d0002)) (q (w 0x73424c84e303fa 0x2314000c0950816 0x2459384e28017 0x83c27182410016) (w 0x3c61eb83b681b7 0xeec19f89cf07d5 0x427180db012a 0x324a06dc20f0016)))))) (q (q (q (q (q (w 0xd0419e800b128e 0x4271809501b6 0x7344e94001841e 0x2ac10040018002) (w 0x11e401884c70152 0x19c3be84610f36 0x15c3d6400b8002 0x11d42b584c7070a)) (q (w 0x25635b85c080af 0x19a054c00108b5 0x420840678002 0x74c51b8d328157) (w 0x22e427487b881b7 0x9d456541258002 0xe5410482ea839b 0x43be8719078e))) (q (q (w 0x7ce1818e8283b7 0x21e20fec00107e9 0xccc168420793aa 0x23d2104c0010a1e) (w 0x4279420f8b66 0x8960d68ac0842b 0x93640585710731 0x9fa129c0010501)) (q (w 0x413e42638002 0x9b6000828284d7 0x8d2100c0010401 0x419c42358002) (w 0x9f6000833484e7 0x101a13fc0010675 0x422242818002 0xa1e00084468507)))) (q (q (q (w 0x11aa146c00108c1 0x426442998002 0xab6000850e8553 0x1fe2159c0010a35) (w 0x432142b58002 0xae60008672856f 0x1bf215fc00109c9 0x40f342c38002)) (q (w 0xbae00087f083cf 0x24b2177c0010ba5 0x439943018002 0xc2600084648607) (w 0x1d6a12ec00104b9 0x43af430b8002 0xb0600082c0861b 0x15a2189c0010edd))) (q (q (w 0x423443238002 0xcce00087b88653 0x2d219ac0010f75 0x436440b58002) (w 0xce6000850c866f 0x1a7219dc0010d71 0x43c8433d8002 0xd1e00086108683)) (q (w 0x372012c0010049 0x40f240dd8002 0x676000819c83cb 0x84216fc00105bd) (w 0x401842118002 0x31e00080c68063 0x7120c6c0010319 0x405341c58002))))) (q (q (q (q (w 0x68600081a0814f 0xbda128c00104a1 0x41c942f78002 0x4e6000813886ab) (w 0x7aa1afc0011471 0x403441eb8002 0x876000821c80d3 0x4a0dac0010369)) (q (w 0x403540138002 0x886000822080d7 0x5120a6c0010299 0x406841458002) (w 0x19c3b182728003 0x34644a88790d8e 0x28a015c02b10f1 0x6451640a3864e))) (q (q (w 0xdd600c8ad8864f 0x58a1bbc01909a1 0x642e241638dc6 0xe0e1e886328703) (w 0x1ef2039c00700e5 0x9c2cd42e785ce 0xe16246816d1c46 0x27fa1c5c12b0b2d)) (q (w 0x2e22161c2c30c76 0x98a0c4c5bd0312 0xa321c8c2a500fe 0xd221c9cdab1252) (w 0xc7e17c8543063e 0x7f4054867d011d 0x23e1b180f7016a 0xe8a05ac47d191d)))) (q (q (q (w 0x392026c3a1009a 0x16cc1e08929141e 0xadc14682830606 0x24aa1b1c8f50b56) (w 0x22da1cac74f0292 0xfec1d043a5957a 0x19c4b987191bba 0x9fa1d6c2e30506)) (q (w 0xb7c09c43af81da 0xf265998894878f 0x186a1e5c3510605 0x1a3a1e6cea906fa) (w 0xb4c2d643d5877a 0xc940fe42d397a2 0x22192c2e30d1e 0x2b040308d49149e))) (q (q (w 0x1440c9807280c3 0x2f440d281a71a92 0x2fc169405187c6 0x193c365811b0592) (w 0x106414d868911c6 0x21e403a806107c6 0x56c004807b0132 0x64447815d02be)) (q (w 0x6b402881ad1582 0x18656d800880a3 0x2e841cd84e71552 0x1acc47b8a4880e7) (w 0xc9c450852101e6 0x6b40e78041057a 0x214443181af1076 0x1fec513841680f7))))))) (q (q (q (q (q (q (w 0x47c5d0807b1d5e 0x69c029800700e6 0x6b404381a901da 0x14443181af1076) (w 0x2c4020407b90a2 0x69c029807b1c7a 0x6bc41d8ba1010e 0x6b4428805110c6)) (q (w 0x2bc23186a88083 0x51c472405381ae 0x35c43c8053062e 0x6a40d288810122) (w 0x14840208d490012 0x2e8408f80731142 0x14443181af1076 0x214400c888f035a))) (q (q (w 0x1460ef86c28083 0x8bc56b405384ba 0x1c641d1868b0452 0x1cb4034407b80ce) (w 0xb0c076827280d3 0x1cb415f40b183be 0x258c01b81d281e7 0x194c01740378212)) (q (w 0x228455880668213 0xc542ac411b91ca 0x259c77184d50012 0x1e8405f4147820a) (w 0x1640a34193813e 0x6b402084f512ce 0x5bc56a805e835f 0x640d780bf0326)))) (q (q (q (w 0x13d40d6896700b2 0x2f4407441af8082 0xde002803712c6 0x42401b8147013d) (w 0x15bc0d7897b00de 0x6b44b38059020a 0x34e201bc04109ea 0x3340e98bc7070e)) (q (w 0x1647718008819b 0x28fa074c4f512ce 0x27c4b181d317a2 0x16408280cd01d2) (w 0x3a64bd84f512ce 0x142c01c85a71b71 0x339408284f501d2 0xde01b81ad0082))) (q (q (w 0x241c01cc0cd0011 0x16408280371336 0x10467284f512ce 0x3abc01c4037835a) (w 0x41467280371742 0x13d40d6896700b2 0x1cb416040378082 0x1a24696811a8073)) (q (w 0xc640ab4041911e 0x2c7c1a7813b03a6 0x3bcc5dc8041069a 0x1d400181ad0326) (w 0x20ec15284330042 0x1b2c01b88b310f2 0xdc219881f09ba 0x45404d808b120e))))) (q (q (q (q (w 0x12d43784041835a 0x2ef40a087d1032e 0x10cc071812907ca 0x73c0a18573122e) (w 0x45401b81ad0082 0x156200bc0170116 0x6a2020c5570f0a 0x5e08a81ad002e)) (q (w 0xdc0d68ba116dd 0x277c0048017802e 0x41452340cd835a 0x3a7c5b740e3835a) (w 0xdc06680e3035a 0x41477e81a2819b 0xdc06687270866 0x263c0d689df002e))) (q (q (w 0x6b40d440cd802e 0x15f447240e3820a 0x2be0a580af0b76 0x714472864711cd) (w 0x2bc347888f0afa 0x218c1e180e30126 0x3340a581751166 0x10cc3f788791142)) (q (w 0x69401b8727020a 0xdc3938105035a 0x2bc04381a8815f 0x6b43938433020a) (w 0x2bcc21240af806e 0x2bc0d687e4819b 0x5c112800881c7 0x2dbc08281ad00da)))) (q (q (q (w 0x5e05780e3006e 0x1b634783fb05ed 0x184a057c0d70485 0x52c1ea40d78aea) (w 0x6b4039843281c7 0x2dba074c017006e 0x5c07484dd0fca 0x9ca00bc1ad006e)) (q (w 0x33c436e403786b6 0x18dc20040e986a2 0x1b7410f832a8213 0x278c14141298c16) (w 0xcc41d0413b83ca 0x20c384833b0452 0xd641a983fb07da 0x15520a0c75307fe))) (q (q (w 0xab20a1c511021e 0x21e2008c00f0022 0x5cc4b741478472 0x5d61a8833282af) (w 0x184c3a785f31339 0x65e1a883088327 0x1dc413f82d70599 0xf0418041af83be)) (q (w 0xd543c488c0838b 0xf841648418839f 0x307c31b85da83cb 0x13dc3a642258af2) (w 0x4e3a18012845f 0x1f020edc29d03b5 0x94a11cc5b90e1a 0x6c2121c26d12d6)))))) (q (q (q (q (q (w 0xabc00941b186d6 0x4e0d083c1077e 0x68646c84a515a1 0xd4416142bd91ca) (w 0x1b8436d8b4703aa 0x4a161c1c71a6a 0xb8c2d5835d0e62 0x2ac3ba88ef1122)) (q (w 0xc32009c28312e6 0x37b41ce8615177e 0xf0438787e71012 0xb261418a0f077e) (w 0x8b611682590c29 0xb2410582030725 0x80e2d983330606 0xea412cc25b053d))) (q (q (w 0xd941b483f91a8e 0x1cfc19e825b8bc6 0x1c3c4048524853f 0xb4e398888e859b) (w 0x35a100c2af0401 0xd6410040d7817e 0x42460d86128403 0x7a42a6834c85ef)) (q (w 0x184c09b874d06fa 0xc5624d81928603 0xef4486887d1c99 0xe1e569874c86ab) (w 0x4ac123849b14c1 0x91c24d89988727 0x8b4072439b8256 0x3961b185b30406)))) (q (q (q (w 0x13dc5d68c4b0dd1 0x8b634186870d36 0xc4a1b1c02f10f1 0x104c13943a38d36) (w 0xea63cf81df0536 0xb6c1e384311461 0x9fc0f585e705ca 0x221445181df052a)) (q (w 0xa0c3e38973114a 0x214383871e87ab 0xf760a58c6c810b 0x185c2db80cb18c9) (w 0x2140eb804b061a 0xa6c4a682bf001e 0xb841de87fb0752 0x8c43de857d05b2))) (q (q (w 0x220407688a1062e 0x1d8c3a984b9131a 0xa1c54080670e32 0x194447283dd0142) (w 0x69475c8416810b 0xc5c70e814b077a 0xb7c52640a185c6 0x3b419288a08197)) (q (w 0x25a404e814b0352 0x105c07181a4813b 0x64413f835101da 0x28445040e385c6) (w 0x1c6404e887911ca 0x27632880670ec6 0x6a437d80270b7d 0x14c22b42df834e))))) (q (q (q (q (w 0x21e432582df00ea 0x1d4c00c85bd0cb2 0x274328808500ce 0x1d3406c832680a7) (w 0x195402940859016 0x160c1d34053865a 0x19c38c82dd043a 0x29040aa82e6813b)) (q (w 0x18bc23f809d0396 0x2a043ca81390c32 0x22440f081d9050e 0x38c39680de83b3) (w 0x228403387630032 0x124409740e38c9e 0x35ca0f0c00702da 0x28443c40cb8196))) (q (q (w 0x1d8c38c88a1005e 0x28607188e500ce 0x194c0c382e901b9 0x22071c8e7023e) (w 0x36d406f411f9236 0x230c47180e311a2 0xb041a88b1a81c7 0x21e40e9872d0162)) (q (w 0x2fc329806f12f6 0x2c646188e30032 0x214467285eb135d 0x10ac6da82f110f2) (w 0x239c07180b111a2 0x23ac48588c311c6 0x1d4c3b187c711ce 0x2a403382830f52)))) (q (q (q (w 0xec2058c0a100a6 0x3b7c2a98c79031e 0x6bc12840e3810a 0x1afc19b823901f6) (w 0x18240ef842b0ee2 0xa0c3e380670ec6 0x28407180b0835f 0x29a058c6470c9e)) (q (w 0x794624421d8536 0x21412380e30ba2 0x20ec03f811a810b 0x1c2071c87905d2) (w 0x3a7c004853f006a 0x14842be403594ca 0xdd401a85ad077a 0x3abc0e98ce3058e))) (q (q (w 0xbc461887901c6 0x28433c80851142 0x34c058805311ca 0xd600c888f0162) (w 0xe2029c0e31185 0x19c43c88c30ea6 0x6432786530ca2 0xe601a81c311ce)) (q (w 0x1c64058e170e99 0x8c4079865500a5 0x70c17488a111ca 0xe40178879006a) (w 0x376c186402f8032 0xa0c507868709ee 0xbc32380d2806b 0xe62b2808e805f)))))))) (q (q (q (q (q (q (w 0x852029c3791499 0xb8c116408583e2 0x28603a81a6811f 0x21e2058c1e910f1) (w 0x9d404f40998132 0x34e13a824a813f 0x21e2071c24110f1 0x24443c41e583ea)) (q (w 0x7a614888788123 0x21e20f8c2750cb5 0x9d45fc41f595aa 0x8b613a8bb4842b) (w 0x21e211cc27509f9 0x9d44084241860e 0xa4613a84c28497 0x21e2163c90710f1))) (q (q (w 0x329c43c42dd8a3a 0xb862f6887885bf 0x21e2173cdd510f1 0x9d459f42e99316) (w 0xc966f28878860f 0x3a62193c2750c0d 0x9d4348437984ea 0xea64f88878874f)) (q (w 0x1dea1d8c2750d61 0x9d424343dd84ea 0xf8e4e7887887c3 0xf120b0c16110f1) (w 0xd8443c43c584ea 0x92613a824886c3 0x10721f2c2751281 0x9d44e443e784ea)))) (q (q (q (w 0xfd64b4887887d3 0x2cb21fbc2750df1 0x3b5c43c43ff84ea 0x101e4638878880b) (w 0x21e2160c2750581 0x253c43c44098fde 0x5c613a81708817 0xd12194c2750651)) (q (w 0x9d41a0434584ea 0xf7e13a83de8683 0xe0a206c2750f25 0x9d40ce438384ea) (w 0x86e13a821a833b 0x10f2208c2750c39 0x3ac43c441384ea 0x1de03b887881d7))) (q (q (w 0x21e214bc29710f1 0xb443c40e781ce 0x56613a8158805b 0x21e2068c27501a1) (w 0xc0443c427590e2 0xb0e16188788603 0x21e21c3c38710f1 0x13c43c41c7838e)) (q (w 0x106600b88d0809f 0x6b40d287bf034d 0xbc459441b802e 0xcbc00080de883b) (w 0x6b413a811e8843 0x106454f81e11322 0x7f40768421002e 0x19c3b1895306ba))))) (q (q (q (q (w 0x52c042411f85c6 0x106406f8b231436 0x3b44a9811f0842 0x19c14381fd0ec6) (w 0x10741ae88a105c6 0x191c4758651065e 0x8a4150826a810b 0x178c033813b0ea6)) (q (w 0x3b40d4411f83be 0xaac1df82cc8277 0x16ac199880d055e 0x786485835d0156) (w 0x34404981bb0275 0xbc3988341024a 0x37c20e835d065e 0x238c08f88e681a3))) (q (q (w 0x37c0688419023f 0x23ac45080850c12 0xcbc000841c81a3 0x2282068c0df01a2) (w 0x18240688419023e 0x191c47580df010a 0x3463b888c2810b 0x1c1208fc3370281)) (q (w 0x52c1cf81a300ea 0x9cc07680fb00f6 0x19c3b181df12a6 0x1ee1ae81b50546) (w 0xa2a092c3570865 0x4ee36e86d9180a 0x2fa04ac7110129 0x4220a0c2f70736)))) (q (q (q (w 0x25604a8c1f0b4e 0x9fc19b80fb0569 0x9ae1ce81b583be 0x13c460d8c6f0849) (w 0x24e402480ee8517 0x3822077c8a30d12 0x3bc17183c1036a 0x1cfc100833d0622)) (q (w 0x1d4c0558775054e 0xa0c50780670ec6 0xd443328a4881df 0x91c39f833d077a) (w 0xd443e68644836b 0xa8639f833d077a 0x178406e82590711 0x2ac3f5832f01d2))) (q (q (w 0x2342074c311054e 0x80419e80e901de 0x2ac3ba86b50e7e 0x15d409d40e9883a) (w 0x96607d87028277 0x215c09d88d1066e 0xcec35f835106b6 0x23241e4819104fe)) (q (w 0x3a447788a70d8e 0x1d8c3a9832f083a 0x3a61418a0f00ce 0x226c45a81af1159) (w 0x18dc2a9413b805e 0x6be39f82a1077a 0x4ec0d7805311dd 0x21242d8814111a2)))))) (q (q (q (q (q (w 0x1824197865101d2 0x21406f82830f8e 0x8dc061874680a7 0x9cc024800d04aa) (w 0x1a2449c819104fa 0x75c70440c383be 0xb8c1e08191077e 0xa9c06380c31146)) (q (w 0xe841148e0881d3 0xa9c06180c68277 0x9fc12c87088187 0x228417183370452) (w 0x124061835906a6 0x18240ef86891272 0xd4c09d4049854e 0xb8c07483fb06b2))) (q (q (w 0x1ad430480491146 0x642024c419010a 0x229c36388c9023e 0x1dd4197841d0092) (w 0x1c643b187530156 0x37c1418a0f00ce 0x12632880530832 0x106414187c701a1)) (q (w 0xcbc42485b111c6 0x14c3288049010a 0x34381404981be 0x77c344833704fe) (w 0xe841148e090e12 0xfec1ac8353009a 0xb8c20c82a701d2 0xc4c2f08cfe801b)))) (q (q (q (w 0x155421384f70b9a 0x1d8c13f80ed0aae 0x15d414187c700ce 0x2c8a042c8d100a7) (w 0xd6413540d181da 0xadc18189390622 0x47e03387630ea6 0x12632786470091)) (q (w 0xfb209dc2b10605 0x17942a483fd04f6 0x3e40c88b230296 0x19c0fe876301da) (w 0x9fa0d7c2e30832 0x1dda114c0fb03ba 0xcf44734237837e 0x9ae153838884b3))) (q (q (w 0x54a0b4c169040d 0xcf439f820106a6 0xa0c507808e82a7 0x81e00988f2811f) (w 0x16cc04785a30289 0x1dd419788e5040e 0x12445088b30156 0xd4c1474145805e)) (q (w 0x168c6ad83090a3e 0x1ad44738a03011e 0x1dd401788b3028a 0xa0c50782e30156) (w 0x28ba047c8a10092 0x78c06282ab077e 0x6446ee83030666 0x1dd410080670ec6))))) (q (q (q (q (w 0x230c05a80c58156 0x16cc34389a111ce 0x283c19788e5040e 0xb8c1438a810506) (w 0x1f1c07288ee828b 0xa0c50782871502 0x314678899881cb 0x2d446884f70d36)) (q (w 0x280c66e86870d06 0x39447188c311b2 0x22cc0a286b511ca 0xcbc017898d011e) (w 0xa1c5408283141e 0x23e45082e30092 0x113c58782670e4d 0x6b40278a6505d2))) (q (q (w 0x3b40a5806c809f 0x1b60d681a9034e 0x1d404881870079 0x1e741b6876b00da) (w 0x5c1418a0f0152 0x22844c6804f05c6 0x13e024802f011e 0xbd2047c20f11dd)) (q (w 0x2d6518873b05ca 0x90c4f782550022 0x178c2f380e106a6 0x226c453822103be) (w 0x228c3c38295114a 0x2ac3ba832f005e 0x283c3e380670ea6 0x31602780490506)))) (q (q (q (w 0xb3c3cf86611ae5 0x22d445c88b71586 0xd4404240e5865e 0x3a442a80ef03be) (w 0x2ac3ba88f511da 0x39450782e30ec6 0xa1c540804f018a 0x19c3a982830f8e)) (q (w 0x23e435a802f0092 0x1dd447a873114aa 0x13c06280e50156 0xa0c3e382871502) (w 0xbc02480670ea6 0x1e7c1fc8190810b 0x3a6171862903be 0x18ac0aa8e7b1435))) (q (q (w 0x27bc09081cb03ba 0x2434153833d0402 0xf0407488ef0026 0xc5c31483bd077e) (w 0xb8c07280850462 0x1dd4197802f018a 0x1d8c3a980ab0fd6 0x2a0414187c700ce)) (w 0x4e0278049050e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,614090803521155609590000640032),(5,32342123337935603393560593),(6,18582182966027898591056137637376078237560380906454912233496609),(8,517972787932028935),(9,8855473085557179342880),(11,1761313),(12,1581239),(13,963884132261617799),(18,70730646931578211273465906),(19,14161666199),(21,14429937710),(22,12953542702),(23,1581242),(24,481935193277063238),(25,136903090692231),(26,66194370739048437453832234),(27,11437274089914821189654),(28,544998782669348889),(29,16174653495),(30,827014676889565655717609332750),(31,1121499123834839191),(32,8043748798918967836787),(33,14362878139),(36,15772106807),(38,1414163272303001611),(39,8855473085557179342894),(40,72544035327700243075948583),(41,5050852361142391573011155040747558),(43,31608697295079588116064290290408068527680766754822),(46,58034084702790174990802991),(47,8338914727845095194738),(48,720660612573700230),(50,1058467423098429554),(51,432),(52,8486321959278500765718),(53,517967839459205205),(54,5239393266628748042273),(55,120959232548978),(56,9187496464489939107954),(57,118210050654353),(59,6936818029516498550830),(60,9187473964635891630194),(61,3245485149206824211170577592279087),(62,1121499123834781831),(65,1751943688910684175),(68,7822351843439678726283),(70,968376734557823090),(71,8855491124144945102947),(72,9731956782),(74,1121525510368862322),(76,9597673518),(78,284758551158957378383563317290),(79,7600707155339020124207),(80,10738679823),(81,134704738541683),(82,9150422813657874776121),(83,69520835506133846121111594),(84,428),(85,413),(86,75263639108311990523805835),(87,981901281160552563),(88,100616656707630),(90,4125801216374110231535199050606415046567591942),(91,103366643679386),(94,1072111691360620170398830813226),(95,995415378846400626),(97,435612943369210359391100203294945976967215),(99,11806425149670160793647),(101,492788352587072324802083729717676285968422),(102,968390482211733654),(103,1035947225468428422),(104,10335035415),(105,1053936882281431087),(107,9187460451637449138290),(109,842273747176341672),(110,62129386946608),(111,1925166),(112,11806425149670160719904),(113,102815813951534),(114,4036922215466698771108553867061142870836043823),(115,842273195205484590),(116,6288294727676311582168549293482031),(117,968358592347521070),(120,102815948423322),(121,1035927973074952234),(122,100616052621465),(127,1540279456911474758),(131,1121523313090437255),(132,1121525514597146738),(133,9187559539076192723097),(140,8043748803868984664179),(141,1053944570607689742),(142,9187541518080613662834),(143,255041944627707427013817393184),(144,7464223873909382567510261274902572),(145,9187564036078750515314),(146,7084270384367352807457),(147,75264524655616365983866994),(148,75263602129241702866690182),(149,120410953375858),(150,100617193595030),(151,8080637785666051260531),(152,103372308144013731087409174),(153,12282208401),(154,14429692049),(155,1121517265575280754),(156,517973337956999210),(157,508942495779127313),(159,9150688560678224183411),(160,9187537021078056058994),(161,120411020517523),(163,102815948431406),(164,136903694557298),(166,579421832738861276574572347418),(167,102816485367922),(168,84672462856327),(169,33800793645863540949827487430554473530686815199264),(170,1824007880823758854),(171,986391135013634187),(172,927842139089559599),(176,7084252370518934732846),(177,8080520683831348519046),(178,120409073991837),(180,986402127915147310),(184,8634062617631083618351),(186,101709188136992),(187,9150449851753614925856),(188,134155586650226),(189,118207835938951),(190,842271545871089778),(191,986406528444670087),(192,118209782194321),(193,9150580474289180573846),(194,75264266311108648865300594),(195,131955220938833),(196,70730536237639808068935794),(197,136343804387353),(198,70730646652354481600380956),(199,9187559539073642471538),(200,11437499272096421175334),(201,1121523315506872434),(202,113648177732349567897698486),(203,11806781000569565970464),(206,72544183235002224681017386),(207,4021732517377980375087),(208,104580127104886313314869274),(215,34759015656393339046322209),(216,11806461178467112427545),(218,616560033843221333926924902432),(222,614090802119094909275252056096),(226,411078048215947592297046454630857218318378),(227,7932937721840172687406),(229,222104838832168),(230,8486326530504804843567),(231,846820508149536170096974290966),(236,2609500278247919831964112394942857018977108007),(237,71946777627503729082699564317621436448),(240,5030607070697897949999206209347616),(242,127005875298350),(243,6125540256393235927987932551790632),(244,94019452526638),(245,70730646787462470421659686),(248,1080992568866095151),(249,1121516715685077106),(250,1859630),(252,8486470663288825004182),(253,1121499123901980838),(254,30790016974870),(255,134156257861819),(256,11806425149669825126432),(257,60150000983179944356001954265081249824),(258,1612345298024603689),(260,6936868843000473018281953585455155),(264,74962256289190369471160367),(266,1053958323831988271),(267,136903963025522),(269,72544035606993245336952879),(270,69520835506151994505420842),(274,9187537015030875889778),(276,11437373169107428827143),(278,1035943925054070831),(279,136904365195347),(282,1441187618913452080),(283,7896026207200690184331),(284,569508639874070957905364803631),(285,819754100241612915),(286,8080637785668333297779),(288,6899902023371278147630),(289,747788327911460495553596801038),(291,16712114290),(292,70730241085224981237751855),(293,8633918497493259206703),(294,68311393191214651712667762),(295,6369256037377222894484793686614043),(296,47834259308566),(297,1360113478899384334),(299,13429720619805338624043),(300,1080899648455303200),(301,911160443089524823706361634873),(302,747788327911460538984306098190),(304,102816619053134),(305,1360113478899417102),(308,16443416690),(309,13577312604388730609711),(310,1360112928808026126),(311,75264524538506283131994285),(312,9003002005453882687644),(313,1396146674501730326),(314,87970997657646),(318,1396146674501828646),(319,1396146124410372118),(320,544983387359035417),(321,420),(322,376370346118227025904720535584),(323,416),(324,70730241089747271422132338),(325,616566683599780431486799937651),(326,424),(328,569508639874070957905968783407),(329,1121528264047124661),(330,7261682063565781206096727329161263),(331,136901479784494),(332,481935743771099215),(335,911160443089524823706361520160),(340,4243215057748501389391),(342,517972787932479526),(345,63779392733266),(348,517972787932512298),(349,1693419987324829752),(350,104580717454789895864901658),(351,26391433527334),(352,11142482000994619482150),(353,32703664017738734952550731854524219007199855042606),(355,87971198984238),(356,60150000983179944355979436267078639656),(360,1540278906820018198),(361,6715159840511958048800),(362,75263971167721363864731762),(366,134152364900398),(367,968374537145081902),(368,828762946549137454),(371,75264635363083714307473454),(372,9799065646),(373,544997684231667760),(375,96723215973969593341706272),(376,12618117929805699014681),(380,102816619585650),(381,100617327632498),(382,102816350888050),(383,963886882650996851),(384,616562451990463370417616601134),(385,35737886392352),(386,12618036865563303231567),(387,8486331036855090610223),(388,11806781000567618994208),(389,463919145969901590),(390,58830449360938),(394,1121523315506864242),(395,4243233054552609906714),(396,134704335839346),(399,846779546632380530),(401,579421832443650278667359617050),(402,846779545893888046),(403,9003065053097269018671),(404,8855085709465080946720),(405,75264192533143952200892568),(406,1581110),(409,35738154893344),(410,34156139261156903793066016),(411,11437373171306787553299),(412,792356587177400500631468638240),(413,960732746783178471124440047654),(414,508942495779250208),(416,8855085709464812511264),(417,824258247879999602),(418,69520134538887691735285807),(419,32342566095827116572925966),(421,824256598410469415),(426,5050916747929516691423016178425917),(431,11142315338119445266446),(432,87971266175022),(433,15705055278),(435,1540279456911474710),(438,7505070978810781986962331767668786),(439,100615851221127),(440,8338910223695779127410),(442,9150454358654194024600),(443,9187496483181703692402),(444,1080963428250681391),(448,9150454358104304099480),(449,72846414577305448212226095),(450,14698537099),(451,1121522765146243118),(453,990912328974418034),(456,11142189240628413808657),(457,9187564036628506329202),(458,75264487744112722690883698),(459,103366643572850),(465,134697892593714),(466,8633941019883402027051),(467,569508639911113083534466506799),(468,465521978879489530048764035118),(470,34759015656392788417978390),(471,1396198901304148006),(472,8486520188037359353903),(482,70729060223369592003510319),(483,34760565381062160053256230),(485,101709188038688),(486,136904701305001),(487,12953542813),(490,38884584291486334148847883814657450006),(493,8670811988389457387634),(494,8486470650642897723439),(495,69521204589647310141702191),(496,1035928530347778095),(497,102814404665390),(498,8486470661088258187311),(499,8486430116044812189743),(500,8633918500242038349871),(501,842273747645841542),(503,1072111387911702669827462397966),(504,968376736503939206),(505,1116998272919207993),(506,113810192154670),(507,8633923006042299793455),(511,8634062628076712517679),(512,136905037152370),(513,842273746773524594),(514,118207768829998),(515,986391135013363758),(516,84122707042350),(517,84672664100910),(518,579418808837617502599097942063),(519,124259244089458),(520,8633945524040436645935),(521,534855083633995086548178124847),(524,704545),(525,819739804778512417),(526,1523776),(537,105563586428961),(538,98531328466168114862940166),(540,14698496157),(548,1504246261309063182),(550,102816619495563),(556,1040432681274572938),(558,103367400792108542871592982),(559,9150553451042148909206),(568,118209782366265),(573,124259646742642),(576,269898132273184108093777444874),(580,1121520566459342962),(585,995415378242396298),(593,86321461862534),(599,8633913996085943459883),(605,9187564036628237844594),(607,837770147146031219),(608,79169199677487),(610,299615645461887276137289482254),(613,3383355),(621,6789226065828391239794),(624,124259378307186),(627,118210050654355),(636,6936809416135599331503817682403334),(639,74962403908207545475883160),(641,6863013045421294633075),(642,1121520564580032626),(650,56826413437437135541125235),(655,292766414593589277),(656,119857236893723),(657,1099002568590942322),(658,113652751966364216383176756),(671,120407261945991),(674,1099002566443196530),(675,842274297670320242),(676,517946396431958042),(681,136905036890226),(686,1824024375511933004),(694,74053569468954403721560179),(701,936862531476611143),(702,481918149437284378),(707,9150535423447419543667),(708,136904768422002),(712,1121511768487010418),(714,1499200),(725,544971292731113504),(727,34760565381070958293868591),(736,1121515066552057970),(746,986406527370879090),(750,1040449725516800150),(754,32989308665882),(760,13577312604387052888081),(766,986406526230118514),(774,1062978718233084019),(777,136903963377778),(788,481918149437308975),(802,136903963148402),(815,136903694680178),(817,101167351988371),(818,1121499673657581682),(819,124257096343666),(820,1121520564311597170),(822,1121525515335155826),(829,86321730297995),(836,463901001410535438),(838,6936818044912748806259),(844,6973707030560253460595),(849,132504104575091),(850,75263971163203469512474738),(853,8080637777418975797363),(854,292764765259038737),(859,1121515066619011186),(864,1117025213437550707),(866,100615851237521),(869,981902925864427635),(873,131957033476281),(879,8043748803866770071667),(880,569518312461471699435135221875),(890,968376736503914610),(895,132503433339027),(896,10537345171),(897,213856219643910),(898,463901001343385614),(900,213308745809960),(901,222652312666118),(903,224853617901608),(905,1058448729051603058),(907,851280397144834163),(908,3547451),(910,75264635300050911911919730),(914,9187537010630480781426),(915,105563586494497),(916,1044962120431878259),(917,255041945181199821217651351566),(918,126456051392551),(919,579422134970316159343226077299),(920,4464621008333423632416),(924,218256548134952),(927,508942496047685664),(933,9187496482084272898162),(934,136904365981810),(935,136904768684146),(937,3547439),(938,118209782169742),(939,1103481976277581939),(940,11806208973589243494429),(942,7932942225992777425031),(945,3547447),(948,8670811987839701573747),(949,7505070978810781986970028349177906),(950,842273745968218226),(953,6899902032168378056819),(955,963870386017198219),(958,3547457),(959,3187043),(961,109416530913750071848165423),(963,8634112156672665083962),(965,842273745229897842),(967,129205234262155),(970,8634112154473641828406),(972,896319142465953906),(974,3514703),(975,91277847448039477437923375),(978,3449175),(980,3514711),(981,842273197487636595),(987,3514715),(990,481917599077490714),(994,14765433011),(995,3449191),(996,102814606057617),(998,9187473961886441472114),(1001,950359589014364275),(1003,614090803521191621894345187360),(1006,3481963),(1008,111230326025496486014885905),(1023,990905181343809707),(1029,136904365719666),(1034,968358591810584710),(1047,747788326361744865268194467854),(1049,7600923328665922953231),(1060,1121525514999611506),(1079,1974499),(1085,28724166703),(1086,136903896244412),(1099,8854982126673315880992),(1144,1121528264315601077),(1157,136354877808745),(1158,8486340029205837258813),(1159,103366643605651),(1164,3383599),(1166,85221950218374),(1167,846779544618819726),(1172,3481959),(1175,1892398),(1177,1103502318786551962),(1178,116562259992721),(1182,11806425149669892284448),(1185,8855477553419323367456),(1190,11142315338119512449038),(1193,11437526296992653131814),(1194,118211527385238),(1197,16375980203),(1201,106115288629401),(1202,129205167079563),(1209,3449143),(1212,10537361542),(1213,120959232483488),(1215,3481903),(1217,8486488680436113793171),(1219,102814606057614),(1222,1695790),(1223,14698111110),(1225,846816881224440323224990384150),(1230,14832853192),(1232,136352328237113),(1233,7933045809333962743950),(1235,113810192179339),(1236,113812004143243),(1242,102815075868819),(1246,106115422896282),(1248,120409073827982),(1250,842267148361449518),(1251,864771402401169472),(1253,12550627462),(1267,1121496924475957398),(1271,11142342363015744405542),(1278,7018293144695921571928420030791706),(1281,128658296430691),(1282,12550668445),(1283,102816686727315),(1284,3481969),(1287,3449203),(1290,8634062630277010899082),(1301,8486466157489234174016),(1303,1918659564040838266886),(1304,32340684347767820887670790),(1309,6936818045460759527558),(1312,31131758528153741401669642),(1316,1098998170074448028),(1317,10268844167),(1318,13208332681418425950255),(1319,113810192121991),(1322,96718234826095207838384153),(1325,995415378779332754),(1330,1053962723153674387),(1339,1974378),(1344,3416427),(1345,8154397743114857177230),(1349,100616455323795),(1352,120409074057386),(1356,1080969473349263407),(1358,121510397894811),(1360,134155184119995),(1365,118211594215559),(1372,1072111388281020389706378379311),(1373,869298094256513184),(1377,8634112159971199967296),(1387,17833685210871661313736710),(1396,15839469781),(1397,129207314784410),(1408,12550815901),(1409,120409141239986),(1417,693638465322098827),(1436,12550750365),(1440,13208413754460270772294),(1442,968376736504135827),(1448,1080992019110232231),(1450,851242456342454304),(1451,1058466323049701515),(1455,10738647179),(1461,12282159242),(1463,105563317993505),(1466,120410617389210),(1471,981886983818403975),(1473,129757137608891),(1477,9799082127),(1488,118208238592135),(1489,120960977551547),(1490,113811735707783),(1494,1099010266179010764),(1509,972895730301067417),(1516,198465338834984),(1517,100615851294873),(1518,129207382007947),(1519,106115422830746),(1546,134156593627341),(1549,136903762043084),(1550,1040450275608289415),(1551,136903761952921),(1552,118209849516192),(1556,136904768413877),(1557,129207381745837),(1565,1121523865061089449),(1575,129756399468732),(1578,120409141239978),(1591,1121528264047395029),(1592,134156190711981),(1599,106115422896298),(1606,101167351930931),(1611,1121523315305160857),(1617,100616052621459),(1621,6863017558368784269427),(1630,100616052613262),(1631,113810192122001),(1641,1747432393037717551),(1642,1819489987075645487),(1644,102816485294234),(1646,111829881547431942942285874),(1647,981904030141407378),(1658,128107534688406),(1661,120410617741466),(1665,103366643679371),(1672,10537279627),(1676,6899906535768877908119),(1679,118207634620554),(1681,98416425255046),(1690,8486470663288824971398),(1695,9187577558973266985127),(1701,968391031765778567),(1702,968389382498336911),(1707,106115422945456),(1718,132505379938449),(1721,13355929156955920621615),(1731,136349643120727),(1736,136353804386393),(1742,119311374590104),(1751,1974318),(1760,109412029908202684592807978),(1761,101167351849095),(1765,136901614297260),(1766,100616052646035),(1774,11437499272096421175318),(1798,109411956121223638827786285),(1806,11585037196439035723823),(1812,1121528264315543731),(1823,9150404801458388541468),(1827,9187577548526832779416),(1832,12685107368),(1840,9187564034427402395801),(1848,8634098644228005576842),(1850,13208332681419566997542),(1852,1121530463137374361),(1854,109411734719758510718410799),(1858,66499000721098818089771142),(1861,108203104088588605979025455),(1862,69521352181640139468365958),(1864,9150639005135377129515),(1866,1099010266178789557),(1867,8855491099955487432747),(1874,9187577544676797251736),(1875,9187442422394056515736),(1880,1040432681274458250),(1886,69521167673662056447795350),(1893,120409141239968),(1896,100616052547719),(1900,120408805474451),(1901,113809789468811),(1903,15906685155),(1905,113810192146567),(1908,113809789468807),(1911,6862891440529069260833),(1914,10805813264),(1916,1121528812863414441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4c01780e51135 0x2a0414187c700ce 0x2160278049050e 0x28c4343830f0565) (w 0x3ec07c89ef0a82 0xf540ef8a4d0bce 0x1e1c14a88a5114e 0x19c3a9832f1146)) (q (w 0x1241418a0f0f8e 0x30a062c085009e 0x23d4476800d06ba 0x1d8c3a980ab0eea) (w 0xa0c50780670e32 0x314042804f0092 0x342006c0130832 0x30e18b83ad0296))) (q (q (w 0x1064062800d0462 0x36042804f0026 0x4945b74013925e 0x13e04881ad05d2) (w 0xa9c19c406d80da 0x6e40d3408591ea 0x25341778e3f00ea 0x2ac3ba82a7127a)) (q (w 0x6f41e180670ea6 0x225c47e4091865e 0x21418b814b0122 0x2160558775065e) (w 0x2ac3ba815311e9 0x2461418a0f05c6 0x1c0c06483a30dd5 0x4840ee80470c56)))) (q (q (q (w 0x24f44f7894d0e12 0x1fac3ba82a70402 0x8c403387530156 0xf041df83bd062e) (w 0x2dd2062c2e30c52 0x239a064c87d05fe 0x21435a8091018a 0x34017841d0b86)) (q (w 0x3645080490026 0xf0407c81d7145d 0x11c1d689ef077e 0x46c11883170c52) (w 0xb8c114875311ca 0x106402480670ec6 0x3a5c0614047854e 0x1074450804711ea))) (q (q (w 0x3600680490026 0x4e4058e2900e1 0x11e0068049065e 0x183c224408583ea) (w 0xe442f8807f09be 0x10740f088ea8123 0x30e473800d1142 0x7f416b819502f1)) (q (w 0x20342de800d06ba 0x3b4024841d0156 0xcbc0d6804f0352 0x31606188eb005e) (w 0x22cc068c2a701e5 0x314118802f065e 0x39602488e51142 0x23f403d83fd0f3d))))) (q (q (q (q (w 0x31407288ef1172 0x30c0d6841911ca 0xbc45080670ea6 0x31649780c38092) (w 0x31420e873111d5 0x22e44a188fc81cb 0x396061802f01ca 0x1dfc39c85b71c19)) (q (w 0x1202077c7350e6e 0x18b4025855d09f2 0x35cc30c85e9086a 0x1e3440485b70a4a) (w 0x203438781cb0f82 0xa1c54080a90f52 0x7740eb82a7129a 0x19c3a9823113de))) (q (q (w 0xd7406383c1077e 0x6da025c0ab0eea 0x2040778ad70502 0xefc1e0804b0122) (w 0x25340eb81dd0786 0xd7415389ef018e 0x1dd420c85c31166 0x19c3a980ab0fd6)) (q (w 0xa1c54080a90f3a 0x31447588e50462 0x34061802f1142 0x12e473804901ca) (w 0x19944314081810a 0x1cfc1a883bd0786 0xcc415f4085867a 0xb64459819f046a)))) (q (q (q (w 0x127c2a983bd1c3a 0x1c645408d730c56 0x19c143830d0eea 0x20447282310156) (w 0xbc02580470b62 0x36450800d0092 0x125421c40479b5e 0x11432588d90d82)) (q (w 0x152406081550e06 0x77413b8cd30396 0x22841df8ddd0322 0xa8c14e80670ec6) (w 0x3419980470b56 0xc24024841d06ba 0x2ac3ba802f06ba 0x192c0064045883a))) (q (q (w 0x20e43c186ee8097 0x17c05f883f106a 0x11c024832f026a 0xd7c19b808280bf) (w 0x239439688c319a6 0x16f4025805f11a2 0x1d4c2d58049065e 0xa1c54080670ec6)) (q (w 0x11445083bf077a 0xd7419980470d5a 0xc240068649083a 0xd7401780ab0eea) (w 0x19240064045883a 0x11602288ea8097 0x238a02fc1af1141 0x1ee20c81ad00f6)))))) (q (q (q (q (q (w 0xcbc03d83fd01e5 0x239420e88a10462 0x12c0238049008a 0x2f642f7404591d6) (w 0x1ee1c981228097 0x2b0c11881df0195 0x2a043e388b7116a 0x1252040c283050e)) (q (w 0xd5421c864b083e 0x15240aa88db0cf6 0x21941df827719aa 0x77c0ee80ed107a) (w 0x1ab43ac83330606 0x2ac3ba81911bba 0x11c04080670ec6 0x12402288a1001a))) (q (q (w 0xfe40264083805e 0x3ec19b811f0e06 0x215419d805311a2 0x1d4c0ef80e904fe) (w 0xb8c03387190ec6 0x236a026c35b06a2 0x55408280fd0192 0x6e403a800f0346)) (q (w 0x24340e5894d057e 0x52c1de83c107f2 0x214c11887bd0c52 0xd6c1ac804d11da) (w 0xb8c040808306a6 0x19c3a98049005e 0x3e02380451142 0xc6c2a9866b0b11)))) (q (q (q (w 0x3c4058071063a 0x34024832f0b7a 0x3e0068649008a 0xbc20e805f00d9) (w 0x1b2023c8a1001e 0x11c45983fb0c52 0x239401788a105c6 0x1d2a023c00f0092)) (q (w 0x14a418d87c500f2 0x1d3440580710e3a 0xcbc2de8047048e 0x3c00b80450092) (w 0x22006c00d0c92 0x3e1c28b6b02d2 0x4ea022c0270729 0x226c4538831014a))) (q (q (w 0x344474047805e 0x5441b78b7e8093 0xa7c471404d8226 0x14e05587eb11ce) (w 0x1d540e680d50471 0x2ec520405f822e 0x1c602988ea80db 0x8c415c84d90af5)) (q (w 0x239415382eb1682 0x239c47588e31406 0x194401788b31142 0x1e64c682830f8e) (w 0x1fac47a829f11d9 0xbc1d240818156 0x228c03680088107 0xc4412a894d0466))))) (q (q (q (q (w 0x20c1a083290102 0x97454c82631d22 0x1e403a8093012e 0x19c3a98651005e) (w 0xd2c4f7406d931a 0x26c03c4083867a 0xb5c3de406d80da 0x1d5403cc1cd0296)) (q (w 0x1e40d540a5822e 0x1d4049882e80f3 0x20604088f88177 0x239c4718d910509) (w 0x1e408180a50183 0x194420e80811142 0x1e64758049131a 0x2a64023810307dd))) (q (q (w 0x1e403a80930176 0x20401780670ea6 0x26343288049083a 0x6e43338398808f) (w 0xd3c1a4886903da 0x15f416b83c30106 0x1d4c45082310f7a 0x2042de802f00ce)) (q (w 0x3ba4527814b0226 0x1b420e80470226 0x11e0248651131a 0x218a036c9791ddd) (w 0xf0c5b780091a22 0x4340a5806d0afa 0x6b40d48cbd034e 0xbc4c6841d11ca)))) (q (q (q (w 0x1b63288049008e 0x240d98dcd10b9 0x24c04b80bb1062 0x1d4c0d688e500da) (w 0x1944024804700ce 0x2e9420e802f131a 0x192c0248047035a 0x1b6260811a808f)) (q (w 0x9ac06e84a104ad 0x1f9c2da86830d7a 0x79c387839d0f82 0xda43f58753141e) (w 0x19c14183bf0782 0xa9c39f833d0156 0x1d4c1df81c480f3 0xa9c033873f067a))) (q (q (w 0x11e32a80468103 0x22cc47382310101 0x206006802f11ca 0x32fa04bccbd0e4d) (w 0x6b421987270206 0x2ee2708c6e814b 0xe5406780ad0111 0xcc3a680bb004e)) (q (w 0x30e17d81f2815b 0x31666f8a5b0c25 0xcc1c280c30011 0x30c05d874a8187) (w 0x11cc21c888c8177 0xafc186885b03b2 0x12bc44982a70a3e 0xbc44388950f2a))))))) (q (q (q (q (q (q (w 0x15b2061c98d001a 0x90c03a8009021a 0xd4465581d51a7e 0xcc1c288e7067a) (w 0x19c3a980c30526 0x2342063c047131a 0xe7403a802500be 0x34fc4f782430d36)) (q (w 0x1cfc1a88cab03aa 0x30c1498033067a 0x11c4c680670ea6 0x67c05e405f818e) (w 0x127c04e83510592 0x4e41868203040a 0x237c74b88f5011e 0x1074063805f11de))) (q (q (w 0xa0c14387c71502 0x30c4c686b500ce 0x17e02388a10ca2 0x16f402f8013008d) (w 0x56c0e440138ca2 0x3b6c5af80ad0aea 0xec408b8009072a 0xcc4c6802f0176)) (q (w 0x19442de8013008e 0x4e325865500be 0x22023c2a507dd 0x2e940528dcd134e) (w 0xbc009888f035a 0x263c0754013801a 0x102202fc1171306 0x17c370408f8206)))) (q (q (q (w 0x71c08b850303ca 0x260c161405f8026 0x34447801311c6 0x23ac14187c7125e) (w 0x223c08b805f052e 0xdac15d405f801a 0x20ec0478d8710a2 0x27647587e11216)) (q (w 0x22cc006888f125e 0x20343f588c3005e 0x239c02f88d10156 0x65c36e40a58026) (w 0x13dc4c7802f16ea 0xc2c12888d90ab6 0x140c25f80ed08ba 0xab42e481d50bc2))) (q (q (w 0x230c471842b1406 0x1ea405587750026 0x223c14187c70152 0x37c49788e5001a) (w 0x17c46880a5052e 0x17e006888f11ce 0x2964ce8e8519f5 0x1fc6108ef510c5)) (q (w 0x1cfc1f783510786 0x45c1538067067a 0x2ae412d8078815b 0xdac42881030372) (w 0xcf403382a7111e 0xf0c43184cb0fd6 0x344416040798e7e 0x32ac0f6800903aa))))) (q (q (q (q (w 0x230c4738293074e 0x34447801302b2 0x170c32780808177 0x218c03c88eb0176) (w 0x1cfc3a983510786 0x22cc4738067067a 0x34017805f1142 0xa4c2de830080bf)) (q (w 0xb7a03cc0bf01be 0x34d416a80df0312 0x1e603c812b1d7a 0x4dc2d1858f02c1) (w 0x91c173837f06fa 0x61472381368177 0x2ec081833f017b 0x16f40bc80d9018a))) (q (q (w 0x37c1238293070e 0x21c0d540bb805e 0x1e608b80788187 0x2142061c16d0185) (w 0x60420288630362 0x1f8404e883b11a2 0x2ac504877d101a 0x223c475828d00ce)) (q (w 0xbc45988a1001a 0x2ec063c0131186 0x239c006888f00be 0x4c47380c700f2) (w 0x1e602f800d111e 0x3040c381bf1571 0x2b402982eb00ce 0x230c450800d111e)))) (q (q (q (w 0x239c03c82a70026 0x238c475802f1166 0x45c08180c080a7 0x3444788eb00a6) (w 0x14e03c802f1166 0x22cc450805f0109 0x14c03c88e7005e 0x228202fc92f00a7)) (q (w 0x17c02985c30102 0x9d2029c0530c9e 0xa4281405f8226 0x45c1f280410dc2) (w 0x344404b40798026 0x31c1f08009010e 0x223c0d6802f1da2 0x1312040c00d00a6))) (q (q (w 0x56c03a804f00ba 0x61c6e68bdb197a 0x10cc5b788eb11c6 0x6b4009802f1186) (w 0x34029888f0832 0x25e4393405d8102 0x6b4768808f06c2 0x94c15388b28103)) (q (w 0x1640048a8b03aa 0xbc07a8cbd00ea 0x25fc006888f035a 0x128a042c053051a) (w 0x214393408f8d8a 0x3b44047802f0102 0x34029888f035a 0x2a64327811a8103)))))) (q (q (q (q (q (w 0x2dbc65e892f00ea 0x14c44781ad005e 0x239c040805d001a 0x32f4331891c80bb) (w 0x1c9a040c37f01ea 0x6b476880810266 0x136c22c8290810b 0xdfc0818cbd05c2)) (q (w 0x2dbc6e68bdb02b6 0x6b401780850866 0x17404bc00d111e 0x176324805380a6) (w 0xd32056cdaf00a5 0xdfc2ba8e6107be 0x3061b2819e8177 0x147a063c64700a5))) (q (q (w 0x10e443183090182 0x11dc01788b31142 0x35cc118861908e6 0x230c4758a0311ca) (w 0x1f7405587751142 0x2b40638013051a 0x280c73e88e48183 0x228446188d90c8e)) (q (w 0x4c14687dd00a6 0x14c32480ad0182 0x30c76c80088183 0x1b2061c103037e) (w 0x32e03f80c98c8e 0x14fc4c78bdb16dd 0x223c09981ad005e 0x22c06440cf801a)))) (q (q (q (w 0x32f40ad80750012 0x5640d6805317b6 0x326006888f0026 0x6b45b78ed10945) (w 0x56401780c901ab 0x30444780ad0026 0x29da064c41d001a 0x1064029898f0342)) (q (w 0x52c2198ed10026 0x6b4017872701ea 0x21ec3db800d111e 0x32405680c1005e) (w 0x2a43d481ce8183 0x3444065883a8193 0xbc45988c30012 0x124009815900a6))) (q (q (w 0x1fc02340dd815a 0x19c20e88c31076 0x12406e811306de 0x3040098097015a) (w 0x3761018866808f 0xe9a072c0131185 0x3be436c83070642 0x8b409740e980a6)) (q (w 0x28c2b640eb8b36 0x155c2c78c1b182a 0x140c3aa80291556 0x45c1f282910472) (w 0x2b4060804900a6 0x9dc15c40a38026 0x3ac1a884730606 0x12fc614898f1956))))) (q (q (q (q (w 0x7ac2e481d50bc2 0x228c3c388a50856 0x3ae468828d1252 0x32ac34c81031d4d) (w 0x37443240ef869a 0x1f7405587750eb2 0x280c73a40dd851a 0xd4407781d511c6)) (q (w 0x197407280eb01ba 0x107414689290d6a 0x3ae4688053018e 0x3be432842b0319) (w 0x2b402480a301d5 0x322051c0c1008e 0x3a41a6855b01da 0x37445040eb8026))) (q (q (w 0x1ad4029865d06a2 0xb5c12785e481bb 0x3bc07683c30692 0x156c0ea88a10192) (w 0x19c38c80e901d6 0x234407280dd0026 0x31c20e80a300f2 0x12406080ad008e)) (q (w 0x11e02e80c1012e 0x6ac0dd807500d9 0x3fc0768a2b034a 0xbc05487a906ce) (w 0x13dc6c888d10026 0x191c2d18b750716 0x2f6c02380531b5e 0x147a02ec04902be)))) (q (q (q (w 0x23941e1823103b6 0x191c20e88a110c6 0x174029800d1b5e 0x30a02ec04700ce) (w 0x13404740799496 0x20ec06580ac811f 0x12402e8053011e 0x28e00988c3083a)) (q (w 0xd442f28c8d10a1 0xc2429083c30362 0x23ac45080a310c6 0xbc0558775083a) (w 0x14c324805d0092 0x1c9a051c0cf00bb 0xbc051843300f2 0x1e6006805d111e))) (q (q (w 0x1d445980c700d9 0xbc0478b6f197a 0x344478079035a 0x22036c05d015a) (w 0x3d465e80590dfe 0x1b42198727009a 0x1e40d68053005e 0x36006805d111e)) (q (w 0x34023807b00a5 0xb5475e404d8026 0x1a9202cc1170256 0x19a42d1813706fa) (w 0x21bc02c815f17b6 0x3402480530c92 0x1f3202ec013008e 0xbc1bb85a1032e)))))))) (q (q (q (q (q (q (q (w 0x19244378059012e 0x12405587750026 0x1740068053008e 0x176062874c80b3) (w 0x16432385bd009a 0x5640238053001a 0x19240248013015a 0x11ec3a5404d80a6)) (q (w 0x1ec123827110de 0x191c0938013005e 0x124029800d008e 0x2852006c059009a) (w 0x33641dd82410fa6 0xbb40064013801a 0x11e179800c805f 0x32024c14f0019))) (q (q (w 0x8fc006404d87a6 0x166122800c80a7 0x32036c17d0019 0x5bc006407982e6) (w 0x25e0b5800c811f 0x32051c3ab0019 0x59c00640ad82ba 0x30e1d9800c8183)) (q (w 0x32062c3b70019 0xed400640c78772 0x33e1ec800c8197 0x3206ec2f90019) (w 0x38c00640e5828e 0x3a61e8800c81c7 0x32075c2fd0019 0x26d400640ef87ae)))) (q (q (q (w 0x3f64e5800c81e7 0x3207fc3db0019 0x854006410d8806 0x47e615800c8237) (w 0x32090cb830019 0x2f7c00641238a0a 0x49e125800c824b 0x32099cc550019)) (q (w 0x355c00641359a06 0x2de05b800c8273 0x3209dc9870019 0x59400641458a2a) (w 0x53e273800c828f 0x320a9cb570019 0x243c006415587e2 0x56e2a2800c82b3))) (q (q (w 0x320aec5470019 0x1644006415f83fe 0x596192800c82c3 0x320b3cc7f0019) (w 0xea40064169864e 0x5b6355800c82d7 0x320b7c3dd0019 0xf8c00641738f92)) (q (w 0x5f651d800c82f3 0x320c0ca070019 0xf3c006418589fe 0x6361e2800c8313) (w 0x320c8cb450019 0x259400641958d1a 0x67e550800c832f 0x320d1cba30019))))) (q (q (q (q (w 0xfa400641af8eba 0x6ce226800c8363 0x320dbcecb0019 0xfdc00641b99672) (w 0x6f61ff800c8377 0x320e2c7690019 0x98400641c78f1e 0x736728800c8397)) (q (w 0x320e7c3810019 0x7ec00641d7880e 0xfe01f800c83b3 0x320edc91f0019) (w 0x1dcc00641dd8eda 0x78e580800c83c3 0x320f2cb030019 0x5c400641e78f16))) (q (q (w 0x7ae3cc800c82e3 0x320f9c7ab0019 0x26f400641fb868a 0x8061b8800c83ff) (w 0x3200dc01b0019 0xe0c00640438086 0x81637a800c8407 0x32103ccd90019)) (q (w 0x1c4c006420f847a 0x886502800c842b 0x32114ca910019 0x1044006416382c6) (w 0x8c6209800c845b 0x3211ac9c50019 0x234006407780ee 0xae015800c811b)))) (q (q (q (w 0x32073c0e70019 0xb400642399352 0x8f61f5800c805b 0x3203ec07d0019) (w 0x5fc006423f9a32 0x9064e0800c82ff 0x32078c0f10019 0xc7c00640db81b6)) (q (w 0x9161cb800c8487 0x320abc1570019 0x168c3ff400d80e6 0x36a039c0cf0872) (w 0x2c40ec40cf81de 0xccc45940b186fa 0x2222125c3631342 0x93e448888d1b82))) (q (q (w 0x2be2aa8c6f015d 0x7a40e9837303b1 0x8d20f4c0b101ca 0x592072c0e500fa) (w 0xae20b2c1d301de 0x83c0998473044e 0x238c472824b077a 0x1cba107c02b01be)) (q (w 0x83c0d683f514ca 0xac04780e701be 0x33742808208841f 0x236447288c30856) (w 0x1e94507888f11c6 0x37c468898d0506 0x2142107c02b041e 0xef417880770816)))))) (q (q (q (q (q (w 0x2344141824b0f4a 0x223c10780df0056 0x230c215820f91d6 0xac468898d11c6) (w 0x29941744235811e 0x8d40d683f5034e 0x214211ac08f01be 0x3f441d82f11496)) (q (w 0x2a4107800b0f52 0x230c45989a10856 0x238c46c88eb11ca 0xac468802d111e) (w 0x2e06f898d046a 0x1c9c0d382c701f9 0x6b40168221009e 0x203404e400b8016))) (q (q (w 0x22cc01588d10fd6 0x239c46180ab0032 0x2c0eb800f1b5e 0x172435d82b2801f) (w 0x16cc49485010552 0x16f4472828d0402 0x2344471842b11b2 0x23ac46180df005b)) (q (w 0x2c015800f131a 0x3e06a87268017 0x822027c073028d 0x89c01a8a1509ee) (w 0x23c0098a0301ce 0x230c21588e5111e 0x2a43d488e311a2 0x156c18240138056)))) (q (q (q (w 0x1d3407784f70b82 0x1ea400980770246 0x23c468800b0152 0x37c2de88c311c6) (w 0x942009c02b131a 0x285412084f701da 0x10ac00980030132 0x238c4c680df1186)) (q (w 0x4e01588d1011e 0xd606f85bd00b9 0x3e4229806b00ad 0x1e743db80fb01ee) (w 0x280c12880310532 0x140415488e50152 0x10ac46c888f01be 0xb72018c8e31186))) (q (q (w 0xc4123803501d6 0xac4688013131a 0x902009c00b0d6a 0xc607181e916d6) (w 0x8a401f81790479 0x312018c1d70062 0xa4c0b280e5019e 0x2c00980b11b5e)) (q (w 0x15e0c082e0806b 0xa6c0b580990011 0x5341998303077a 0x6401580df131a) (w 0xd4406080970296 0x1ac0fa820080d7 0x25c060805701ca 0x4c018802b006a))))) (q (q (q (q (w 0x2045b7402b8016 0xac0d6808500be 0x2e00580130032 0x1c5c11d831b0829) (w 0xae12788928027 0x312018c2230c05 0x24bc0054035844e 0x7cc10381d28017)) (q (w 0xb6c1a9827c80af 0x191c00380d280bf 0x4940ff86a30476 0x82c115804a80d7) (w 0x3a52025c6890e0a 0x1ce0e8822d0642 0x1de146897f04c5 0x4c0b3408180ea))) (q (q (w 0x94c136829b044e 0x2761e382ac8133 0x16ac181820d0169 0x3a2c507801104f2) (w 0x27411582830f8e 0x19c3b181df00be 0xb9400a870a8023 0x12c1ae895304e6)) (q (w 0x4412982a719aa 0x19c3b1875300be 0x3a2c228809d0466 0x77c15682830f8e) (w 0x124402c860c8023 0x18e4249860c802b 0x12e03e8053023e 0x1e400a86e70189)))) (q (q (q (w 0x3c200ac05917ba 0x17fc5a8405380a6 0x17e1be8c3b03b2 0x44408d85dd0321) (w 0x7dc221872880f3 0x13602688f08163 0x2c1c2823d024d 0x240ac8082816b)) (q (w 0x1cfc1de80c3044e 0x22041c23d0016 0x23440bf8c1b0286 0x69400f809e8187) (w 0x295442840cf834e 0x2c44780d59166 0x22ca06fc0670efa 0x37c47340e38e7e))) (q (q (w 0x1cbc0bf800881bf 0x396005808f02e2 0x24073c4430081 0x2dac07288d100f2) (w 0x193c00583cd0366 0x37c0df800c81f3 0x30a006c0f911a2 0x560478aeb002a)) (q (w 0x32c1de80e311cd 0x30e08781f901b2 0x714061817b0011 0x1df406a40e38016) (w 0x223c06ac8e700ce 0x292c08286e081f3 0x5407180c101f2 0x3400588d103e2))))))) (q (q (q (q (q (q (w 0x1b440778c70802b 0x9040d780af00fa 0x45c5c5875502aa 0x540f888d102de) (w 0x15a006c00b001a 0x6ac64b809f00b6 0x2c06f81050aea 0x49a00ac8d1001a)) (q (w 0x15e00180050476 0x193c026800b002a 0x110c08a8040802b 0x5404780c101fa) (w 0x41c0e4401591a2 0x2c0d880cf0012 0x33e1e681b30c9e 0x2c460e86d31d61))) (q (q (w 0x6cc46880790012 0x2c3278015079a 0x1e606181e0802b 0x3e408a8575015d) (w 0x89c03c808f01fa 0x1e654c88d1014e 0x13c02c86cb0011 0x1d540d281c90372)) (q (w 0x7c41f381170216 0x1b2c0d440598016 0x23c05680090392 0x45c0858059012e) (w 0x5403c83e711a2 0x6aa006c00b001a 0x240df80870eee 0x89c0ca401580c2)))) (q (q (q (w 0xa9c39f8077077a 0x348c0d580751166 0x5400388e7024e 0x15e00580570016) (w 0x27f407e8a4b01a9 0x2c02b814b011e 0x15e05487b70a76 0xef403b83291065)) (q (w 0x8ec0f080cb044e 0x348c0d540599532 0x49c002800b013e 0x1660058059000e) (w 0xef40ca82270339 0x52c04783230652 0x15e005805700b2 0x49c004803f02a1))) (q (q (w 0x239a02cc00b0362 0xc8c7588351127a 0x39402c814b0182 0xf340d9864f0016) (w 0x89c04081aa80b3 0x33c09381b9007e 0xf340d9864f0016 0xc8c1e58eb080f3)) (q (w 0x1e40a5808f0182 0xf340d980591532 0x134033877d00ae 0x15e006800b0c9e) (w 0x239c459872d13dd 0x1d4c00581e1044e 0x89c040405980ce 0xef403cc0c503b6))))) (q (q (q (q (w 0x239c45982a701c2 0x2c033877d00b2 0x3a9c0ca405980ae 0xef41a880d1044e) (w 0x239c45980e1067a 0x19c3be80fd1496 0x3429d800b00b2 0x34005821b00ae)) (q (w 0xfc0d5400d80ae 0x239a02cc197010e 0x19c3a988b30106 0x20408981508103) (w 0x15c00681f100b2 0x12c07e40598016 0x22ca025c097011e 0x71c1de80838652))) (q (q (w 0x20600581f10102 0x164040805300f9 0x15c00681f10096 0x8dc0d3400d8016) (w 0x34a025c0870356 0x49c0f0823b03a2 0x2c04f881480a7 0xa9c4734057838a)) (q (w 0x16603a811707de 0x2932040c6550019 0x109c45a88871586 0x72447380890e7e) (w 0x2c14581050846 0x341c282391db6 0x22604082830f8e 0xef404480150105)))) (q (q (q (w 0x18c11d81e30196 0x194400481e1009a 0x3532041c00d0016 0x43c0d586510236) (w 0x1e45aa836c8113 0x24c2698a990b36 0x348c14181ab141e 0x1944093811b05ae)) (q (w 0x22447380070016 0x20c040800d0016 0x49c026823a8103 0x20400180050ca2) (w 0x1b7a040c00d0016 0x745414083822a 0x99449a86ef081a 0x3a940dd81950d5e))) (q (q (w 0x1cfc19e83bd06a2 0x25c0058a4b11ce 0x8ec04780830136 0x760608651009a) (w 0xafc0128331111d 0x6544ad82270d36 0xca41a083bd0376 0x8ec459801d1532)) (q (w 0x304328804d0caa 0x2c07e808311a2 0x760068081011e 0x3b6c004865502dd) (w 0x206019800b022e 0x239c1de873f1325 0xfc02f80cb0ab6 0x3b6c0d987a901da)))))) (q (q (q (q (q (w 0x6c405a80090152 0xcc00586510caa 0x3f4006801d0102 0x36006801d0066) (w 0x1c9c02581730011 0x7c00b82210866 0x760d681a5034e 0x292c07e4033801a)) (q (w 0x17e05684330e4e 0xcc081808516dd 0x340d6805f034a 0x23ac16988b2801b) (w 0x206005803391ce 0x27c09d4085801a 0x212044c00702e6 0x40c589409b8b2a))) (q (q (w 0xdac04888511076 0x71c46188eb11ca 0x1d4c3f583bd02fa 0x2ac19e873f0f3a) (w 0x3400580a900ce 0x246473809b010a 0x1d52055c6510169 0xef40be405980b2)) (q (w 0x4c2057c00b0e7e 0x2bc76d80ed0206 0x2a403387a900b2 0x244055800d0016) (w 0x16647380850136 0xca403b83bd0069 0x22cc0a88a9900ea 0x2c02c81130356)))) (q (q (q (w 0xf2c0d74035810a 0x23440d0807080b3 0xc0c3db83511d62 0x2c15380590152) (w 0x25c06080090296 0xd404788b3010a 0x6a006c8e7001a 0x304004800d0232)) (q (w 0x21401a8097011e 0x3402f801c801b 0x328c07a800e8037 0x6c00ec1ad001f) (w 0xcaa006c00d00be 0x35b405982cb0ce2 0x414094804f0392 0x6ac0d3854d0a12))) (q (q (w 0x15402d812f0b36 0x340f0800900c6 0xd611381e08037 0x223c428872d006d) (w 0x41445980670ec6 0x2c32486e101da 0x20fa01bc01b001a 0xa9441a883d0b5e)) (q (w 0x22cc01a802b014e 0x240e2804b0c92 0xdc46882871502 0x6e006800b0036) (w 0x7e406c8647024d 0xae003810f0c92 0x3400586470379 0x16bc42a40358036))))) (q (q (q (q (w 0x1a201bc84710a6 0x1dac01b888f01ee 0xde4688283141e 0x192401b82d7024d) (w 0x22401580350c8e 0x34005801b000e 0xd60e280088037 0x239201bc6490019)) (q (w 0x223c4718a030022 0x2c008c0371166 0xe44284055806a 0xac46888eb111e) (w 0x2c00d80550112 0x191c006401b801a 0xc00580530057 0x19da00dc01b000a))) (q (q (w 0x4b4373895519ea 0x45c3aa8e8d014a 0x62c19940398c92 0x40c01f859510a2) (w 0x5b412481ab0452 0x55c1de80ef0072 0x2c0de800902c6 0x72409e8dc28073)) (q (w 0x1cbc0d581a50462 0xe4001811302a2 0x6f400d800d009e 0x1b8201cc00b0056) (w 0x274469403f822e 0x8fc064822711aa 0x2342027c1d501da 0x13c4f382d7004a)))) (q (q (q (w 0x156c0ec86d70d36 0x6cc2fd8ef906fa 0xb447540258c92 0xfc01288c3005b) (w 0x192400581b10012 0x3c412f826e804b 0xb403e81d901de 0x283c3b5803d09b2)) (q (w 0x10405482830f3a 0xb5c03a80230042 0xc08981270356 0x2c0d88649004a) (w 0x3400d802b0072 0x3200dc00d0c96 0x23c07340218c96 0x2342011c1150182))) (q (q (w 0x9605487b7057a 0x46005802b0021 0x1f431f8c4f04dd 0x1bb44d18182805b) (w 0x6bc365813f0b0e 0xa41a7802f0146 0x25c004808f0082 0x722017c1170182)) (q (w 0x1f405d802d058a 0x2b4006800b005e 0x1b2c0d4843b035e 0x104014834f0146) (w 0x30404b8009011e 0xdc008801b022e 0x23c0a5802b004a 0x238a006c0210036))))))))) (q (q (q (q (q (q (w 0x223c20c88c3068e 0x3c0d681a700ea 0x2c01588e5006e 0x3402f800d035a) (w 0x2dbc3808008801f 0x69c00f80930866 0x460d68239034a 0x36006800f00be)) (q (w 0xd402b81c3029d 0x3e00680430032 0x64039823b03fd 0x34007800b0037) (w 0x872010c649003f 0x2dc00982270386 0x2c0748203024a 0x3c010801f0032))) (q (q (w 0x70c04f400f801a 0x1c087814f0356 0x10c006800b001e 0xde411d4007801a) (w 0x3a40ff8145082a 0x2c002817b0032 0x57a007c00d000e 0x6431a81ff0eae)) (q (w 0x640058053001e 0x1c0028003001a 0x3f4001c00d0086 0x3e0e18ba0800f) (w 0x20ec396807f0131 0x19c3a980c11186 0x6400180230016 0x10c0068007001e)))) (q (q (q (w 0x1e3288003801a 0x223a007c64b0035 0x1d4035826d00a2 0x3c0ed8079008e) (w 0x7fc05b82270386 0x1d4c00180e9024a 0x3400c800b00ce 0x1e00180070caa)) (q (w 0x1c047808301f9 0x70477140038006 0x340018042800f 0x188454e80c68007) (w 0xe3c375804902c2 0x197c0a48613039a 0x2f2006c849048e 0xc18a400f848e))) (q (q (w 0x6632781408027 0x884393401b8006 0x140c6401f835a 0x2dbc056804b0836) (w 0x16001800b0e4e 0x193c6e58b6b03f5 0x3740cb800b042a 0x2dac0ee40218006)) (q (w 0x347a011c003011e 0x4ac04685fd02a6 0x1c941144025811e 0x6e42d4808f0b36) (w 0x189c6ce8ae90802 0x212400686251dbe 0x36001801b0cda 0x2c00b864f0001))))) (q (q (q (q (w 0x842000c00d1166 0x2344006800b0c9e 0x22c0c640018002 0x2e4059819b010e) (w 0x61c2c4821f0432 0x12d425683350bea 0x85c5d683bd03a6 0x47405f862b0dda)) (q (w 0x5c123804d0026 0x2c00188e7054e 0x2c0f888b30002 0xd4412c400d8002) (w 0x22cc005804d001e 0x400680050006 0xa9c00b8302801b 0x341f988b30016))) (q (q (w 0x1412c400f91ce 0x400683f3001e 0x1ea000c8b30016 0x8bc168400d8006) (w 0x10ac13987610f52 0x1cb447180f706b6 0x234442888c3111e 0x2c324886f001a)) (q (w 0x3600088b30006 0x23c09985d50511 0x6e3248000801f 0xc640fe80ed0199) (w 0x1bb40dd863d05ae 0x2c01d840f0dde 0x2fc44780298006 0x16f419983bd001e)))) (q (q (q (w 0xc00b86470036 0x341f980011166 0xae32380008037 0x6ec16b872d04f9) (w 0x19c1998763077a 0x223c00586490076 0xfcc00d802b000a 0x64598001001a)) (q (w 0x6cc0f7817502b9 0x1b940ad85bd0006 0x3fc03183bd0346 0x8c11481e5003a) (w 0x406e88b3011e 0x89c4f740058006 0x7b43ba80db1232 0x24086893d03aa))) (q (q (w 0x45c23883e511ce 0x85406e81970016 0x193c3eb864f0006 0x4459800b0042) (w 0x39c4109824c801b 0x49c08683490182 0x3740058205022e 0x73200dc0030002)) (q (w 0xd440ae824303de 0x6c10085bd04b2 0x4459800b001a 0x72002c0050006) (w 0x40028727015a 0x7940318932800b 0x80404780230452 0x192400d85bd02b6)))))) (q (q (q (q (q (w 0xc00080dd0c8e 0x163288001800a 0x2922006c6550001 0x3f4051805d1a96) (w 0x271c0d58241015a 0x202c3a68169004e 0xc25c800b048e 0x400680050b7a)) (q (w 0xe1477480088037 0x12240da401d811e 0x9c00e805d11ce 0x2c123874d02d2) (w 0x6c001864b0b7a 0x160068001000a 0x141f982590015 0xc00084b90396))) (q (q (w 0x7c000864b1166 0x191400980be8003 0x73c11640058006 0x1562006c0010016) (w 0x2421d81990632 0xdd4212812502ce 0x1bc31b861f04d2 0x91437781c7033e)) (q (w 0x9400080e900ca 0x3a400740138006 0xc3288018801f 0x10c00980010086) (w 0x3a400240138002 0x1600080430caa 0x3a412385231491 0x400181890912)))) (q (q (q (w 0x10c00980050b7a 0x70c0ce40058002 0x3a40928375044e 0xc640cc845e8033) (w 0x6141ba801904d2 0x3c074800d00e6 0x66001800b0002 0x3a00dc6490caa)) (q (w 0xd4409c400f8006 0x3a409080290cde 0x400c800f017e 0x4c002801b0b7a) (w 0x77c1d7400f8006 0x238c16b831908be 0x25cc0068185081e 0x6c2de800b0506))) (q (q (w 0x3c3258013000a 0x402180030002 0x141968000800b 0x73431c85528003) (w 0xc35b81490b82 0xc11280058002 0x11bc018400d8002 0x40018094801f)) (q (w 0x39e42d081368027 0x1340c98247183e 0x1d3a00cc0010006 0x1d3425d85790bf2) (w 0x35a00dc0010006 0x3ac02e8575008a 0x4001880b0e9a 0x7e0808ee8803b))))) (q (q (q (q (w 0x17442588c1f0e9d 0x85c077805d0aa6 0x5a432a81d301ae 0x64123804d1cf2) (w 0x6600180010016 0x7e1c2801f0319 0x5652580fd0029 0x66040864f0031)) (q (w 0xc005808f003d 0x192400c401f8002 0x4477180fc8033 0x542194011835a) (w 0x6b407980170442 0x2e200cc0010032 0x1624007821b037e 0x29240e6838d031e))) (q (q (w 0x234408484ab0966 0x140a08c1f0aee 0x2c3288013001a 0xc12380190002) (w 0x7c400f801c800b 0x6400580050b7a 0x182002c00b0066 0x6fc525817301fa)) (q (w 0x5c00a400d8002 0x400281ad01e6 0x1cac05680a0801f 0x2a6421988c3030e) (w 0x223c008800f11c6 0x2c00281ad0832 0x172002c0190002 0x12007c0030036)))) (q (q (q (w 0x5a400740118c8e 0xc005807b048e 0x6400885bd000a 0x2c0068176801f) (w 0x16002864b001e 0x1421981ad0441 0x8542de4005801a 0x32f409e8bcb0402)) (q (w 0x74c0f381eb03ee 0x23c060837b0012 0x7741a48343012e 0x1406e8103021a) (w 0x258a002c0010006 0x3a4000841712f6 0x7040db80bf000a 0x3a402180010006))) (q (w 0x1b40b34009800a 0x7040038abb026a 0x24328864b00e6 0x4001800b01d2) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h55 h59 h61 h79 h95 h97 h112 h119 h123 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3841,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z970,Z1628,(R Z2694 u114 114)⟩,⟨⟨Z316,Z4031,Z316,Z316⟩,(R Z1154 u55 55),(R Z1874 u33 33),(R (R Z2933 u59 59) u61 61)⟩,⟨(R u79 Z543 79),(R Z1283 u81 81),Z2076,(R u63 Z3273 63)⟩,⟨Z695,Z1432,Z2276,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u98 Z1736 98),Z2733⟩,⟨⟨Z353,(R (R Z4056 u48 48) u112 112),Z353,Z353⟩,Z1186,(R u34 Z1917 34),(R (R Z2990 u50 50) u62 62)⟩,⟨Z573,(R u82 Z1323 82),Z2117,Z3392⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1469 u61 61),(R u126 Z2363 126),Z3716⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3914,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1063,Z1791,Z2795⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z1973,Z3089⟩,⟨Z612,Z1375,Z2185,Z3496⟩,⟨(R u79 Z809 79),Z1502,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3949,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),(R u98 Z1828 98),Z2872⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,Z1247,Z2027,(R u126 Z3220 126)⟩,⟨Z650,Z1403,Z2231,Z3578⟩,⟨Z936,(R u126 Z1541 126),Z2647,Z3809⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3849,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z981 18),Z1632,Z2700⟩,⟨⟨Z330,Z4038,Z330,Z330⟩,(R u119 Z1159 119),Z1887,Z2947⟩,⟨Z547,Z1288,Z2091,Z3323⟩,⟨Z701,Z1438,(R Z2300 u61 61),Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,Z1752,(R Z2751 u125 125)⟩,⟨⟨Z362,Z4062,Z362,Z362⟩,Z1192,(R u98 Z1937 98),Z2995⟩,⟨Z586,(R u82 Z1331 82),(R u98 Z2145 98),Z3437⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1478,(R Z2377 u112 112),Z3722⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3924,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1071 u81 81),(R Z1795 u97 97),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1226,(R Z1983 u55 55),(R Z3095 u59 59)⟩,⟨Z616,(R (R Z1390 u95 95) u123 123),(R Z2196 u59 59),Z3536⟩,⟨(R Z829 u112 112),(R Z1525 u62 62),(R (R Z2615 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z261,Z3957,Z261,Z261⟩,(R u82 Z1114 82),(R u98 Z1838 98),(R Z2884 u55 55)⟩,⟨⟨(R Z510 u66 66),(R (R Z4138 u48 48) u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1256 u17 17),Z2043,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u79 Z657 79),Z1412,Z2243,Z3593⟩,⟨Z948,Z1547,Z2664,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),Z1649,Z2719⟩,⟨⟨(R u79 Z334 79),Z4044,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1167,Z1898,(R (R Z2960 u123 123) u125 125)⟩,⟨Z554,(R u18 Z1299 18),Z2103,Z3331⟩,⟨Z716,Z1442,Z2311,Z3658⟩⟩,⟨⟨⟨Z159,Z3902,Z159,Z159⟩,Z1038,Z1766,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z400,Z4069,Z400,Z400⟩,Z1202,(R u98 Z1948 98),(R u126 Z3004 126)⟩,⟨Z594,Z1343,(R u98 Z2154 98),Z3452⟩,⟨Z789,(R Z1494 u95 95),Z2488,Z3735⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3931 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,(R u34 Z1802 34),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4115 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1230,Z1997,Z3113⟩,⟨Z628,Z1394,Z2211,Z3542⟩,⟨(R u82 Z910 82),(R u126 Z1530 126),(R u119 Z2621 119),Z3794⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4019,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1121 82),Z1850,(R u119 Z2892 119)⟩,⟨⟨Z516,Z4155,Z516,Z516⟩,Z1265,(R Z2059 u112 112),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z663,Z1423,Z2257,Z3602⟩,⟨Z953,(R u63 Z1566 63),Z2678,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1007 82),(R (R Z1656 u95 95) u128 128),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u79 Z343 79),Z4048,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1176 u95 95),(R Z1904 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨Z558,(R u18 Z1308 18),(R Z2112 u97 97),Z3339⟩,⟨(R u79 Z751 79),Z1446,(R (R Z2326 u111 111) u125 125),Z3683⟩⟩,⟨⟨⟨Z176,Z3908,Z176,Z176⟩,Z1051,Z1780,(R u126 Z2788 126)⟩,⟨⟨Z405,Z4075,Z405,Z405⟩,Z1213,Z1958,Z3083⟩,⟨Z604,(R Z1366 u59 59),(R u98 Z2161 98),Z3488⟩,⟨(R u79 Z804 79),(R Z1498 u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3741⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3938,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),(R u34 Z1815 34),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4124 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1236,Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 Z645 79),Z1399,(R (R Z2222 u111 111) u123 123),Z3572⟩,⟨Z924,(R u126 Z1536 126),(R u119 Z2632 119),Z3803⟩⟩,⟨⟨⟨Z304,(R (R Z4025 u48 48) u112 112),Z304,Z304⟩,Z1132,Z1866,Z2912⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,Z1274,Z2065,(R u63 Z3246 63)⟩,⟨Z679,Z1427,Z2269,Z3616⟩,⟨(R Z964 u81 81),Z1617,Z2690,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),Z1629,(R Z2696 u114 114)⟩,⟨⟨Z319,Z4032,Z319,Z319⟩,(R Z1155 u55 55),Z1880,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u79 Z544 79),(R Z1285 u81 81),Z2077,Z3317⟩,⟨Z697,Z1433,Z2294,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z1739 98),Z2736⟩,⟨⟨Z354,Z4059,Z354,Z354⟩,Z1187,(R u34 Z1924 34),(R (R Z2991 u50 50) u62 62)⟩,⟨Z579,(R u82 Z1325 82),(R u34 Z2125 34),Z3397⟩,⟨(R (R u79 Z772 79) u111 111),(R Z1470 u61 61),(R u126 Z2365 126),Z3718⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3915,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1064,Z1792,(R u126 Z2799 126)⟩,⟨⟨(R u1 Z420 1),(R (R Z4105 u48 48) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1223,Z1976,(R Z3092 u59 59)⟩,⟨Z613,Z1381,(R Z2191 u59 59),Z3498⟩,⟨(R u79 Z811 79),Z1503,Z2594,Z3784⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3952 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),(R u98 Z1829 98),(R Z2880 u55 55)⟩,⟨⟨Z497,(R (R Z4135 u48 48) u112 112),Z497,Z497⟩,Z1248,Z2030,(R u126 Z3221 126)⟩,⟨Z652,Z1404,Z2232,Z3579⟩,⟨Z937,(R u126 Z1542 126),Z2652,Z3810⟩⟩⟩,⟨⟨⟨⟨Z88,Z3854,Z88,Z88⟩,(R u18 Z983 18),Z1643,Z2706⟩,⟨⟨(R u79 Z331 79),Z4039,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1161,Z1892,Z2948⟩,⟨Z548,(R u18 Z1290 18),Z2093,Z3325⟩,⟨Z704,Z1439,(R Z2302 u61 61),Z3644⟩⟩,⟨⟨⟨Z139,Z3895,Z139,Z139⟩,Z1027,Z1763,Z2753⟩,⟨⟨Z363,Z4063,Z363,Z363⟩,Z1197,(R u98 Z1942 98),(R u126 Z2997 126)⟩,⟨Z588,(R u82 Z1332 82),(R u98 Z2148 98),Z3439⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1479,(R u63 Z2394 63),Z3724⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3925,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1072 u81 81),(R Z1796 u97 97),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1227,(R Z1984 u55 55),(R Z3096 u59 59)⟩,⟨Z618,(R Z1391 u123 123),Z2198,Z3538⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1527,(R (R Z2616 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨Z276,Z3959,Z276,Z276⟩,(R u82 Z1115 82),(R u98 Z1839 98),(R u119 Z2886 119)⟩,⟨⟨(R Z511 u66 66),(R (R Z4139 u48 48) u112 112),(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1259 u17 17),Z2044,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u79 Z658 79),Z1413,(R Z2249 u48 48),Z3594⟩,⟨Z949,(R u63 Z1557 63),Z2665,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3862,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R Z1653 u95 95),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u79 Z335 79),Z4045,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u119 Z1168 119),(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u79 Z555 79),(R u18 Z1302 18),Z2106,Z3333⟩,⟨Z718,Z1443,Z2320,Z3665⟩⟩,⟨⟨⟨Z172,Z3903,Z172,Z172⟩,Z1039,(R Z1768 u33 33),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z402,(R (R Z4070 u48 48) u112 112),Z402,Z402⟩,Z1210,(R u98 Z1949 98),(R Z3015 u114 114)⟩,⟨Z597,Z1355,(R u98 Z2157 98),Z3456⟩,⟨Z791,(R (R Z1495 u95 95) u125 125),Z2499,Z3737⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3934,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1077 18),(R u34 Z1810 34),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1231,(R u119 Z2000 119),Z3117⟩,⟨Z637,Z1395,(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u126 Z1533 126),Z2623,Z3799⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4022,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1126,Z1852,(R u119 Z2895 119)⟩,⟨⟨Z520,Z4156,Z520,Z520⟩,Z1267,(R Z2062 u112 112),(R (R u126 Z3229 126) u128 128)⟩,⟨Z664,Z1424,Z2258,Z3613⟩,⟨Z960,(R u63 Z1568 63),Z2681,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1008 82),(R (R Z1657 u95 95) u128 128),(R u119 Z2727 119)⟩,⟨⟨(R u79 Z344 79),Z4050,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1182,Z1905,Z2965⟩,⟨Z562,(R u82 Z1316 82),(R Z2114 u97 97),Z3341⟩,⟨(R u79 Z752 79),Z1447,(R (R Z2328 u111 111) u125 125),Z3684⟩⟩,⟨⟨⟨Z185,(R (R Z3909 u48 48) u112 112),Z185,Z185⟩,Z1052,Z1781,Z2789⟩,⟨⟨Z406,Z4076,Z406,Z406⟩,Z1214,Z1965,Z3085⟩,⟨Z607,(R Z1367 u59 59),Z2170,Z3491⟩,⟨(R u79 Z805 79),(R (R Z1499 u95 95) u125 125),Z2525,Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3944,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),Z1824,(R u119 Z2855 119)⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,Z1239,Z2014,(R Z3121 u123 123)⟩,⟨(R u79 Z646 79),Z1400,Z2223,Z3574⟩,⟨Z926,Z1538,(R u119 Z2633 119),Z3805⟩⟩,⟨⟨⟨Z306,Z4028,Z306,Z306⟩,Z1141,Z1867,Z2920⟩,⟨⟨Z532,Z4162,Z532,Z532⟩,Z1277,Z2067,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z681,Z1428,(R Z2270 u112 112),Z3617⟩,⟨(R Z966 u81 81),Z1618,Z2691,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),Z1630,(R Z2697 u114 114)⟩,⟨⟨(R Z322 u15 15),Z4034,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1156,Z1882,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u79 Z545 79),(R Z1286 u81 81),Z2080,Z3318⟩,⟨Z699,Z1436,(R Z2297 u61 61),Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u119 Z2738 119)⟩,⟨⟨Z356,Z4060,Z356,Z356⟩,Z1190,(R u98 Z1932 98),(R u126 Z2992 126)⟩,⟨Z584,(R u82 Z1328 82),(R u34 Z2131 34),Z3399⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R Z1471 u61 61),(R u126 Z2374 126),Z3719⟩⟩,⟨⟨⟨Z194,Z3916,Z194,Z194⟩,Z1069,(R Z1793 u97 97),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1224,(R Z1979 u55 55),(R Z3093 u59 59)⟩,⟨Z614,(R Z1388 u95 95),(R Z2193 u59 59),Z3517⟩,⟨Z815,Z1506,Z2604,Z3786⟩⟩,⟨⟨⟨Z244,Z3955,Z244,Z244⟩,(R u82 Z1109 82),(R u98 Z1836 98),(R Z2881 u55 55)⟩,⟨⟨(R Z507 u66 66),(R (R Z4136 u48 48) u112 112),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1251,Z2040,(R u126 Z3222 126)⟩,⟨Z654,Z1407,Z2233,Z3589⟩,⟨(R Z940 u17 17),(R u126 Z1545 126),Z2653,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3858,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z1644,Z2707⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,(R u119 Z1162 119),Z1893,Z2958⟩,⟨(R u79 Z550 79),(R u18 Z1293 18),Z2096,Z3327⟩,⟨Z709,Z1440,Z2307,Z3651⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,Z1032,Z1764,Z2756⟩,⟨⟨Z377,Z4067,Z377,Z377⟩,Z1199,(R u98 Z1943 98),(R u126 Z2998 126)⟩,⟨Z590,Z1337,(R u98 Z2151 98),Z3446⟩,⟨Z777,Z1481,(R u63 Z2396 63),Z3725⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3928,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1074 u81 81),Z1799,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,(R u119 Z1987 119),Z3111⟩,⟨Z624,(R (R Z1392 u95 95) u123 123),Z2200,Z3539⟩,⟨(R u82 Z906 82),Z1528,(R (R Z2619 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,(R u82 Z1119 82),(R u98 Z1840 98),(R u119 Z2888 119)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,Z1262,Z2053,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R u79 Z659 79),Z1414,Z2252,Z3595⟩,⟨Z951,(R u63 Z1560 63),(R Z2671 u50 50),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),(R (R Z1654 u95 95) u128 128),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u79 Z340 79),Z4046,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u119 Z1171 119),(R Z1901 u97 97),(R Z2962 u123 123)⟩,⟨(R u79 Z556 79),(R u18 Z1303 18),Z2109,Z3335⟩,⟨Z721,Z1444,(R (R Z2323 u111 111) u125 125),Z3680⟩⟩,⟨⟨⟨Z173,Z3906,Z173,Z173⟩,Z1043,(R Z1769 u33 33),(R u126 Z2781 126)⟩,⟨⟨Z403,Z4073,Z403,Z403⟩,Z1211,(R u98 Z1950 98),Z3071⟩,⟨Z598,(R Z1363 u59 59),(R u98 Z2158 98),Z3469⟩,⟨Z794,(R (R Z1496 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3935,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),(R u34 Z1811 34),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1234,(R u119 Z2003 119),(R (R Z3118 u123 123) u128 128)⟩,⟨Z638,Z1397,(R (R Z2219 u111 111) u123 123),Z3553⟩,⟨Z917,Z1534,(R u119 Z2626 119),Z3800⟩⟩,⟨⟨⟨Z300,Z4023,Z300,Z300⟩,Z1129,Z1854,Z2898⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,Z1268,(R Z2063 u112 112),(R u63 Z3235 63)⟩,⟨Z669,Z1425,Z2259,Z3614⟩,⟨Z961,(R u63 Z1571 63),Z2682,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2729 119)⟩,⟨⟨(R u79 Z346 79),Z4053,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1184,(R u34 Z1906 34),Z2968⟩,⟨Z568,(R u82 Z1319 82),(R Z2115 u97 97),Z3382⟩,⟨(R u79 Z755 79),Z1452,Z2329,Z3686⟩⟩,⟨⟨⟨Z187,Z3912,Z187,Z187⟩,Z1057,Z1789,(R u126 Z2793 126)⟩,⟨⟨(R u1 Z408 1),Z4077,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,Z1969,Z3086⟩,⟨Z610,Z1369,Z2174,Z3493⟩,⟨(R u79 Z806 79),Z1500,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3945,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1095 18),(R u98 Z1826 98),Z2859⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,Z1242,Z2017,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u79 Z647 79),Z1401,Z2226,Z3575⟩,⟨Z934,(R u126 Z1539 126),(R u119 Z2639 119),Z3806⟩⟩,⟨⟨⟨Z307,Z4029,Z307,Z307⟩,(R Z1151 u55 55),Z1868,Z2922⟩,⟨⟨(R u79 Z539 79),Z4163,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1280,Z2070,(R u63 Z3269 63)⟩,⟨Z692,Z1429,(R Z2271 u112 112),Z3619⟩,⟨(R Z967 u81 81),Z1620,Z2692,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z1631,(R Z2699 u114 114)⟩,⟨⟨(R u79 Z328 79),Z4035,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1158,Z1886,(R (R Z2938 u59 59) u61 61)⟩,⟨Z546,(R Z1287 u81 81),Z2083,Z3319⟩,⟨Z700,Z1437,(R Z2299 u61 61),Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,Z1746,(R u119 Z2739 119)⟩,⟨⟨Z360,Z4061,Z360,Z360⟩,Z1191,(R u98 Z1936 98),Z2994⟩,⟨Z585,(R u82 Z1329 82),(R u34 Z2134 34),Z3434⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z1473 u61 61),(R u126 Z2375 126),Z3721⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3923,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1070 u81 81),(R Z1794 u97 97),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u1 Z423 1),Z4109,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1225,(R Z1982 u55 55),(R Z3094 u59 59)⟩,⟨Z615,(R (R Z1389 u95 95) u123 123),(R Z2195 u59 59),Z3524⟩,⟨Z820,Z1508,Z2610,Z3787⟩⟩,⟨⟨⟨Z249,Z3956,Z249,Z249⟩,(R u82 Z1113 82),(R u98 Z1837 98),(R Z2883 u55 55)⟩,⟨⟨(R Z509 u66 66),(R (R Z4137 u48 48) u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1254,Z2041,(R u126 Z3223 126)⟩,⟨(R u79 Z656 79),Z1410,Z2239,Z3591⟩,⟨(R Z941 u17 17),(R u126 Z1546 126),Z2654,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z986 18),Z1646,Z2710⟩,⟨⟨Z333,(R (R Z4041 u48 48) u112 112),Z333,Z333⟩,(R u119 Z1165 119),Z1894,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u79 Z551 79),(R u18 Z1297 18),Z2102,Z3328⟩,⟨Z713,Z1441,Z2309,Z3652⟩⟩,⟨⟨⟨Z146,Z3901,Z146,Z146⟩,Z1037,Z1765,Z2757⟩,⟨⟨Z378,Z4068,Z378,Z378⟩,Z1200,(R u98 Z1944 98),(R u126 Z3003 126)⟩,⟨Z591,Z1341,(R u98 Z2152 98),Z3451⟩,⟨Z788,Z1490,(R u63 Z2399 63),Z3733⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3929,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1075 u81 81),(R u34 Z1800 34),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1229,(R u119 Z1994 119),Z3112⟩,⟨Z626,(R (R Z1393 u95 95) u123 123),Z2205,Z3540⟩,⟨(R u82 Z907 82),Z1529,(R (R Z2620 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4018,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1120 82),(R u98 Z1841 98),(R u119 Z2889 119)⟩,⟨⟨Z515,Z4154,Z515,Z515⟩,Z1264,Z2056,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R u79 Z660 79),Z1421,Z2253,Z3596⟩,⟨Z952,(R u63 Z1562 63),(R Z2673 u50 50),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R (R Z1655 u95 95) u128 128),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u79 Z341 79),Z4047,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u119 Z1174 119),(R Z1903 u97 97),(R Z2963 u125 125)⟩,⟨(R u79 Z557 79),(R u18 Z1306 18),(R Z2111 u97 97),Z3337⟩,⟨Z723,Z1445,(R (R Z2325 u111 111) u125 125),Z3682⟩⟩,⟨⟨⟨Z175,Z3907,Z175,Z175⟩,(R Z1048 u17 17),Z1777,(R u126 Z2787 126)⟩,⟨⟨Z404,Z4074,Z404,Z404⟩,Z1212,Z1955,Z3082⟩,⟨Z600,(R Z1364 u59 59),(R u98 Z2160 98),Z3471⟩,⟨(R (R Z799 u15 15) u48 48),(R (R Z1497 u95 95) u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3739⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3936,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),(R u34 Z1813 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z640 u15 15),Z1398,(R (R Z2221 u111 111) u123 123),Z3559⟩,⟨Z922,(R u126 Z1535 126),(R u119 Z2627 119),Z3801⟩⟩,⟨⟨⟨Z303,Z4024,Z303,Z303⟩,Z1130,Z1855,(R Z2911 u128 128)⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,Z1273,Z2064,(R u63 Z3236 63)⟩,⟨Z671,Z1426,Z2265,Z3615⟩,⟨Z963,Z1606,Z2683,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),(R u98 Z1735 98),(R u119 Z2730 119)⟩,⟨⟨Z349,Z4055,Z349,Z349⟩,Z1185,(R u34 Z1911 34),Z2969⟩,⟨Z572,(R u82 Z1322 82),(R Z2116 u97 97),Z3384⟩,⟨(R u79 Z761 79),Z1464,(R u126 Z2361 126),Z3688⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3913,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1058,Z1790,(R u126 Z2794 126)⟩,⟨⟨(R u1 Z415 1),Z4103,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1217,Z1971,Z3088⟩,⟨Z611,Z1370,Z2179,Z3495⟩,⟨(R u79 Z808 79),Z1501,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3946,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),(R u98 Z1827 98),Z2870⟩,⟨⟨Z471,Z4129,Z471,Z471⟩,Z1245,Z2021,(R Z3123 u128 128)⟩,⟨(R u79 Z648 79),Z1402,Z2227,Z3577⟩,⟨Z935,Z1540,(R Z2644 u123 123),Z3808⟩⟩,⟨⟨⟨Z310,Z4030,Z310,Z310⟩,(R Z1153 u55 55),Z1872,Z2932⟩,⟨Z541,(R Z1282 u81 81),Z2074,(R u63 Z3271 63)⟩,⟨Z694,Z1430,(R Z2275 u112 112),Z3620⟩,⟨(R Z969 u81 81),Z1623,Z2693,Z3840⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
