import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s1876070 : Store4 := (node (node (node (node (node (lf 90119) (lf 133602945163411) (lf 5973385299) (lf 136905573990584)) (node (lf 927820697673220230) (lf 9150418326558640242840) (lf 120410617757850) (lf 3359031)) (node (lf 50031738707987) (lf 1745101) (lf 66527500754985) (lf 3162467)) (node (lf 7046766601) (lf 6241755211) (lf 62129722695729) (lf 105563317338136))) (node (node (lf 11208417415) (lf 12148170901) (lf 14832803989) (lf 139104060407996)) (node (lf 12013756563) (lf 102816283967642) (lf 121510733455517) (lf 3260741)) (node (lf 8043618171440365453450) (lf 127008023109831) (lf 1925227) (lf 3244397)) (node (lf 102815948431499) (lf 12322848423588720623630) (lf 64329148424243) (lf 1785946))) (node (node (lf 5033287691) (lf 11437260579666835849238) (lf 1777753) (lf 3187075)) (node (lf 47832447000599) (lf 139101174472891) (lf 6241853521) (lf 3408207)) (node (lf 1286289) (lf 13490512009) (lf 68727060930667) (lf 3342709)) (node (lf 12685025453) (lf 7583965257) (lf 68727329415253) (lf 131954281152576))) (node (node (lf 95117487743115) (lf 66524816023577) (lf 1117012018828214424) (lf 3178789)) (node (lf 48929945346069) (lf 1432179870104240182) (lf 1892455) (lf 3539287)) (node (lf 56628540153895) (lf 12175256455500821782538) (lf 130307900154029) (lf 3408255)) (node (lf 132503030800529) (lf 63227757748243) (lf 1135041812513849524) (lf 132503030800529)))) (node (node (node (lf 1204363) (lf 1089973376486105234) (lf 7852466261) (lf 68727329366109)) (node (lf 10035389090457605750792) (lf 34638710399003) (lf 8389369947) (lf 3440955)) (node (lf 14698127515) (lf 56630151028807) (lf 13282196222757367775272) (lf 3408231)) (node (lf 15637749927) (lf 7315496973) (lf 13577380161132188991536) (lf 1277980))) (node (node (lf 1122313) (lf 16443187381) (lf 12617996333166656897094) (lf 210015311609918)) (node (lf 15944596496403) (lf 33539064504349) (lf 139103053717661) (lf 3211591)) (node (lf 10478164998020038606868) (lf 963883583378350214) (lf 1630362445917470762) (lf 3441009)) (node (lf 128654404575370) (lf 113813078204559) (lf 1666395090623021106) (lf 1982578))) (node (node (lf 9597722763) (lf 101167352135846) (lf 5973401625) (lf 3326211)) (node (lf 12282175639) (lf 139100906021021) (lf 1585337443887579216) (lf 3539279)) (node (lf 1581201) (lf 14564270217) (lf 68726792478765) (lf 3424633)) (node (lf 8707709976289488486540) (lf 132505178595529) (lf 13724918087124272185396) (lf 131955220676686))) (node (node (lf 918828891648401546) (lf 136901614297269) (lf 51133398212635) (lf 3309861)) (node (lf 10330573028832560971784) (lf 11806492703664705568816) (lf 1612345848116297798) (lf 3473755)) (node (lf 127005875314855) (lf 120410282221707) (lf 1080994218401956012) (lf 3539327)) (node (lf 63225610018867) (lf 12470512453668838203410) (lf 66528306077753) (lf 63225610018867)))) (node (node (node (lf 1543626759) (lf 4094107701) (lf 14564368595) (lf 14020102025498287898684)) (node (lf 3422773267) (lf 11584834534455803985946) (lf 68725718605853) (lf 3375425)) (node (lf 120409073885339) (lf 56630151012359) (lf 128108608430249) (lf 3211625)) (node (lf 12416524425) (lf 15906480331) (lf 16175177905) (lf 119857237147676))) (node (node (lf 110510650499207) (lf 1499191) (lf 119311441748167) (lf 8658067521)) (node (lf 954862087250813074) (lf 35738221912093) (lf 1135028616763637916) (lf 3457353)) (node (lf 14832607389) (lf 7047028807) (lf 15906726091) (lf 3359091)) (node (lf 7315234859) (lf 1712209) (lf 134156727894226) (lf 128655075131446))) (node (node (lf 13624270987) (lf 1515577) (lf 8120901705) (lf 3514795)) (node (lf 12282159251) (lf 139100905971869) (lf 63229100089443) (lf 3342675)) (node (lf 12953264273) (lf 50033081294923) (lf 68726792233005) (lf 3219847)) (node (lf 62125695639569) (lf 1728595) (lf 136905641320661) (lf 138553095848026))) (node (node (lf 1215980696489771014) (lf 101717107875993) (lf 12765570287405265141786) (lf 3309863)) (node (lf 119309428007049) (lf 12953526449) (lf 15504007335) (lf 3318163)) (node (lf 1384489) (lf 129207314768011) (lf 1974503) (lf 102264245534736)) (node (lf 63225878437907) (lf 133605361377491) (lf 13872528070710125068344) (lf 63225878437907)))) (node (node (node (lf 11208302727) (lf 7852171285) (lf 14832836821) (lf 139104127525053)) (node (lf 12013707411) (lf 102816351084699) (lf 6241755165) (lf 3547567)) (node (lf 14698111115) (lf 118211393167559) (lf 1117024664621465800) (lf 3391851)) (node (lf 1400875) (lf 8707854109071898132620) (lf 132507057856689) (lf 1523770))) (node (node (lf 900812294652559497) (lf 34638307581975) (lf 118761685926086) (lf 1056881)) (node (lf 30238247673875) (lf 68723570745373) (lf 778319) (lf 3342667)) (node (lf 1269903) (lf 99135754527527676485877768) (lf 15772442827) (lf 3506547)) (node (lf 11879686315) (lf 7583965263) (lf 2007157) (lf 113262583201856))) (node (node (lf 7453250302387237781643) (lf 66524279136281) (lf 136903762043081) (lf 3522833)) (node (lf 14429642887) (lf 9298023808193998979228) (lf 133606435250403) (lf 3408215)) (node (lf 1482921) (lf 58829979639883) (lf 132507057873101) (lf 3441021)) (node (lf 132504104607917) (lf 63228026200147) (lf 139104933028053) (lf 132504104607917))) (node (node (lf 113809185431687) (lf 136901614280857) (lf 120410684874907) (lf 3211569)) (node (lf 50029725442067) (lf 696397) (lf 66528037642343) (lf 3473761)) (node (lf 7046766631) (lf 1053962173263995018) (lf 1892559) (lf 119856431841296)) (node (lf 133602945179827) (lf 981902380739747986) (lf 136905641107641) (lf 133602945179827))))) (node (node (node (node (lf 141838208024582) (lf 133603213598867) (lf 6241820755) (lf 136904768684216)) (node (lf 1187857) (lf 9150449853405299277976) (lf 1810525) (lf 3424567)) (node (lf 10404224881745549475850) (lf 14228750536) (lf 66528037642313) (lf 3309923)) (node (lf 11879653543) (lf 7315497035) (lf 62129722499121) (lf 117657945423896))) (node (node (lf 13355901063) (lf 16443154611) (lf 16443416725) (lf 1056863)) (node (lf 14161240211) (lf 1548349) (lf 139103053766861) (lf 3293509)) (node (lf 1286173) (lf 118211393151111) (lf 59930565173323) (lf 3285391)) (node (lf 129205167038635) (lf 12322848423588720590862) (lf 1666395641519816786) (lf 1884262))) (node (node (lf 2885902347) (lf 101717107957927) (lf 5973401685) (lf 3195139)) (node (lf 47832446984211) (lf 139100906021045) (lf 12987084340327049003088) (lf 3440975)) (node (lf 1581213) (lf 14564335817) (lf 62129722712141) (lf 3252619)) (node (lf 15906250925) (lf 7583965201) (lf 68727329415221) (lf 133053792796736))) (node (node (lf 95118293049483) (lf 66524279021593) (lf 1794139) (lf 3195173)) (node (lf 10330573011789929414664) (lf 1581121) (lf 57731273482311) (lf 3359067)) (node (lf 56628540137479) (lf 12175328519691929477130) (lf 139104396091597) (lf 3441023)) (node (lf 132504104607889) (lf 63228026183699) (lf 1135043461982617780) (lf 132504104607889)))) (node (node (node (lf 9799024774) (lf 1482805) (lf 7852499029) (lf 14020102025498824900700)) (node (lf 10035389090457605734408) (lf 33539064487979) (lf 6241869853) (lf 3522875)) (node (lf 120407060603027) (lf 56630687899719) (lf 13282196226605859799080) (lf 3424615)) (node (lf 12416589993) (lf 100344827939109294114947084) (lf 13577380161132188794928) (lf 105563585773596))) (node (node (lf 13745036271623) (lf 12685058197) (lf 12617996333166656897046) (lf 8658067577)) (node (lf 29139004497941) (lf 33539064438813) (lf 139103053652125) (lf 3293511)) (node (lf 10478164998020038606860) (lf 1035941177416278150) (lf 1630362445917274154) (lf 3457393)) (node (lf 1417261) (lf 13893197967) (lf 134706483716275) (lf 2031736))) (node (node (lf 13624254603) (lf 101167352135830) (lf 48934106505241) (lf 3350935)) (node (lf 14429659287) (lf 139101174472885) (lf 1585337443887546448) (lf 3162451)) (node (lf 10537345169) (lf 15638012041) (lf 59930564993069) (lf 3449251)) (node (lf 1450033) (lf 114912858284177) (lf 13724936101522781667380) (lf 119861129461846))) (node (node (lf 1171471) (lf 106115288719529) (lf 12765570287955625001034) (lf 3326245)) (node (lf 12416393367) (lf 11806492703664571351088) (lf 1612345848116297766) (lf 3490139)) (node (lf 127005875298439) (lf 129206375243915) (lf 1135037413930401964) (lf 83572547584016)) (node (lf 63225878454323) (lf 120410953392339) (lf 66527500640313) (lf 63225878454323)))) (node (node (node (lf 2617368583) (lf 3825639445) (lf 14832804051) (lf 139104664527069)) (node (lf 5570256915) (lf 11584825526706189451290) (lf 8389369941) (lf 3408193)) (node (lf 12550627475) (lf 56630687883271) (lf 136905372803273) (lf 3309929)) (node (lf 15637881001) (lf 14832771277) (lf 16175145169) (lf 128653330300956))) (node (node (lf 110511187370119) (lf 34638441930803) (lf 119311441748119) (lf 8658034801)) (node (lf 954862087519248530) (lf 68723839311917) (lf 1135028616360984732) (lf 3162443)) (node (lf 121508719730837) (lf 4899528713) (lf 15906726059) (lf 3391859)) (node (lf 4094042157) (lf 5436465229) (lf 134156727894194) (lf 113262180548666))) (node (node (lf 11476885643) (lf 35737953558553) (lf 8120901657) (lf 3547567)) (node (lf 14429642899) (lf 139100905906333) (lf 194620672491619) (lf 3391829)) (node (lf 105563586494608) (lf 58829174317131) (lf 13429788191944845393964) (lf 3375485)) (node (lf 62126769446929) (lf 50033618231379) (lf 136905641320629) (lf 133056611369066))) (node (node (lf 9731956875) (lf 136901614297257) (lf 121510733439179) (lf 3162411)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 15503777959) (lf 3375457)) (node (lf 3288670247) (lf 1053962173398221003) (lf 1974479) (lf 105562780467216)) (node (lf 11289668611578937106450) (lf 120410953375891) (lf 13872528070709319761976) (lf 11289668611578937106450)))) (node (node (node (lf 10134610055) (lf 93091568025198314593337364) (lf 16443449557) (lf 139104597410012)) (node (lf 10403111059) (lf 103366643826858) (lf 8389369885) (lf 3178821)) (node (lf 14698373275) (lf 113812943986823) (lf 1080992019110232232) (lf 3457387)) (node (lf 58827831861259) (lf 1695823) (lf 1085497268139327664) (lf 1572928))) (node (node (lf 1138699) (lf 11437260579666835947558) (lf 118761685926038) (lf 8657969217)) (node (lf 47830433718291) (lf 106115557187765) (lf 6376087639) (lf 3391821)) (node (lf 1237135) (lf 14027399367) (lf 15772442795) (lf 3539315)) (node (lf 12684992683) (lf 5436465169) (lf 68727597867123) (lf 117660629778496))) (node (node (lf 15944059559947) (lf 66524816023605) (lf 119311441666201) (lf 3522841)) (node (lf 14429905047) (lf 4362592315) (lf 15705358563) (lf 3424599)) (node (lf 1482925) (lf 50033081278475) (lf 132507057873069) (lf 3506557)) (node (lf 132503030833297) (lf 63227623530515) (lf 139104933028021) (lf 132503030833297))) (node (node (lf 13892722831) (lf 136902151184553) (lf 120960977617098) (lf 3162419)) (node (lf 32437539397643) (lf 178126521466952) (lf 62129454243913) (lf 3490145)) (node (lf 3825606697) (lf 1053962173398212746) (lf 131957100691662) (lf 131951059927056)) (node (lf 133603213615283) (lf 1089988771796639890) (lf 136904835801273) (lf 133603213615283))))) (node (node (node (node (lf 1138823) (lf 837769598330101906) (lf 7852433491) (lf 1121530463204868280)) (node (lf 26939175854089) (lf 1531963) (lf 6241869909) (lf 3522871)) (node (lf 10537361547) (lf 1630279) (lf 66528037642281) (lf 3342691)) (node (lf 12416524455) (lf 6241787981) (lf 62129454063665) (lf 119856968712216))) (node (node (lf 13356032135) (lf 12685090997) (lf 1761367) (lf 1056831)) (node (lf 14161436819) (lf 35738222026781) (lf 121510733389981) (lf 3342661)) (node (lf 10478020865789331144716) (lf 127008023044231) (lf 59930565173291) (lf 3375473)) (node (lf 129205167022219) (lf 12322848423038629232654) (lf 1666395641519816754) (lf 1917034))) (node (node (lf 5033385995) (lf 101717107957911) (lf 5973401673) (lf 3227907)) (node (lf 100615582834835) (lf 103916399599773) (lf 1585318752055656528) (lf 3457359)) (node (lf 1253521) (lf 15638077641) (lf 62129722712109) (lf 3375481)) (node (lf 12684992653) (lf 132505178595533) (lf 68727597867093) (lf 138551351017536))) (node (node (lf 774704907479523466) (lf 106115288719541) (lf 51133398278219) (lf 3227941)) (node (lf 10330573028832560988180) (lf 11806492703664705601592) (lf 57731273482279) (lf 3391835)) (node (lf 1324087979945549830) (lf 120410416455883) (lf 139104396091565) (lf 3473791)) (node (lf 1080961228892078224) (lf 12470404365078758055954) (lf 2039929) (lf 1080961228892078224)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 7852433429) (lf 14020102025498824900668)) (node (lf 7674638247921714299016) (lf 32439015923739) (lf 68725718605909) (lf 3162431)) (node (lf 102814874558603) (lf 56630687948871) (lf 136905372803303) (lf 3457383)) (node (lf 11879653513) (lf 14027432139) (lf 13577380161131920359472) (lf 113260167282716))) (node (node (lf 22541666230281) (lf 16443220149) (lf 12617996333166656798742) (lf 8658067569)) (node (lf 46731190542357) (lf 68723570860061) (lf 995415378645057692) (lf 3342663)) (node (lf 10478164998020038557708) (lf 1646665) (lf 1630361895557480490) (lf 3482023)) (node (lf 3288703019) (lf 13893165199) (lf 134706483585203) (lf 2064508))) (node (node (lf 10403045515) (lf 101167352037526) (lf 66526426882073) (lf 3449251)) (node (lf 118207768879239) (lf 139101174472877) (lf 1585337443753328720) (lf 3277139)) (node (lf 12953297049) (lf 8560262142083443769480) (lf 68727060930637) (lf 3506553)) (node (lf 62126769446957) (lf 132505178595473) (lf 13724936103172250435636) (lf 126458199326806))) (node (node (lf 43431850270731) (lf 106115288719513) (lf 12765570287955625000986) (lf 3211559)) (node (lf 14563877015) (lf 12953559225) (lf 1612345848116068390) (lf 3539291)) (node (lf 126456052383911) (lf 129207314800843) (lf 1135039063399170220) (lf 85771570872336)) (node (lf 63225878470707) (lf 133605092925651) (lf 13872528070710125199448) (lf 63225878470707)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 16443416787) (lf 139104664527037)) (node (lf 5570453523) (lf 103916399648939) (lf 6241820701) (lf 3473729)) (node (lf 14698111123) (lf 12027664488512367419398) (lf 136905372803241) (lf 3342697)) (node (lf 15637749897) (lf 15906513101) (lf 16175145137) (lf 138548935098396))) (node (node (lf 110512261177481) (lf 34638441930791) (lf 119311441649815) (lf 1056889)) (node (lf 954862087519273109) (lf 68723839311901) (lf 778331) (lf 3244363)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 130307900334251) (lf 3424627)) (node (lf 7315267629) (lf 62127843434573) (lf 134156727763122) (lf 128655343566906))) (node (node (lf 13624369291) (lf 66524816023607) (lf 136903762043093) (lf 3383707)) (node (lf 118209782145171) (lf 7084401006900703232156) (lf 194621209362531) (lf 3424597)) (node (lf 160532187676712) (lf 58829979623499) (lf 13429788193594314162220) (lf 3391869)) (node (lf 11215908654132547092496) (lf 63227757764691) (lf 139104664576213) (lf 136355548954736))) (node (node (lf 113809185431691) (lf 136901614297241) (lf 121510733439131) (lf 3195179)) (node (lf 1269787) (lf 630857) (lf 1044962122311188646) (lf 3408225)) (node (lf 3825541159) (lf 981897982156300426) (lf 1925351) (lf 113259361976336)) (node (lf 11289920815357093109778) (lf 133605092909203) (lf 136905641238745) (lf 11289920815357093109778)))) (node (node (node (lf 11208351879) (lf 12416622771) (lf 14564368533) (lf 139104597409980)) (node (lf 12013723795) (lf 103366643826842) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 120409073868947) (lf 127008023060679) (lf 1117020816129196200) (lf 3506539)) (node (lf 1342104577746755594) (lf 44535523139655) (lf 1990771) (lf 1687630))) (node (node (lf 1812062219) (lf 11437260579666835947542) (lf 118761685827734) (lf 1056833)) (node (lf 30238247673863) (lf 106115557187757) (lf 6376087631) (lf 3457357)) (node (lf 10335993998) (lf 14564270279) (lf 1062978719843958954) (lf 3277173)) (node (lf 11611234445) (lf 62127843434513) (lf 66528306159701) (lf 126456722931776))) (node (node (lf 24740957921293) (lf 66524279119897) (lf 136903762043033) (lf 3244315)) (node (lf 118209782145159) (lf 4362592311) (lf 16242229475) (lf 3473751)) (node (lf 12081004712) (lf 58829174300683) (lf 139104127639757) (lf 3359103)) (node (lf 106114751733905) (lf 63228026216531) (lf 1135043461982863540) (lf 106114751733905))) (node (node (lf 13892706443) (lf 136902151184537) (lf 120960977617050) (lf 3326259)) (node (lf 50029725442059) (lf 1679561) (lf 62129454243881) (lf 3514795)) (node (lf 7046832169) (lf 1679437) (lf 1974385) (lf 1245208)) (node (lf 102816619585683) (lf 1089990970819895442) (lf 136905574121688) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 1089971177462849682) (lf 6241853525) (lf 2072701)) (node (lf 26939175837705) (lf 34638710399019) (lf 6241869901) (lf 3391803)) (node (lf 12550643867) (lf 47834058006599) (lf 13282160193960348811304) (lf 3359079)) (node (lf 11342766217) (lf 7315628109) (lf 13577380161132188991568) (lf 136349643374616))) (node (node (lf 7305658333200028598407) (lf 12416622741) (lf 48934106587207) (lf 778303)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 139103053766813) (lf 3162439)) (node (lf 10478164980977407000588) (lf 1035945575865450695) (lf 1630362445917470794) (lf 3408241)) (node (lf 128655344107691) (lf 13893198023) (lf 1666395641519685682) (lf 1966192))) (node (node (lf 5033517067) (lf 100617327796375) (lf 8120901719) (lf 3293443)) (node (lf 118207768879251) (lf 139100906021037) (lf 1585337443887579224) (lf 3490127)) (node (lf 1581209) (lf 15638143177) (lf 68726792478797) (lf 3408249)) (node (lf 15906349229) (lf 114912858316945) (lf 68727597867061) (lf 119860592590926))) (node (node (lf 918820095555379338) (lf 101717107974297) (lf 51133398278171) (lf 3260709)) (node (lf 10330573028832560988168) (lf 11806492703664705601584) (lf 57731273252903) (lf 3440987)) (node (lf 100616656707719) (lf 129207314784459) (lf 139104127393965) (lf 3506559)) (node (lf 1466419) (lf 12470512451469814947858) (lf 66528306077785) (lf 1466419)))) (node (node (node (lf 1006706695) (lf 7852171315) (lf 102762974726248130400632852) (lf 14020102025498824769596)) (node (lf 5570224147) (lf 11584834534455804051482) (lf 68725718605901) (lf 3350935)) (node (lf 120407060603019) (lf 47834057990151) (lf 136904835915945) (lf 3506535)) (node (lf 15637815465) (lf 14832738507) (lf 16175177961) (lf 117658213859356))) (node (node (lf 40133852274697) (lf 9002857885867424759956) (lf 12617996332616565440534) (lf 1056893)) (node (lf 954848893111279762) (lf 68723839311925) (lf 1135028616763703452) (lf 3424585)) (node (lf 14832345243) (lf 5973286983) (lf 15906726115) (lf 3506545)) (node (lf 4094009387) (lf 936862535504150670) (lf 133605898215603) (lf 102266795671606))) (node (node (lf 11476787339) (lf 100617260679318) (lf 8120901717) (lf 3482023)) (node (lf 118209782161559) (lf 139101174472861) (lf 1859683) (lf 3293523)) (node (lf 12953297041) (lf 1663051) (lf 68727060930605) (lf 3187075)) (node (lf 62126769446953) (lf 1080978823360086160) (lf 139104933028083) (lf 136353804124246))) (node (node (lf 43431850270727) (lf 136902151184567) (lf 12765570287955624935450) (lf 3260711)) (node (lf 14564139161) (lf 12953559217) (lf 1612345298024710182) (lf 3244381)) (node (lf 126455112851590) (lf 120410416439435) (lf 1974507) (lf 1179664)) (node (lf 63225610002451) (lf 133605361361107) (lf 13872528070710125199416) (lf 63225610002451)))) (node (node (node (lf 4765048839) (lf 7852236853) (lf 14295916693) (lf 139104664395965)) (node (lf 10403094675) (lf 103916399648923) (lf 8389369933) (lf 3522881)) (node (lf 12550627467) (lf 12027736550504451858438) (lf 136904835670185) (lf 3359083)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 132507057856721) (lf 1490998))) (node (node (lf 900812294652502150) (lf 31339772698647) (lf 118211661586583) (lf 8658034753)) (node (lf 1237015) (lf 68723570810909) (lf 778327) (lf 3293515)) (node (lf 1269911) (lf 7047028745) (lf 130307900137643) (lf 3473779)) (node (lf 7315365933) (lf 5436465225) (lf 133605831098546) (lf 136351925076026))) (node (node (lf 13624500363) (lf 31339772715033) (lf 119311441764505) (lf 3244303)) (node (lf 12282159239) (lf 9298010295745849426076) (lf 194621209395299) (lf 3359063)) (node (lf 1417385) (lf 58829040082955) (lf 139104396091627) (lf 3416479)) (node (lf 106114751766673) (lf 47834460741651) (lf 139104664576181) (lf 106114751766673))) (node (node (lf 9731956871) (lf 136902151184565) (lf 121510733373595) (lf 3309867)) (node (lf 32437539397651) (lf 696393) (lf 1908841) (lf 3440993)) (node (lf 2751782921) (lf 1053955576194228362) (lf 1925327) (lf 117657408552976)) (node (lf 102816619602099) (lf 133605361344659) (lf 136905641238713) (lf 102816619602099)))) (node (node (node (lf 13355835527) (lf 12685058227) (lf 16443482325) (lf 139104597278908)) (node (lf 14161207443) (lf 103366643761306) (lf 139103053766869) (lf 3227973)) (node (lf 120409073868939) (lf 118210990497927) (lf 1117024664621220008) (lf 3178861)) (node (lf 1342130966025822218) (lf 12322848423588720623686) (lf 64329148555347) (lf 1753174))) (node (node (lf 2885804043) (lf 11437233557518980268054) (lf 118211594469526) (lf 3162371)) (node (lf 47830433718279) (lf 106115557187741) (lf 6376054863) (lf 3359055)) (node (lf 1286297) (lf 15638012103) (lf 1941613) (lf 3309941)) (node (lf 15906218155) (lf 7583965261) (lf 66528306159669) (lf 128655746220096))) (node (node (lf 42333143965709) (lf 66524816023593) (lf 977398781112287384) (lf 3522845)) (node (lf 7896026202252887867526) (lf 4228341815) (lf 16242262243) (lf 3490135)) (node (lf 1368103) (lf 58829979607051) (lf 139104127639725) (lf 3383707)) (node (lf 132504104607913) (lf 50033618214931) (lf 1117027414004367540) (lf 132504104607913))) (node (node (lf 13892706439) (lf 136901614182553) (lf 120960977551514) (lf 3506485)) (node (lf 50031738724379) (lf 1745097) (lf 66527500755017) (lf 3539297)) (node (lf 7046897705) (lf 5436448843) (lf 62129722695761) (lf 102264782405656)) (node (lf 133603213631667) (lf 1089990970954113170) (lf 136905574121656) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6a3ebc3f10871 0x1f6e3b787d983a6 0xee43eec4b9073d 0x1f861a183028fbf) (w 0x1a5a3f1c75f0e0d 0x3d414e46978ca6 0x1f9e3a587488fcb 0x1fa63a4874b0e51)) (q (w 0x11823f5c1d305d1 0x116c18147ed8686 0x1fc616e87968fdf 0x1d243f9c74b0ded) (w 0x17c43fbc4cb0feb 0x1fee27c85ec8ff3 0x1ff632a875d0c51 0x1bca3ffc75f0e89))) (q (q (w 0x1d7c3ae48018ebe 0x201631486f31007 0x1f8c3a248078996 0x13e43fd84e91013) (w 0x1a8c37886689017 0x1c32406c2fb02aa 0x614125480f8c9e 0x200e40187449023)) (q (w 0x11ea409c7fb0c52 0x1d7c392481586da 0x1a7c3a18720902f 0x18a240cc2fb0aa6) (w 0xf0c265481b8ece 0x207e066843c903b 0x208625a84b70f95 0x1e3a411c2db0f31)))) (q (q (q (w 0x1f2c3c1848b027e 0x132c264844708a6 0x132c2f5858c8f1f 0x1a44379872505d2) (w 0x1f2e101800a8bd7 0x4f233dc74f0cf5 0x8a42f1482581b6 0xcec1a1843c904f)) (q (w 0x161c40b87069053 0x17cc3f48588902f 0x18ac2a084f91057 0x20be10e8204905b) (w 0x20c60dd81bf0c39 0x20ce3aa87570de9 0xb9a41ac6550ea5 0x1bf437d483785b6))) (q (q (w 0x20ee39686c49073 0x1a0a363c6fd0d8d 0x1d5c34946838c9a 0x1d7c371483d8eaa) (w 0x1a1a420c6f3107f 0x1d8c31446878eae 0x21161b787b89087 0x211e251836508fd)) (q (w 0x2a22bc4570fdd 0x1a023f7c1150232 0x212634886818ebe 0x1d2c36d484b8482) (w 0x213e3af86d6909b 0x1b0a428c72d0ec9 0x128c1814853909a 0x215e42786f290ab))))) (q (q (q (q (w 0x1d5c3aa4859885a 0x21760c4815c90b7 0x194632886fb0991 0x1f2a42fc69b05f5) (w 0x192c3354861822e 0x1b5c216464b82aa 0x218e2e786008cd7 0xaf417981b90535)) (q (w 0x180c2e9885c90cb 0xb0414e485d8c02 0x21a608d813c90cf 0x1e72435c07d0015) (w 0x44c005486d80fa 0x1ee2438c11710df 0x20cc266486b90d6 0x21d625b84c890e7))) (q (q (w 0x1bcc43bc75f0d7d 0x1b9243dc3a310f3 0x21f636c86e58eae 0x4cc059487f88da) (w 0x1b0a099c22b0842 0xdbc23d422b8e96 0x1e2415a87ac9103 0x221627c84ec9107)) (q (w 0x1d9a110c2210165 0x18d43ea48878dfa 0x7dc14d47d58c72 0x7f412548898576) (w 0x193c395488b818a 0x1e7c22387aa8c9f 0x1c5e3af8716911b 0x223e0ab815b0501)))) (q (q (q (w 0x1a2439ac74b0e69 0x22463af87308d13 0x11f4240838f06ed 0x5b60c2816c9127) (w 0x12ca41ec83d05c9 0x20d439848958726 0x7b415685a50c1e 0x1fd426647318c46)) (q (w 0x183c3268758906b 0x34c005464d8e92 0x89414e489781b2 0x216c3a34899843a) (w 0x226e3a7863e8e8f 0x22760aa80030cc2 0x17c244fc5bd0be1 0x1d5c39948a188a6))) (q (q (w 0x229644887449147 0x57c27748a78b4a 0x1ccc3ab87089153 0xa399c5a909de) (w 0x2a31fc6410c7e 0xbca320c0d701a2 0x1c9a455c2bd0372 0x9543c348ad90b6)) (q (w 0xb5c17948af84a6 0x22c608d847c85af 0x2282329c6530d15 0x114c41a868b84b2) (w 0x228605b813c906b 0x17ca272c4e50475 0x17ca266c4cd0fea 0x16e430d48b389f2)))))) (q (q (q (q (q (w 0x16e4151861e916b 0x13e41e1858c916f 0x215624f88549173 0x106c2ef48bb88f6) (w 0xb94424823c917b 0x168c29f88b4917f 0x230623a829e916b 0x11ec461c31910a9)) (q (w 0x231e396871a918b 0x188430d822d0bbd 0x232e25a87a09193 0xfea38cc7570e31) (w 0x9ac17948cd882a 0x234603d8152919f 0x1b2a469c41f0c41 0x235634d86cb8e9e))) (q (q (w 0x13361e184f90999 0x1aca46bc5b90be1 0xd8434d86b38e9e 0x1fc005436185f6) (w 0x189c31187ea91b3 0x236e160861e8fd7 0x22ca46ec7db0f4d 0x150430848b38c46)) (q (w 0x2386427872491bf 0x29c113841d0169 0x2d619e832a814f 0x1202113c43f0876) (w 0x15042c548e387e2 0x239e3a5870a91cb 0x10fa408c81102dd 0xc0a474c021004a)))) (q (q (q (w 0x941d748eb8832 0x1fc43548ed803a 0x1ffc35f486b8f72 0x23be069843e8fff) (w 0x17c2478c323087d 0x55c14148a5914a 0x23d61c7847c91e7 0x17f430182290bc1)) (q (w 0x23e622685f091ef 0x17f245ac8b50a4d 0x180a47dc4f70b72 0x64c28d48fd89ee) (w 0x2a47fc5fd0c02 0x240603f807d022a 0x93a481c18502dd 0x1ca42c649059022))) (q (q (w 0x19543a986108e53 0xc44d869a8cab 0xbc015869b85f6 0x39407380ad0152) (w 0x185c11685e29137 0x24260ff824e920f 0x242e3ce84bf0f3d 0x922486c1ff0541)) (q (w 0x243e0ac826502de 0x166a488c2bd053d 0x106c30d49138396 0x245e329828e922b) (w 0xb6248cc5730f39 0xc0a48dc617045a 0x12e43ce4035806a 0xca619e8328923b))))) (q (q (q (q (w 0x12be25783010961 0x11fa258c6fd0e5d 0x207a48fc4a306ce 0x107c2d8492188ae) (w 0x1802491c3ef08fa 0xba2492c5fd0326 0x1eb2424c23d1092 0x23d424049278c3e)) (q (w 0x24a60ff85b691eb 0x200e31488030be1 0x2014263492b8b76 0x11ac3728760900b) (w 0x98c073492d8c52 0xd6c34d402d805a 0x1541bb492f86a2 0xb92498c47d08f6))) (q (q (w 0x177a499c631056a 0xa7249ac2230b5a 0x18ec31449378236 0xa342d4463b8fe2) (w 0x195437149398a5a 0x1504293465588d6 0x24ee42b84ca8dc7 0xf4c34d493d885a)) (q (w 0x13f40b2493f87be 0x1ba24a0c4ef09d2 0x14b4235871b0e5a 0x16dc2e982048e37) (w 0x8b414d49438b62 0x1fdc2f949458446 0xdd23fbc4f908a6 0x20324a3c30307d6)))) (q (q (q (w 0x10fa4a4c3d503d2 0x1224237494b8642 0x11b442084c6929b 0x168c37e8738929f) (w 0x12c437d49518dd6 0x13f40e785888963 0x1a8c378866902aa 0x102410b82b305f6)) (q (w 0x1c943a9860b0c22 0x254e0ff85b2839f 0x255627d83c10b0d 0x255e2658879073d) (w 0xa7a4acc48b0f11 0x156c0ae495b8546 0x257613d815c8ab7 0x1fcc263495f8f36))) (q (q (w 0xee42c347f38db6 0x258e0d2890c92c3 0x5ba4b2c453098d 0x135c27449678306) (w 0x1b7a4b5c70312d3 0x18a2443c629110e 0x126c402496d8ec2 0x1eb4164878892df)) (q (w 0x19aa4b8c4890916 0x25c4493466b8ebe 0x122440249278912 0x249e241892692e7) (w 0x25d63aa87570ec1 0x131a352c6a505f5 0x25de3aa87570dea 0x17543d684890c16))))))) (q (q (q (q (q (q (w 0x8e421649798b72 0x1d7c38786d709de 0x25ee37d86f30dfa 0x13a431488510e19) (w 0x23fa386c7a709f2 0x156e0fd89250ab6 0x156e2ad882f0c01 0x13a2428c07d0279)) (q (w 0x14bc2d84817902e 0x10e44bfc41b12fb 0x1d7440084c29303 0x260e2e8897c9003) (w 0x261627c83b9102d 0x184236fc6fd0dbd 0x25f24bac62912ea 0x261e29f84bd12f2))) (q (q (w 0x261a4c4c1a50f95 0xcac4c08983111a 0x26063d085770f3a 0x12024c1c6530ed1) (w 0x260629889810fde 0x13e43fd87e90b0d 0x1e623f4c7a30f4e 0x18a43cd82df0582)) (q (w 0x1a124c5c7970c76 0x8c21d46858d32 0x25fe4bf898d8872 0x261c4c7c5770f39) (w 0x26464118804930f 0x156a4c3c9870f41 0x9d4300455b8ba2 0x17443be85b50ab6)))) (q (q (q (w 0x1e7c003888d0892 0x261c220898112fe 0x11ec20f897c8ab7 0xee43f4455b8ab6) (w 0x14c42ad47e98f4e 0x161c25884c28ab7 0x25fe3f8879a92fb 0xab44c0c29b0f31)) (q (w 0x77c17949878546 0x156e2ba855a9327 0x1eb24cac6390f4d 0x26542ab89978c5e) (w 0x1104301455b8ab6 0xee42c384c309ee 0x1e6c13d85770f3a 0xcac21c49998c76))) (q (q (w 0xee4264499b931a 0x1bd42bb879d133b 0x16e430587550eae 0x267e3d6862d0b62) (w 0x180a4d0c0db087d 0x14bc4cf49a384e6 0x12d42ac87a70a7e 0xc0c2ae87ad0912)) (q (w 0x18ec4af499f8ab6 0x1bf42ff8767043a 0x130c4be86fb09ee 0x257e3d388ff0882) (w 0x17fc22084f712f9 0x5ba4d2c8ff04e6 0x269e124824b0042 0x1e8240bc4f7102d))))) (q (q (q (q (w 0xe5c1c8899f08f6 0x257a2adc55b0606 0x257e3d386390b5a 0x1d8437a87271331) (w 0x182c0ae87550eae 0x1d8631c85b90ba6 0x1d84297895f0b65 0x14fc2bb879d0772)) (q (w 0x5723b0c7a70ab6 0x18e42d681f9134a 0x1bd422084c292bf 0x9cc3ab824910ba) (w 0x174c305815d0eaa 0xee44af85b30b72 0x14fc29785770f3a 0x14be3d386390ab6))) (q (q (w 0x26023aac8410991 0x1d8242ec2a3054e 0x15843d684890a5e 0x23fa297c4b50aba) (w 0x14bc1818411082a 0x1be4264452f8ab6 0xee42c3872b0e5a 0x18e425a85770f3a)) (q (w 0x14fc2ae87ad0912 0x1e9c29787ab09f2 0x2384214472b8f46 0x18e41dc830d0b0e) (w 0x1e7c4468761931e 0x13e4395830307da 0x14fc3d3852f0f56 0x12d43d1855b07a2)))) (q (q (q (w 0x24ec214452f8ade 0x205a395c3b9096e 0x9fc381860309ae 0x174c351815d0de2) (w 0x110c47f877d05f6 0x1cac22084450892 0x15dc3ce83b9061a 0xf4429f85210b3a)) (q (w 0x1e7c3d387a30ab6 0x15642b0837d07e2 0xc0c2ae87ad0c5e 0x156c29787a107de) (w 0x223427c87608e57 0x15643d3872b0f56 0xfbc3cf8303096e 0x14fc29787a107e2))) (q (q (w 0x14be3d1855b07a2 0x10aa2acc11b0f31 0x9222adc6f7109a 0x27c125472b84d6) (w 0x1a7e34f82fa8ec3 0x205e2c388ad0c15 0x14ba470c22d0539 0x9bc126452f8aea)) (q (w 0xcac01280230f36 0x7fc3cc89a1054e 0x26241b5853c9277 0xa6429e436b8016) (w 0x7c3ef813d069e 0xdac06c843f060a 0x1afc307893b1286 0x1bcc37e875f0eb6)))))) (q (q (q (q (q (w 0x16e42db852f0df6 0x16c42e787ad0912 0xdae3d385770f3a 0x1c04e832b087d) (w 0x266c22084c306d6 0x1e9c2bb879d0772 0x1eb424485b7096a 0x1dba1b5c5b10b9e)) (q (w 0x8d40a4893b9136 0x9ec2ff84f709d6 0x244415f815d0f12 0x1e640fd8861053e) (w 0x1e5c31d82df0f36 0x2dc005803b0efa 0x10fc26785ab1342 0x1bfc34c865b0e1e))) (q (q (w 0x1bec37e87670c52 0xafe25a84890986 0x1e24430c1430f35 0x16e4307898710ba) (w 0x1bf43ad82bf0b6a 0xdf424484c30df6 0x262c3d342bf896a 0x1bec37e87671342)) (q (w 0x186c30e84830986 0xcac15f87ad0b9e 0x14ec25a87a30a5e 0x1174220830306d6) (w 0x1e9c3ce83b91336 0x24ec3c442bf8aee 0x8d41ad81070292 0x13bc3ef813d0472)))) (q (q (q (w 0x225c21f8305003e 0x18ec16f879b0f32 0x8d600284b50f2e 0x242411cc9910f35) (w 0x8d406e824d04de 0x1c3c32d86bf0c52 0x1bf434c875f0ece 0x130c37d86ff0de6)) (q (w 0x23a41dc84b50912 0x9341378238846b 0x1d9c4c580dd03fe 0x120c26186fb0dfa) (w 0x173c30d85b50c3a 0xafc47482350f5a 0x12d41be87a30a5e 0xee4181836b099e))) (q (q (w 0x1df422087a70f3a 0x8d62bb899b08ba 0x8d4003832b11dd 0x173c30d42358aee) (w 0xafe48e86288473 0x1e6a1b5c2df0ab1 0x217613785599046 0x23a406e824d1212)) (q (w 0xafc1b587970fde 0x130c37d86fd0ece 0x24744cd83b90882 0x11ec24185770f3a) (w 0x8d43d088f506ce 0x266a11ac7a70606 0x17e412542bf8aee 0x23be0a3879a8ecf))))) (q (q (q (q (w 0x24fc49780c3085d 0x1c0c26b84ef02c6 0xd6c17d86a30de2 0x130c3ef84450886) (w 0x1bcc36d870b0d8a 0x1d943af874b0e5a 0xc3425b875d0ec6 0x4400146db8772)) (q (w 0x10b4323835b07be 0x1bc43ef83a30852 0x1d7c38186bf0dae 0x130c4bd86f309ae) (w 0x24ee1dc830d096e 0x11244a1c1470ef9 0x18ec314879b1276 0x14842bb879d0db6))) (q (q (w 0x1e8c3d3830306fa 0x12243cf84b70f2e 0x1d7c37988748c77 0x1e741dc86290eba) (w 0xdac23d84830aee 0x18ec3d088f506ce 0x1e7c3d38303096e 0x220c3cd463b8f2e)) (q (w 0x8d42ce863a90eb 0x262a31dc7a70c72 0x1e84410879d0db6 0x187424188550aee) (w 0x18ec3d685cf0472 0xdf4290859d0f2e 0x18e411a879f0606 0x18ee3d1852f0f4e)))) (q (q (q (w 0x135c4a0801309dd 0x1a8c37887030ce2 0xe8c222844305f6 0x1bcc38586c50986) (w 0x1d943af874b0e5a 0xc3425b875d0ec6 0x1bc44b546718772 0xc49f864709f6)) (q (w 0x10b41ad83df0022 0x1b5c3ef83a30852 0x1bf43af870f0d7e 0x12dc26186fb0de6) (w 0x146a362c3b9061a 0x1b6e30186d78312 0x1df413a80c9049a 0x1e7436284410892))) (q (q (w 0xdf4290859d0aee 0x1e7c3d187a70c72 0x51c22f475d8912 0x9bc12686d70c06) (w 0x46441186410f36 0x18a418188f50236 0x1e74338879f096e 0xd9c23d84830aee)) (q (w 0x14842ce875d0f42 0x8d43cf830306fa 0x8c43d187a70c72 0x1b143ce463b8c76) (w 0x215422085770f42 0x173c11c88ff0906 0x14842ce863b0f5a 0x1e7c181837d0f46)))))))) (q (q (q (q (q (q (q (w 0x14bc3d38639046a 0x10b442b84c2846b 0x19c635182fa8c77 0x19a427486f10612) (w 0x5ec2d88155099e 0x16342dc85c50b8e 0x1c3c39787fb0be6 0x153c37d86fd0e9a)) (q (w 0x13e4319897d0986 0xd9c23d46a38772 0x1a8c24184890f42 0x1e7448e899b0882) (w 0xc0c1be87a30aee 0x1bee11a87ab0f4e 0x223424486a3131d 0x12ec3d187ab06fa))) (q (q (w 0x8d43d383030f3e 0x2234351475d8df6 0x120c2bb879d1216 0x1d743d0836708f6) (w 0xc0c1be87a30df6 0x1bee11a87ab0f4e 0x154c3a581b50e51 0x17b43f4871f0e92)) (q (w 0x16c438085b90e9e 0x14842ce84cf09ae 0xee43d184f90c66 0x120c30d47298f4e) (w 0x16e43af86f30986 0x18cc274880b0e0e 0xee425a87a309f2 0x32c21f47498f4e)))) (q (q (q (w 0x11843948749060a 0x15dc3ce899b0882 0x1eac181837d0a5e 0x1d7637d87ad046a) (w 0x1d223b1c3671175 0x15dc3ce830d0e52 0xdf43d1852f111a 0x1d8c3cf87a10f56)) (q (w 0x1d8c3d0875d0f5a 0x8d418186fb0f5a 0x1bee0da8818846b 0x142a394c7f50bd9) (w 0x5e627484ef02f2 0x114c21d80c70ef9 0x200431440c78882 0xe8443c84c88a17))) (q (q (w 0x1d8e46a82fa8ebb 0x8d23f4c87b0995 0x115415f42358ade 0x1d7c35f87de9003) (w 0x130c36286f306a2 0x106411c87ad0912 0x23fc18683b90882 0x15bc3ce87a7132a)) (q (w 0x14bc290859d0aee 0x1e6a35fc5d10f46 0x1bf4375480b85ce 0x118c41086be8dd7) (w 0x1afe11a88010f3e 0x23fc37ec41908f5 0x1202400c56f0a72 0x260c3144819823e))))) (q (q (q (q (w 0x1afc40087a090f7 0x174611a85d10b62 0x1b1235fc8130f4d 0x1e9a400c4890a9a) (w 0x25e440088138ade 0x1e7c44685770f3a 0x1744290859d057e 0x17543d6841b0f46)) (q (w 0x1c343d148bb846a 0x1afe35f87a28e1b 0x204c3ef87ff0ff5 0x266c3cf888d061a) (w 0x11ec1a7836d0f3a 0x17443d588bb0f42 0x107c20d85b90f46 0x205448547ff846a))) (q (q (w 0x107c3ff82bf1042 0x25f215fc2350836 0x1e8424486a30a9a 0x1e9c23d83b909f2) (w 0x15dc3ce856f0a72 0x16c43d185d10f56 0x106430d87ad0882 0x8d629782bf046a)) (q (w 0x1eac44688011309 0x1e62351c79f061a 0x167435147ff85be 0x1d22351c7a30f4e) (w 0x148435187ad111a 0x15bc2d884cf0f56 0x15dc3ce879f061a 0xee426146a38f46)))) (q (q (q (w 0x1e8423d8483111a 0x1c1c3af86f30d46 0x1e7c27c830d09d2 0x14e43ce899b0f4e) (w 0x1e8c29785770ade 0x16c426785d10f56 0x247211ac235057e 0x1fc211ac2350aee)) (q (w 0xa3a15fc82303fe 0x36c3f8452f90f6 0x1a8e08d88228a73 0x1eb2115c22b0e15) (w 0x1c1e24184890c36 0x17443d586350469 0x1746186839e846b 0x8d2385c30d0fbd))) (q (q (w 0x36421e47498aea 0x200612587968ebf 0x1e5c13786a30f35 0x20409e487b86d6) (w 0x235614887989177 0x1802443c8870851 0x264110490b84de 0x88617188dc8133)) (q (w 0x241a46ec07d11b1 0x18cc3fd4907883e 0x1a2e31a868a8c67 0x20723fdc4b51299) (w 0x20843c7481d8c72 0x208631a88348f1f 0x255a41ac4b71279 0x12d44b9493b8972)))))) (q (q (q (q (q (w 0x18ee25b863a927b 0x253a4a0c63912f9 0x18d43fb494d896a 0x17ae31b85ea8fef) (w 0x13320e7c631039d 0x191c00144cd8c72 0x191e32480028c63 0xa321c6430005)) (q (w 0x19840aa40038c8a 0x192633181548c8b 0x552330c66502a9 0x19a40aa46638cce) (w 0x86e33f821a82ab 0xbea170c68d05c1 0x1a8417d46658d3a 0x199e358833885f7))) (q (q (w 0xe2a19cc6af0671 0x1aec1c546698d7a 0x19fe369840e8717 0x18a2207c6d5081d) (w 0x1d94314468d8ed2 0xe2e3ab838a8c53 0xce233fc7570cfd 0x1d2c20743398e96)) (q (w 0x199e3968666881f 0x1962334c72d0cd1 0x1a6432d46598d32 0x197e34c865e8cb7) (w 0x1a9a34cc74f0e01 0x1d3c339469d8e9e 0xb863a782e08ce7 0x190a33ac7510ce9)))) (q (q (q (w 0x1d4432446438ea2 0x19963a886648c93 0x1982001c7430005 0x1d0c34f46618e86) (w 0x19be391866e8d3f 0xbea331c7230cc5 0x1bc435542fb8e46 0x1a9e37886b68d43)) (q (w 0x18c2355c6f10d9d 0x1bc433846318de2 0x19f6347867c8ce3 0x24d2323c68f0c8d) (w 0x18d43c7468f882a 0x1ac6317893c8d5f 0x1b022e8c3590ba1 0x9bc3cb46b78dca))) (q (q (w 0x1e5a35dc2df0f36 0x5ba35ec2df01b6 0x2942d940198032 0x1b4e00e824e8d9f) (w 0x1b3e2d886cf07f1 0x24b2152c2a505c9 0x17dc17946d586b2 0x92406b89668de3)) (q (w 0x14c0d447018496 0x1c04f89048e47 0xa740dd81a88e5b 0x2405187438542) (w 0x1d3e1b4847e8e97 0x8f23a8c30d1231 0x214c1d247578d0a 0x16cc20a85b68ecb))))) (q (q (q (q (w 0x1e3e43e84708ed3 0x1e9a429c5790f39 0x4040ce492d8ae2 0x1b8c46386288203) (w 0x18fa49ac7a50f4e 0x19c442f86770202 0xc3c18381b1070e 0x14b42358471007e)) (q (w 0x1bac1d0839f0a4e 0x18a440d883b118e 0x71c2b4410186b2 0xa7249ec61f0cef) (w 0x5ac126494f820e 0x257e02781a892af 0x1b424b5c35910a5 0xf442da49738c8e))) (q (q (w 0x25d24bdc1e712f3 0x25d63d287a70a82 0x80610080d10495 0x18824bec5410f4d) (w 0x4243c449818582 0x26161e8847c9307 0xe8a4c3c325087d 0x24ba4c4c06f0622)) (q (w 0x1adc235498b87c6 0x26462ba87a48d6f 0x19562a083590ca9 0x1e624aec27712b9) (w 0x208c35d46bd8d7a 0x1a5c17546bb8f32 0x266620a861e932b 0x10aa4cfc5790f45)))) (q (q (q (w 0x14fc2c349a18182 0x19342f849a58c36 0x26a633887128c9b 0x1e8a4d5c8a30b45) (w 0x26be18689ad8ae2 0x15c44cd49b18852 0xe9e1d384389367 0x11fa4dac5750f45)) (q (w 0x26c00549b78236 0x1544dcc43b131a 0xfac4ddc47b08fa 0x26fe2b78930937b) (w 0x27062a7854d1019 0x161a4e1c1e70b49 0x176430d49c58a82 0x27262dc8600938f))) (q (q (w 0x11aa396c0a50e59 0x7c21f495192a2 0xc3c01f893e9397 0x40429687df0742) (w 0x25b438c83b906b2 0x13544c8881b0d8e 0x273617b83e68203 0x14b429381b10aa9)) (q (w 0xf9e3b183e68363 0xf442aac35908d5 0x15bc372899b0f4a 0x25c431049cf92da) (w 0xc344da49d18906 0x275600a831693a7 0x275e1dc83a10fbe 0x14fc29384d11359))))))) (q (q (q (q (q (q (w 0x27662ab87a506b2 0x141a4edc3b90a15 0x141e40185ed02fe 0x210c3f384d10b3e) (w 0x1a7c38887210362 0xd6436a83d90cca 0x1e6a0d8c96d0e32 0x191c35649dd85ca)) (q (w 0x275c1f1803d002a 0x11ac23787df0742 0x32c21d49df8772 0xc0a4f1c3d113c3) (w 0x1b52254c4a90956 0x106448a44ab93c6 0x278e0ed815c922b 0x275249cc93908e1))) (q (q (w 0x19941d0839f0d52 0x6c24f2c4510982 0x6c626183b70766 0x17aa4f3c5410c15) (w 0x5340a5879b0fb6 0x122c22987890efa 0x10e22f5c4c90996 0x11ac18289e987a2)) (q (w 0x5cc0aa49eb8fbe 0x1ff441c85ea93db 0x1eac2f5c3b91036 0x10e404f83fc93df) (w 0x204c3d249f1887a 0xeec0a2876e93e7 0x12ac4f949f58992 0x110444684530efa)))) (q (q (q (w 0x552255c7ab13de 0x183c108817f0a92 0x24ac33885ed0c16 0x1b540d883d90b76) (w 0xedc1d9856f0f4a 0x1f9c42d84ab0986 0x206c421896d1072 0x6c64f787a70f56)) (q (w 0x152609f814710e9 0x122c43ac13f0f11 0x27de3d584530efa 0x27643d649f98362) (w 0x245420a899a93b3 0x15c4464861b05fe 0x1eb42ce839b13b2 0x1e7c1ee89b093b3))) (q (q (w 0x25b436f871913b2 0x6c424484831036 0x6c64fc89ef0f4e 0x1e9a4d8c4f91369) (w 0x10f22f5c7ab0bd6 0xba43cd49b58196 0x27be0e581e313b3 0x27561d089d5073d)) (q (w 0x201240fc325103d 0x441d244ab8956 0x12aa4fcc30f085a 0x8542e549f793ee) (w 0xfb42d849fb8be6 0x27f62b885ea87db 0x17b21f6c5d507d9 0xb3c4ee49fb93f6))))) (q (q (q (q (w 0x16e42e5861f042e 0x1a3434b87ad1006 0x9840a5877c9007 0x1dbc401814f0f36) (w 0x27ec271839f0776 0xc0c19682fb0e7a 0x136c1ac852707da 0x14fc2ab85630f4a)) (q (w 0x121424384830f52 0x12243d6848b0f12 0x25b438c88430fce 0x52e3d1881b0d8e) (w 0x132c17383b11225 0x16e43cd85ed09ee 0x188438382a3059e 0x1a5c3f388390296))) (q (q (w 0x27f434688431036 0x1e2424187ab0bd6 0x12ac24487ad0916 0x1f7a0a5c9f70362) (w 0x1e8a2f5c42908ca 0xc3433887030202 0x213436385eb060e 0x121424388431036)) (q (w 0x4044d687a68203 0x6c44fb814b0f3e 0x14ac3d245eb8956 0x2352401c53f0aae) (w 0x200c31089d10546 0xe941db893f007e 0x119423389f9073e 0x213438c86c70852)))) (q (q (q (w 0x210c4b6881b0ca6 0x1e9c2f5830d0d1a 0x120c0a5879f0202 0x12ac24487ad090e) (w 0x16ca080c9f70362 0x158c498414b8bae 0x5920d8c39b0aae 0x17cc0bb800f046e)) (q (w 0x13fc19c83a309da 0x239c33782fb076e 0xacc430400f8fce 0x13fc108867102aa) (w 0x24ac2f6860d02fe 0x3c36683e90b76 0x1eb424d84970f12 0x120c3d0853f0362))) (q (q (w 0x1b1c4b6885b0fce 0x23c20183d11036 0x210c4268429085a 0xe041cf4177861a) (w 0xc044df41b1870a 0x59427742379192 0xd3c268825513f2 0x78c23d87a50f36)) (q (w 0xeec2cd876f0ade 0x10a41e887ab0762 0x5963cf830d111a 0xe7c02080110c8d) (w 0x23c0b282558746 0xc34446842d0852 0x1994352866d0f3e 0x17b40bf84f709fe)))))) (q (q (q (q (q (w 0x8dc3d685bb1256 0x3c36683e90b3a 0x100c04781770362 0x1b1c214842d07a2) (w 0x206c42688e70fce 0x1eac1cd830d1086 0x1e7c24181010f42 0x97c0aa400f911a)) (q (w 0xb9c174820b0562 0x78c0f0879b02ba 0x23c1f441658396 0x1b420bbc429085a) (w 0x10b404783e904aa 0xedc183808f8852 0x210c3f3850683c7 0x186c20a88c884bf))) (q (q (w 0x1c4412f4237846e 0x3c4d6425f8cca 0xac63b18176801f 0x1b343a4832d05f5) (w 0x1ea4214817707a2 0xc0c1f787488673 0x5960ed8164870b 0x572233c10908f9)) (q (w 0x1bbc24e44ab85a2 0xf442d8449d8d3e 0x175e41c84ca8a0f 0x3c3d383b9100d) (w 0x2541f2400f911a 0x26e21f2c5a50b46 0x11f41b8836708ae 0x43c00545eb88f6)))) (q (q (q (w 0x43e23d847f07e6 0xacc30681b505cd 0x1e6a159c25b02aa 0xeec3b782b3029e) (w 0xd8a159c49b0f12 0x19b61d1839f0082 0xacc1f284e309a2 0x19c442f86b50d96)) (q (w 0x17b428084ff0d3e 0x1a3434b892b0b76 0x216c42187e70e6a 0x125c40d86c712da) (w 0xfc423342b38926 0x138e24d87890906 0xedc1dc82b304bd 0x132c2dd8493092e))) (q (q (w 0x1e843d584e30f52 0x20e400784250202 0xc4013425f9036 0x1fbc06c8077063e) (w 0xe743b784ef02be 0xd3c23f84cb0776 0x15c43d184d10a4e 0x1e9449883eb0606)) (q (w 0x8dc29f85570ac6 0x239c00784830736 0x20e44b687191086 0x1e8412f87ad1036) (w 0x132a018c59d0202 0xc411bc7a70772 0x166a018c81b1072 0x15bc498856302ca))))) (q (q (q (q (w 0x19c439f89fb09ee 0x1eb43d08483093a 0x59424a898282cb 0xecc1dd87a70ede) (w 0xe6c1d883b70772 0xfc4241847d0f56 0x10fa0b2c7a10f52 0xe7c18282b3912e)) (q (w 0x11f41a7805502ca 0xc43d483f108f6 0x1a5c3f386c704be 0x120c34688431036) (w 0xc608087a1001e 0x24820b2c0dd130d 0xdc4181800b063a 0x207c087425f86ce))) (q (q (w 0x10943d189e5069e 0x1104229877d089e 0xfcc005431d8906 0xdc41b385eb1242) (w 0xe74066810e873b 0x1e943368305087a 0x1ad4260831d09a2 0x1df4228844f0d3e)) (q (w 0x1e84241844108a6 0xf9424d8789092e 0x210c40d87350d8e 0x125c2dd885f0d96) (w 0xc762278451084a 0xd8c3368001062d 0x1a7c4f286a90d6a 0x130422784510cca)))) (q (q (q (w 0xc14490810e8003 0xdf424c81b10f12 0x17ac1f9825f0002 0x114c3be84250a42) (w 0x1e8422087a3137a 0xc943f740018906 0xd3c23f80cb087a 0x1104212848313ca)) (q (w 0x1b1c229877d089e 0x672087c7a31036 0x169c33a815503d6 0x1aa4350803f035a) (w 0x14ac1e885e70a0a 0x161c2c583a113aa 0xdf41c383811262 0x1e9c00087a5021e))) (q (q (w 0x10941cd87a30ae2 0x210c39a84c108a2 0x206c363896d0e32 0x1eac01886290c9e) (w 0x4043d08483001e 0x16341c386fa8003 0x43e27c803f8b0e 0x6c63d585211026)) (q (w 0x32c27483050879 0x24c41e885a30bce 0x1eac4de88c90ac6 0x1e94268859d0882) (w 0xe1c1c0852684bf 0x239c12f87a0870f 0x27b212fc8430e6a 0x1e9c2c3858d0a8a))))))))) (q (q (q (q (q (q (q (q (w 0x16fc2f384eb04be 0x19c442f86cb07ca 0x6c43d284d1070e 0x1cd438c864f0002) (w 0x210c4b6862911ce 0x120c1cd831d0f5a 0x1144080800f084a 0x114c3be84c1089e)) (q (w 0x26ea000c7ab0062 0x43d441b187e2 0x3c01884410362 0x608087a10906) (w 0x2012007c64b0e29 0x15bc26d40318002 0x25dc307425f8ae2 0xf9404a8972863b))) (q (q (w 0x179c0b185a30b4a 0x1e5c27484ef0076 0x263406783050016 0x1104063843b0872) (w 0x114c3be844f088e 0xd4c2a58526812b 0x191c31f86a50c8a 0x2c0f781610076)) (q (w 0x10f406780cd0f2e 0x13a427583050622 0x168c2d485e70b7e 0x110404a83d107e6) (w 0x1df43d0844f08a2 0x15c43d184d108a6 0x25b447387350e32 0x1ea42b787a51086)))) (q (q (q (w 0x4043d58031111a 0x2541f889e0812b 0x4043d0888d0882 0x1eac01884530efa) (w 0x2562dd89e68063 0x4063c6511035 0x601887a70772 0xc6005816b049d)) (q (w 0x11fa066c1bb02b9 0x3ca080c11f06e2 0xb1c0d440998132 0xb0414f439d8542) (w 0x187c2d6829c8a03 0x156e2ad84c68a97 0x81a2f5c3250879 0x19be150829f043e))) (q (q (w 0xa7a33ac3b91025 0xfea086c1a5021a 0x10a2350c47f0146 0xf4421446ef861a) (w 0x1d2e052874a8df7 0x1d8e14e81b90e45 0x200e2ba85410f49 0x207e15e81a3053d)) (q (w 0xed61da854d0b0d 0x218617f833b13e1 0x92246ac37708fd 0xb1c0ae491383fe) (w 0x1e241e884669243 0x2014426849b0852 0x1df2233c30d1086 0x1324224849b10ea))))) (q (q (q (q (w 0xee440d88390996 0x21d63d6856f0f4e 0x128625284a10605 0x251c005831f0ebd) (w 0xfcc1b384a586e2 0x1e24084847d08fe 0x1324265849b0882 0x1e9c1dc881b1072)) (q (w 0x1d7e3d6839b0ade 0x1e9c063c3b9018d 0x251e241892b8ade 0x1d7e43a879f0ebe) (w 0x1ace33686b310bd 0x1c2c222830d0702 0x12921c0c4070772 0x11f423f891f07e6))) (q (q (w 0xc0f885a6894b 0x23fc02086b50b72 0xc7c3ef83a30cda 0x1e6421e83d1060a) (w 0x46c06c898d0932 0x1fbc084800d0f12 0x11041c0879f094a 0x1e9c1dc84c90996)) (q (w 0x1cd441d88390ade 0x1e8c42186291036 0x1e843d4839b0aea 0x13220f8c0010a42) (w 0x251c0f844a58cea 0x14220f8c7a10ebe 0x124c24b870b9352 0x1324265817d066a)))) (q (q (q (w 0x193c41c85870b16 0xbca3afc6291036 0x15043af487584de 0x13842b887a70772) (w 0x1eb43d280010bca 0x182630485268ebf 0x1b2c23f83e5069e 0x1e2442f84670212)) (q (w 0x1e8424d84930982 0x1c64421873509a2 0x119e1d983b712da 0x24cc30782511391) (w 0x25b442d87ad1106 0x247e3c4868d0d2e 0x50448f81490f35 0x119c48fc8050882))) (q (q (w 0x43d683bb0ede 0xd3c30485a288cf 0x42423e847f07a2 0x1322304c49b0f12) (w 0x1c6441c860908ce 0x210c4b6881b0e6a 0x1e843af87a309a2 0x1842233c7ad0f4a)) (q (w 0xab426486099066 0x5043c4475f8936 0xeec3b7849b1067 0x1dbc3d68001123e) (w 0x119c3d4491f8776 0x158c30d446783e2 0x16941e885b91262 0xd3c45a49478b52)))))) (q (q (q (q (q (w 0x22d623e847f07a2 0x52412882a50f35 0x7b43cb80d70496 0x22d408d87ef0f32) (w 0x251c0f381410f12 0x1a3439a87190d2e 0x1e8c268884312da 0xeec3d3876f0ae2)) (q (w 0xa963d2839b0772 0x12743ed85430b15 0x127609181410286 0x23343be80eb0c01) (w 0x1a744eb84250892 0x12743c4849910be 0xcbc035813d013e 0x11fc1a787df0742))) (q (q (w 0x101c22084e108fa 0x12763d085710f4e 0x93c126821d0411 0x25ce06b816b128f) (w 0x162c0be83351019 0xaa4310853f0b0e 0x7b414782a30556 0x1e2424c89730f2e)) (q (w 0x1fbc08a81090f32 0x1e9c24e80f50236 0x132426584070ae2 0x1a1c41d864f1072) (w 0x1ea44b686291036 0xaae00087a10c0e 0x13bc21e830d0f3d 0x35c127815f004a)))) (q (q (q (w 0x12760f381ed0f2e 0x127414788b70b49 0x46c3f784410f32 0x20e445a84cb01ea) (w 0x239c39a86870e32 0x1344421896d1036 0x1ea415282ab0f46 0x7c423387a10f4a)) (q (w 0xa961dc892c83e3 0x206c41c891f0991 0x1df2233c4830557 0x166a24ec79b04fa) (w 0x180c309825113de 0x1e9c3b785130bfa 0xec41dc83bb0882 0x424184c9100a))) (q (q (w 0x1a3434b881b1072 0x1e840f8846710aa 0x116422a830283e3 0x184e06e85ea88cf) (w 0x1a3624984430985 0x1f8245bc41f11ed 0x11ea3f0c4190726 0x8940ae46a18d42)) (q (w 0x176c13f815c923f 0xfc27b85fd0c06 0x101c22484450efa 0x25de30384c90996) (w 0x1c2a4c1c27d0c05 0x42c23e470b82fa 0x13dc2fa89a48217 0x176c13485fe930f))))) (q (q (q (q (w 0xa96152850a934b 0x142e2ed82c30c3d 0xa6c14f80a1040d 0x26ee29986151353) (w 0x13dc28985870f4d 0x26fe2ba84dc937b 0x67235cc6470d71 0x168a4ebc6450ce6)) (q (w 0x27d24f2c8430e6a 0x1bcc25249e78de6 0x7c4244892a93db 0x7f4127492b8f5a) (w 0x182c47d858693df 0x1bd442d86f90c9e 0x27d611685e091f7 0x27de23683d11371))) (q (q (w 0x27e62af82d30c41 0x12ae30f89250955 0x26944fdc27302b9 0x157c2c384f70c06) (w 0x143c4d149fd8a7e 0x83427285a493ff 0x1e6c0e682e502aa 0x13dc301825104f6)) (q (w 0x162c2c387970ce2 0x5c429f89fd12aa 0xa42106c56f0f4e 0xd6c2348673033e) (w 0xc242a987df0e3e 0x180c27b803f0b0e 0xb941738251039a 0x1e6c1dc8485090e)))) (q (q (q (w 0x18843cc82a3059e 0x1e9c1dc820d13a2 0x16e42ed815d0ade 0x122c3c489f90956) (w 0x14842418487090a 0x1a4449580010c0e 0x206c36387fd0e4a 0x1a1c42187350d06)) (q (w 0x1e8c3d481f112da 0x176c0ae403f8aea 0x73637984c8833f 0xfc4f6420d8772) (w 0x5642f0403f8ffa 0x1df406087968523 0x1396139827f0957 0x205a38fc2a313b9))) (q (q (w 0x24d41dc85410b3e 0x122436a83590f4e 0x167e3d287a903e2 0xc2402185470d35) (w 0x13a429685270622 0x167c28687a309a2 0x1bac47387190ff6 0x210c4b683d907c6)) (q (w 0x1ea400086d51036 0x7c424487a506b2 0x26cc3d3404389ee 0xbfc2dc860b0a82) (w 0x1d4c3cf88f70bfa 0x1b543fe83d107ba 0x1e943d480010736 0x1eb402181f10912))))))) (q (q (q (q (q (q (w 0xb4c0ae4043807e 0x1e2431082d185a2 0x277a169c4830916 0x1b544ed83dd065e) (w 0x1f7c2c3853f05a6 0x143428787a70772 0x10c1ac800109c2 0x1b1c3fe872509ee)) (q (w 0xfc3d2881b0dd6 0x191a2cfc7a903e2 0x1e6449c819b07c6 0x121c24289d10d4a) (w 0x205e293853f0a5a 0x1e7c40b89e90da9 0xc1418683110612 0x167c3d184d109d2))) (q (q (w 0x1bac47387350e32 0x1ea440d884312da 0x7c401f87a506b2 0x1c2a2cfc4f70086) (w 0x1f7c2c585870662 0x14fc2b887a70772 0x13d247bc4e10bca 0x1f7c18282d3030a)) (q (w 0x180c47b85710f4e 0x2772169c485090e 0xa2c0f6879704de 0x180c2dc82510b4a) (w 0x14fc4e887990bfa 0x1e8c26885270a5a 0x1b1c39a871905a6 0x210c4b686910e4a)))) (q (q (q (w 0x137c3d487fd1036 0x7c401f87a506b2 0x10e2cf80010086 0xf743cf89eb1259) (w 0x206c36a86c70dd6 0xfc3d283590f52 0x1e62145c04303e2 0x16940f3828d0542)) (q (w 0x3d40cc85fd0b72 0x1cd438c846f0a5a 0x206c421896d0dd6 0x10c14587a309a2) (w 0xd643d480010b3e 0xfe0f8803f0f4a 0x2a021c3d91315 0x27e43c4428b83fa))) (q (q (w 0x8da146c4830916 0x1bcc01f84410ae2 0xf7437742378ffa 0x1bcc33a84ca85a7) (w 0xfc2cfc4410ffa 0x1ac622086b08ceb 0x2012377c1f1007e 0xfe01f88f78882)) (q (w 0xd641888309102d 0x4c40b431189a2 0xe7c1d284ef076e 0x1bbc3d6803f0622) (w 0x19d43d2835909a2 0x1bac47387350e32 0x206c421896d0d8e 0x1ea40f882370f46))))) (q (q (q (q (w 0x7c63b385b2807f 0xa6a11bc83d0c1d 0x2502188c1ff0346 0x1e2233ac3b90a82) (w 0x120c245861f05a2 0x1c1c2b1857a8ddf 0x11bc0ff87e48e0f 0xa8c153883f0f32)) (q (w 0x112426382370de6 0x9d4137877d0f36 0x17f430185b904a2 0x8de2448001007e) (w 0xbde2e482f70a11 0xe461cb839108f5 0x1c723b3c4a30471 0xe4423347e59072))) (q (q (w 0x175c397439187e2 0x1e9c1dc89870baf 0x132a397c4410a1a 0x20f613a877d0892) (w 0x2012495c1ff0539 0x1ac43d0844109c6 0xee43364939807e 0x1c0c2b786a70f4e)) (q (w 0x20ec40784e909ae 0x1e8c18684290dba 0xe141e8837d0aea 0x1e842ce85210e92) (w 0x1a9e1dc89c4870b 0x136c18686fb0b61 0x124c04746fb8f46 0x206c4ed86c70dbe)))) (q (q (q (w 0x167441dc3b9061a 0x15d43d186b10882 0x204c49c879f007e 0x125c0f1870a9283) (w 0x20ec4ed868d0b16 0x1bcc1dc85410d4e 0x1b7c36387fd0e4a 0x1a3404741e39036)) (q (w 0x201424982b08e17 0xc3438583b70766 0x1b7c0f187a7135a 0x1ff440d86f30d8e) (w 0x24e43cf89410f4a 0x16742f287ad0d62 0x1ac62208001007e 0x143c3d386ef13b5))) (q (q (w 0x42e784410a1a 0xa9249cc03f0d62 0x9ec38f49418882 0x250424186ef0c3e) (w 0x173c49c85ff04a2 0x1a4401f86b10002 0x1c1c36a46ef8ffa 0x1bbc26d85b107a2)) (q (w 0x42e7839b08ce 0x167c3d2803f0d62 0x1e7c37786fa8e0f 0x110440d86df0e0e) (w 0xfc35880010b9e 0xe443b346ef8b3e 0x46c14f439188ce 0x8f44bd842a8df7)))))) (q (q (q (q (q (w 0xb943488681109e 0x1e6c27282730f2e 0x944112895d02ba 0xa8c0e3872f0bfe) (w 0x250424182390c3e 0xe443cf85cf0882 0xfc35886ef0f42 0xf44443423d8002)) (q (w 0x1e8c26d830d0b62 0x1e841c8879f047a 0x1ac42e7859f0dde 0x8f6000803f0882) (w 0x2642152c4890549 0x1ff43d387250d4e 0x139600084f70a1a 0xf9c1db832f073d))) (q (q (w 0x151c3fd84010126 0x15d43d283590daa 0x1bac2fe85b90c16 0x1ff440d87530d8e) (w 0x8f4000803f0b3a 0xa9627282a50912 0x1e9426d85070da9 0x1e9c28989ce8a0f)) (q (w 0x8f4000839b133a 0x1ff4379879f0912 0x832152c7ad054a 0x8363d687fd0912) (w 0xe7c200832f07cd 0x62c4f143e78986 0xec41dd859b0ede 0x151c3fd809307ce)))) (q (q (q (w 0x15bc3d283590daa 0x182c29f820d0f4e 0x17f430185b90ba6 0x1d4c36386eb054a) (w 0x16743fe881b0de6 0x122411e8001007e 0x4c34d420d8f5a 0xf7c1db83b3007a)) (q (w 0x17443fd83a507a6 0x1b1c24483590daa 0x4e186881b0dd6 0x13b400984a50f49) (w 0x1e8c37988e7061a 0x13dc27287fd1086 0x17f400042a58912 0x13f44e043b3847a))) (q (q (w 0x135c3cd84e9055e 0x19c43be870304fa 0x153434684450892 0x15bc3d383b913b6) (w 0x8f4000859d0c06 0x183c42188e70de6 0x15d43d1830d0a42 0xecc2dc860b007e)) (q (w 0x12243fe8753054a 0x16dc0f3823a87a7 0x15c43d184db0026 0x180c11b82510f2e) (w 0x1b542a083d10f4e 0x182c1e987a506b2 0x1d4c34183b30b72 0x401f87fd1086))))) (q (q (q (q (w 0x8341528489047a 0xabc17240138f5a 0x1e6c3cb81610c96 0x1a943be827d04ea) (w 0x110c224837d0356 0x10a4181815d088a 0x9441e883ef043a 0x430085b10b66)) (q (w 0x4c3d087ad047a 0x20ea106c30d007e 0x1e942ba87a30702 0x1c943d6859d0d4e) (w 0x1e7c40d86c70ffa 0x1e8415584830362 0x13dc11e803f0026 0x1df42a4860c846f))) (q (q (w 0x23c1cf84490a46 0x1e9424987530b3a 0x8343d685b909d2 0x136c27b830d09da) (w 0x1e8c42188e70ade 0x6c43cf85150a1a 0x1b1c36f82ab0906 0x1e843fe86911036)) (q (w 0x144c01f823d0026 0x83600082370f4e 0x8341db84c10561 0x1e9c28687a3061a) (w 0x206c36f859d046e 0x1e7c3d684970926 0x415584830362 0x8f401f80130f42)))) (q (q (q (w 0x1ad4222869e841b 0x14844e9866d0672 0xabc32542378b3a 0x9f4306879b0366) (w 0x1df42fe86030b72 0x162c22486a502fa 0x1a9c2a081e3066a 0x17941dc82370f4a)) (q (w 0x1ff43a987250b3a 0x124c40d86df0d8e 0x6c43cf87ad092e 0x1e8400082ab0906) (w 0x83411e803f0026 0x16744d7870a83c7 0x90406181f4846f 0xabc32581730476))) (q (q (w 0x6ac17482e5054e 0x9fc13e815d0f36 0x1124352877d0cfa 0x20f43cb8237088a) (w 0x1ff437986910b3a 0x17f42e988430d06 0x78c3d3860304a2 0x120c0d8879f041a)) (q (w 0x1b7c3d68493092e 0x1e84155881b0d8e 0xfc0098001047a 0x1b344d781768187) (w 0x30c1db84c105f6 0x6c43cf81e30f4e 0x1b7c2418493092e 0x1eb42ce881b0556)))))))) (q (q (q (q (q (q (w 0xfc11e80130f42 0xf5c35c83628027 0x10a4020801105f2 0x213c3ef83a3011e) (w 0x130c31d86f310ee 0x159430e40418772 0x30e1128920811f 0x31c3d3850d0a0d)) (q (w 0xfc11e85cf0bfa 0x8e20bbc0010026 0xfbc42a83030ac6 0x78c0bb87a083c7) (w 0x144c2b784db0b62 0x17f406387a70a1a 0xfc11e80130b9e 0x71c48f40c78002))) (q (q (w 0x31c24182390c3e 0x4c2e789250c02 0x6000803f047a 0x269a009c2bd05e5) (w 0x50c3c4403f83fe 0x5de07f8832818f 0x146a0f1c001131d 0x16e42ff41f5831e)) (q (w 0x8de0238360841b 0x8ee30585290b82 0x17042e181731019 0x25542c3837f035e) (w 0x13ac294860b0b12 0x25d42688541126a 0x15cc3d287a30f4e 0x239c38c85770af2)))) (q (q (q (w 0x210c4b687250ea6 0x1ea4000879d0ffa 0x1e920d7c7ad09ee 0x182c2bb857312fa) (w 0x43ce87fd0ea6 0x6bc2fe85b90f5a 0xbfc2ec88fe835f 0x9060b18796847b)) (q (w 0x1e6c1af826f0c8e 0x16142bf82e90a4e 0xf641f186a50992 0x16e430185a304a2) (w 0x23fc27b84fb06fa 0xc6427484ef0606 0x134411e89f1060a 0x15cc3d287a30f4e))) (q (q (w 0x1cd438c85770af2 0x25b434886f311ce 0x43ce87fd1086 0x23dc0d787a908c6) (w 0x1e403a800a835f 0x1454286816e80eb 0x13dc18984e880f3 0x16e404885fd0c7e)) (q (w 0x24626885a30b52 0x168c2d4820f0b99 0xa962ec830284ff 0x1e8c1aa809110bd) (w 0x1142bb85790f4a 0x239c39a846b08da 0x210c22284430dd6 0x43ce88051036))))) (q (q (q (q (w 0x2762022c7a907ba 0x1872048c25104fa 0x1143cf42a78abe 0x2682022c8f7035e) (w 0x442941af8892 0x24d42a0823a8557 0x1c643fe87530002 0x8ee3d387a512da)) (q (w 0x1d41d7836f112d 0xc1421c843d07e6 0x1e7c000879d09d2 0x10e2157c84311ce) (w 0xd3c2d183d1118a 0x15fc2fe85270b72 0x8ec3d682af09ee 0xefc1e083c30ede))) (q (q (w 0x13241d885730f4e 0x25b437987350e32 0x1e9426887fd1086 0x43ce879f0aee) (w 0xc0a157c7a90f42 0x202a158c855138e 0x187413e85830546 0x14fc3488601039a)) (q (w 0x23fc1bf89bc85cb 0x25542dc823b0bfa 0x134449a85410c16 0x1e8c3fe87530e4a) (w 0x132211dc7a70f4a 0x1ec3b782fb8786 0x1bcc000879d075e 0x201219cc3050ffa)))) (q (q (q (w 0x1ff4172877d0892 0x1e5c0b0894885cb 0x168c2d281e70492 0x151417285b90bee) (w 0xce41a785270a86 0x13a4275830b02be 0x1cd447384d109ee 0x1ea44b687191086)) (q (w 0x1124174849c85cb 0x1a4426488050b0a 0x13a412887fd0de6 0xce642188e70672) (w 0x1e5a1aac4271009 0x13f42bf8949107a 0x1514196835509d2 0xd9429383030a86))) (q (q (w 0x168c2d28339069e 0xb942fe86030b72 0x1e9c11d87ad047a 0x1ff437984d10ae6) (w 0x1c64421873511ce 0xabc2bb87a512da 0x43ce87a10f46 0xec4264423b8f52)) (q (w 0xaac3fe86f30476 0x162a022c8f7008a 0x16ec307423b8962 0xb963fa84c6855f) (w 0x199400b86a90629 0xf041df85bd09d6 0x1e9c38686bf09f2 0x210c47387a30002)))))) (q (q (q (q (q (w 0x43ce84c30ae6 0x1e8c3fe86f309a2 0x26d219cc4250f56 0x1e8c268870d060a) (w 0x114c3be84410f52 0x43ce83390ae6 0x14a219cc7a90f56 0x5542a28589035a)) (q (w 0x17cc275867102ea 0xf041df85bd0b7e 0x13443d386bf09f2 0x239c3fe87450e4a) (w 0x1e8c4b687191086 0x2234261857302eb 0x1bcc000879d0672 0x1ea43d287ab0ffa))) (q (q (w 0x11602281e30556 0x6b616682cb02b9 0xbda19cc2ff0959 0x6cc32587150e82) (w 0x85c2c3858b02fa 0xd5646e813c85ef 0xd7e338873f0b91 0xd94239893d0471)) (q (w 0x10241af43618b9e 0x15dc3d2435f842e 0x18441af860a86c7 0x13f40d9866286bf) (w 0x17242c3858b0e7a 0xd7c2048217077e 0x1c943a989550c16 0x1e942a087fd12ea)))) (q (q (q (w 0x1eb415587a303c6 0x20143d380450b3a 0xd8423587a0842f 0x1dbc03a83af069e) (w 0x206c0e686eb0786 0x1e9c000879d0ffa 0x16c42d980a507a2 0x23fc26d833f068a)) (q (w 0x173c2fe81e30556 0x110402287ab042e 0x5443cd41cd900a 0xf0c1df876f039e) (w 0x15043fe87250b0e 0x11443d681e30f4a 0x1e8c27c84530efa 0x7343d388050556))) (q (q (w 0x13ac00b8314839f 0x11ac291870d042f 0x199435489e107a2 0x1e8c27c85870a86) (w 0x1bac3fe87250f4e 0x442188e71036 0xebc21b813c86bf 0x11ac03a80f5069e)) (q (w 0x27841e883f508da 0xd7c1d883c30ede 0x113c0f187a5088e 0x206c37587a708a2) (w 0x179444684530efa 0xaac000879d0882 0x1f5c46181b080eb 0xd7c03a87a086bf))))) (q (q (q (q (w 0x7342f2888d039e 0x43ce88050882 0x104422f4045808a 0x15cc02240758e92) (w 0x1cfa022c0010f3a 0x175c2c341cd8ce2 0x14a44aa8236839f 0x18a449a87190c9e)) (q (w 0x150400084d112da 0x78c4cf87a50f4e 0x125c24980010f3a 0x1eb43d480450912) (w 0x8de000879d0ae6 0x1eb424487a109c6 0xfdc085435f808a 0x20740a0876e8217))) (q (q (w 0x1bcc24d87890f4e 0x15cc3d680450ffa 0x1f6a1b0c0010f3a 0x162c4c1834d0796) (w 0x1ff42a08725137a 0xc0c3d3831b0066 0xfbc3d2800b0ae6 0x11f41b6836f06ca)) (q (w 0x43ce87ad08fe 0x2234224877d0212 0x42c1b084410982 0x1e2411b835f0f3e) (w 0x1eb4244849b0f42 0xff2019c0450906 0x5c274410b8822 0x149c40b857f09d6)))) (q (q (q (w 0x13440ba827f08ca 0x206c37587a30c0e 0x239c4b688a30e32 0xf04338873f1086) (w 0x11424384850f4e 0x1ff437984cb06c6 0x15cc000879d0066 0x1e743d087a90556)) (q (w 0x114408742378002 0x36c120410f8982 0xf44232843b102e 0xcd42fe85b90b46) (w 0x13a427787ab09ee 0x110401980450e1a 0x1c6440d86eb09a2 0x210c473896d1146))) (w 0x2418f46 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,70375053058110),(1,218254266155014),(7,198465338834984),(9,869297544769175725),(12,126455112851593),(22,84629271881429188815798289),(24,8523220018652224045194),(25,138547055804478),(26,954875282531164297),(31,8966153550553824026792),(32,174243515654635185258555304005691306008646),(33,34759974995184208725999622),(34,70375053164606),(58,8966176085046648701080),(60,1121528814004134022),(71,1139544862318100653),(72,96723252880969093626708016),(74,940873120095347694268727517276),(76,534854176828931903333271257224),(83,4401802874728299242425065558687891),(90,1035947225132884102),(97,1139514622124433576),(99,1581084),(102,103915929821352),(128,1058466873409495179),(133,1089990971155439762),(134,1058449279075721355),(135,61147084261581101485648639578528751700),(153,121508719665298),(165,1139544311555596466),(170,222104838832168),(178,1040449725516931207),(182,126456253825191),(186,39881505144705540377645486379195047998),(187,79720700403739),(188,891425031574052344718489616454),(207,1139547611365474472),(214,139101174472872),(215,12617996332616565317657),(216,1094495670428696791),(230,205064556347464),(231,38689795678274732618874960),(241,129201206968382),(248,75264598406563314047271062),(250,1080992019110232241),(256,133603012305043),(262,136904768422005),(267,7261909806448783860371940616765511),(269,129359342613637189834522644),(272,131951059542065),(275,8486470663288824971398),(277,2941263),(282,1094503917504053448),(283,8929205986769242882110),(284,1139547611231781084),(285,13023977838920902246448),(286,9335174029561080512725),(288,326709291910014753451917146627275087200318),(298,1012735900909727103666564030482),(303,1974499),(319,921139219441970303187357958226),(325,842273747645841542),(326,1139539909951594587),(328,1135041812513849513),(338,1139547611365736648),(339,1139544861915447469),(341,127002183712830),(343,114852675792889122835365948),(344,9335174027361318961352),(345,118211594469514),(351,133602675793983),(360,139100905865373),(361,846785747288966696202599587919),(363,623980117333645621126086623388),(368,1751935443647545398),(370,1697927434571841624),(379,61147084251676372282470998844354723901),(381,12987084350772543717393),(392,8966176069101918019757),(398,38690238436155800974721084),(404,977398780709625990),(412,995415378108162204),(426,113809789468818),(433,1695850),(437,120406925631543),(450,4929207425955948368635023875301455),(451,1630361895557636173),(453,126034501605920164077453324),(456,9335174031209609765079),(462,76473192018134937227182218),(467,972895731106570443),(474,111225898334040836526432333),(498,916177787583101432530488442964),(502,1139544311555875029),(519,127243722573444371188432916),(555,119311441690777),(563,136903762043084),(592,121510733349021),(596,139103053611165),(597,100065759387671),(599,138553297944732),(600,3023201),(614,36574175471424535953604625),(640,1139516821147566234),(645,1139547609687875765),(663,38689094494810157191938074),(668,118207633956927),(677,76473524199153047258488986),(682,104576031423286146071412815),(684,12886425663),(685,38689094629933541055152150),(747,1661898637552844880),(757,1040450275608019079),(772,13023977845517972111420),(777,1040450275608289415),(792,222652312666118),(793,13872496542763753201752),(799,213856219643910),(800,12282159242),(801,216055242899462),(802,213308745809960),(803,224851335921670),(804,216057524879400),(805,224853617901608),(806,316950433453554841513812787256),(807,3481969),(808,1932114615195107408),(809,3547451),(810,21270183513565901537836806884918157372),(812,3547409),(813,3547417),(815,3547421),(816,218256548134952),(819,128452205653182433972502536),(820,128452353245149422426865676),(821,15237433991633413128214),(823,8929066404872709161106),(824,222656742391880),(825,3186987),(826,309519165923820839817278324815),(827,1080994218401956029),(829,3186995),(831,126034796753829742013726740),(834,3547447),(835,3416379),(836,3039547),(837,1693419988129865753),(839,136355885244595),(843,3547457),(844,3187043),(845,3099395317538511470598),(846,3187015),(848,8929215044004330766538),(849,120406925647935),(850,224306009833544),(851,111225898334040836727963727),(853,3318099),(855,1585386929964130384),(857,55497418992198156086805039802011418694),(859,12359741918334014865482),(861,136901681422399),(862,118209983471679),(863,594280736814521855331665641534),(866,174243515654635187978638402642206576468044),(867,3514703),(869,3187027),(871,9003105606939157643476),(873,824256598411174023),(875,1080992019110232231),(877,75264487744112721684529319),(879,3514711),(881,13356005721448725102666),(882,3416411),(885,3514715),(888,9187582058722120663216),(893,120409141239978),(894,986407629701660874),(896,1035929081647349937),(902,594280736814521845436060844094),(907,3383659),(908,3416427),(909,264948790558054204299589271594),(913,128654404575387),(916,13023977843319485825112),(917,869295345343209638),(918,126457998663827),(920,2535588437305806314868764947439645),(921,34760417784597621097512998),(922,3449203),(929,1053945129088532618),(931,3121529),(932,133606435078344),(933,128657021952147),(935,990912328303329419),(936,132498064072775),(938,1562819445750726736),(939,15975159621799385645078),(942,38689094629929142471704590),(943,38690238400127003150213149),(944,950360688727310483),(945,8633923006042299834539),(946,12654889816365401161742),(948,133605831123122),(967,12654889822963007832090),(997,1094477525801844870),(1002,16644964481),(1004,105560699969553),(1005,105562780868657),(1006,1504246261309063238),(1008,14832836817),(1009,3383655),(1010,2974049),(1011,3449209),(1012,38689094611914743962189838),(1013,11806425166163170754577),(1014,1117012018828288152),(1015,14698111110),(1016,12214345791),(1017,1544805047241244760),(1019,36574175471425634928361497),(1020,38690090862203211029807160),(1021,1558314196654440474),(1022,227057741840446),(1023,12482764855),(1024,101167016362038),(1025,127001982541933),(1026,576512435524665406),(1027,576512435256164414),(1028,3088743),(1030,3099395317540793450536),(1031,3481959),(1032,8486326530505945825414),(1033,1925232),(1034,1058466873409683663),(1036,986403780672577675),(1037,235304079048766),(1038,1585329197550338065),(1039,1058452027854921882),(1040,4464634533977390506009),(1041,12482781247),(1042,118209782169742),(1043,1135043461982617785),(1044,118211527385238),(1045,316949224232551299505336025136),(1046,309521583996834513706558095408),(1047,837771247731761298),(1048,139104596893867),(1050,4722762847470978908182),(1051,11806492703664571375664),(1052,3514721),(1055,3383643),(1056,2892123),(1057,230906032537662),(1058,8080588240571584856128),(1059,1139531116141191322),(1060,316932297389274585057307525142),(1061,11843088949288445984790),(1062,3449175),(1063,3383639),(1064,113809789468811),(1065,1892430),(1066,139103053766856),(1067,2892119),(1068,13023824702788266934294),(1069,3416445),(1070,1121498574213275711),(1071,213310893555784),(1072,8929206035155875668169),(1073,1139547611231617208),(1074,869297544769192109),(1075,1139516821147631770),(1076,120409073827982),(1077,864771402401169472),(1078,9597706318),(1079,102814740201606),(1080,12550627462),(1081,1715941832947073104),(1082,1121502422705299632),(1083,3383631),(1084,2892111),(1085,1121516716154904639),(1086,2842967),(1087,12654889823513367691290),(1088,990912328639307915),(1089,138548934615101),(1090,13208413754460270542886),(1092,869297544702107818),(1093,842274297670213779),(1094,16644751449),(1095,1116994424628682904),(1096,3383667),(1097,8634062630277010899082),(1098,1135028616361025692),(1100,102816753819802),(1101,5679292589441038684265956960772106),(1102,1918659564040838266886),(1103,113643749955256794804297784),(1104,10335928343),(1105,3416435),(1106,13688060629973029552184),(1107,1697920838911410226),(1108,1612380482732572742),(1109,869297544769151147),(1110,3121521),(1111,1116976274834137143),(1112,120960977617083),(1113,113643491664804369251631160),(1114,7505387898412236316570225952514146),(1115,76171514217785310546993368),(1116,111225898316026437949587473),(1117,7600752195183987212422),(1118,1117027414004408500),(1119,316932297389292600005908381718),(1120,8154447284909110681770),(1123,3481963),(1124,9335169527061367455956),(1125,1785951),(1126,1103514963975757970),(1127,869298094457880745),(1128,932350686452187279),(1129,1139545411738575036),(1130,70730278001249820706291850),(1131,13873054995715153657912),(1132,113809252540554),(1133,1139544860908855483),(1134,13892731023),(1135,114852675792884724251983932),(1136,1103484725191131290),(1137,1094495120404332698),(1138,111225898334040836727767088),(1139,3449191),(1140,118211594215559),(1141,121510599164104),(1142,936862535503896711),(1143,1253440),(1144,968389382498336903),(1145,9150449853405299318936),(1146,120410617782426),(1148,113643749955257344492765209),(1149,7160307149515320967715207623966800),(1150,136903694680169),(1151,9187577558973267247304),(1152,120410416046223),(1153,126456253702278),(1154,1035928531555762310),(1155,136355885326525),(1156,1094477526070509718),(1157,1121530462130938039),(1158,1094477526070542490),(1159,8486371569251938353286),(1160,869297544030929050),(1161,1094477526137757862),(1162,139104060383445),(1163,15975159623998677336090),(1164,1974350),(1165,9039899997201130422428),(1166,1687647),(1169,1094498968963555482),(1170,136905573990569),(1171,134152968708187),(1172,1094498968359362743),(1173,1094478076094898330),(1174,1892464),(1175,27506161805062804009533446),(1176,8634067138824709456076),(1177,11806479192865823457309),(1179,120409141239986),(1181,4722762843622621134918),(1183,27506272503542194532073478),(1185,1581080),(1186,134702725243050),(1187,8929061901822569136274),(1189,1040449725517127830),(1190,4722780864069048614938),(1191,103366643826845),(1192,287236849347507371761057022026),(1193,1099011914909311159),(1194,13577380161132188983369),(1195,1040432681274491015),(1196,10469744731),(1197,102815746965565),(1198,136902151184556),(1199,128654404575375),(1200,13577380161132188991567),(1201,8966176068551893532811),(1202,12987084355170590228505),(1203,126455716831366),(1204,108211921663782136115421254),(1205,127000774402123),(1206,228707009282110),(1207,4722929484506019119133),(1208,103916398944347),(1209,8929264565456209068167),(1211,4103816276144145560930487844536179312575570000),(1212,134156727500883),(1215,12886392895),(1216,1139540462862344379),(1217,1121523865061171353),(1218,120960977158227),(1220,100949106390483070995275783),(1222,118761685926023),(1224,1892458),(1225,1085473625686343849),(1226,15975456864322930016304),(1227,2064513),(1228,1139531666299707580),(1229,8486475169637500305608),(1230,12987084350772543717455),(1231,1695846),(1233,1121523865061089449),(1234,1139547610493149365),(1235,1035929081647349928),(1236,8929070911221921120426),(1237,1878064824006230098),(1239,132496990265415),(1240,129200737362025),(1242,118761685827737),(1243,120960977551547),(1244,972895731106144394),(1245,626471715514145429128184512692),(1247,16242270435),(1248,37783101318056363772248104),(1249,1666430276203339874),(1252,136903694680181),(1253,968389378673074311),(1254,12470512451469747757074),(1257,129198455382087),(1258,6775131975356348764950071230414920),(1259,2140056523923073073162),(1264,118761685926041),(1266,38689906390261073732845630),(1267,15200806237854711382095),(1268,118761685827667),(1271,842273746773524627),(1273,917610),(1274,1135041812513849533),(1275,7018248577945931167462105266479130),(1277,1121498024323219628),(1279,1121523315305275561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1876070,get4 s1876070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1876070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac27c89e904fd 0x1a7439f8315002e 0xc14197885f0ce2 0xcc30387a70482) (w 0x1e7c0228485090e 0x228c26884410002 0x1e8c42188e712da 0x78c3d285790ae6)) (q (w 0x1ea4000879d046e 0x5dc3ed42418f42 0x1a44375883708e2 0x5de3cd87fd1036) (w 0x1ce218ac7290995 0x1c944bb431b8dbe 0x15cc3d387fd0de6 0x43ce8521051a))) (q (q (w 0x9fa146c0450066 0x1e94268896d1146 0x1cfc15587a3051a 0x111c44684450ce2) (w 0xf7411b84410982 0x121c2428241084a 0xcc30380450f42 0x66c3cc42378f52)) (q (w 0x1e6c1f082c10c8e 0x16e400b82e707ca 0x186c27484eb0546 0x14fc2c1857f0c42) (w 0xd3c365852d0a4e 0x100c23d86a510be 0xe1c231848307a2 0x73413f401789a2)))) (q (q (q (w 0xf0400b85a30816 0x239c265838702ea 0x1a4437987191146 0x13443fe896d1086) (w 0x15dc2b987a50f4e 0x8dc0198607008a 0xaac3d180010f3a 0x22044dc40178f52)) (q (w 0x66e10b84e882eb 0xc6438688ff0f55 0x168c1d785b9060a 0x1e740ba83d108f2) (w 0x24430141cd8002 0x109c27484f70b02 0x1cfc1a7827f0a4e 0x8f4338877d0d42))) (q (q (w 0x223422384450892 0x1e9c22086070f3e 0x2463d187a909a2 0x187c30d83950ced) (w 0x7341e885a30b72 0x22d4480809102ea 0x1c6445188e7070e 0x1ff44b688430d22)) (q (w 0x15dc2b987a509a2 0x1e8c00b8441080e 0x1e743d482370556 0xcc02284830002) (w 0x173c35f87aa802f 0x1f8c0cd40918b72 0x111c08784d70e4a 0x192a087c4f908a2))))) (q (q (q (q (w 0x5c43cd85ef04b6 0x186c16882cf0b72 0x161c29f85450c42 0x210c3fe87e70e4a) (w 0x43d384f9021e 0x5c2ce86070906 0x130424587890066 0x1a7434c87a30d4a)) (q (w 0x121c242845110be 0x11a4147410f808a 0x79c4b681770d0e 0xa8c167879907a2) (w 0x187c49385b10b66 0x1e2401980170906 0x1e9c26d80450916 0x24408787aa82eb))) (q (q (w 0x43e00b80330b9e 0x5d20bbc3010ad1 0x15dc2bc8573021e 0x43e3d080010f3a) (w 0xc6400580d9087d 0xfb42db84610142 0xd9422b857909b6 0x11ec440847d102a)) (q (w 0x120c0d883f10722 0x43c0198017008a 0x16320bac0010f3a 0xf0c40e819b8962) (w 0x30c0e382d48363 0x187c168827904fa 0x8e449286010efa 0x110444684490b9e)))) (q (q (q (w 0x14bc3cc41cd8f3e 0x15a442380f5052e 0x16cc15181c703ce 0x43ce861b0c3e) (w 0x78c26d85730122 0x43c0ba82ab039a 0x43ce8033002e 0x10aa000c0450906)) (q (w 0x115c4da401787ba 0x1161ee84288067 0x10ba048c36f0015 0x1802087c46b10fa) (w 0xe5c30e41758bb6 0x14542fa8303035a 0xa920e6c419068e 0x6b4310861f0ac6))) (q (q (w 0xbca0f1c5130a2a 0x107c1814217835a 0x78c0d683930c3a 0x8de1a285970a2a) (w 0x187211ec61505e5 0x163c2ca81ad0de2 0x176c2ff42418a2a 0x7640ef895d02ba)) (q (w 0x257411e85fe84b7 0x17f211ec25b0aca 0x131213cc61b0fc2 0x3fc245846f1082) (w 0xb3c16087890f32 0x1e6c22087e10c42 0xec431787ad0c7a 0xf74430879e84ff)))))) (q (q (q (q (q (w 0x120c1c989510606 0x180c13d81ad0c42 0x17643d484d104fe 0x166c13c85b90b9e) (w 0xd64120825b047a 0x15c42b787a30f4a 0x1e6c3d587a70f5a 0x18f431a86390c5e)) (q (w 0x1c7213cc79d0f42 0x26ac36c427f8d8e 0x9e613c8000851b 0x187c302827b0359) (w 0x15cc3d342a5846e 0xb3e00086390557 0x8f42cd427984f2 0x78e0f1823d84b6))) (q (q (w 0x131418680c110b1 0x78c0e6823c84b7 0x18d43d5863d0f36 0x18bc3d686390f4e) (w 0xc0c2088930839b 0x245a0f1c5630aae 0x168c3cb873b03da 0x10cc26882090496)) (q (w 0x1e6407a83d107e6 0x11fc23d87a30f4a 0xb042dc85f90d42 0x15bc3d482a30596) (w 0x188430d838d0ae2 0x78c15889150472 0x1eb40e683430fc2 0x18bc3cd87ab0f4e)))) (q (q (q (w 0x431e86350c72 0x2941fd41cd84f2 0x73616781cc83c7 0x1e9c3d682410479) (w 0x18e4317879b0f56 0x411cc63d0c6a 0x9064cb8000847b 0x6b4158c27b0c05)) (q (w 0x257430142cf8c42 0xb3e11b82cf0aca 0x1e6439d81ed0ead 0xf44103829d0b46) (w 0x10e405b80d3026e 0x1e5c3d4833b1052 0x1e7c224825a85a3 0x1ea43cb84d105a2))) (q (q (w 0x94413787a30f4a 0x16e42e785db0c2e 0x180c3be85710ade 0xec43ce89830bfa) (w 0xb3c42a8483046e 0x9040e6863d0f36 0x18e43d3823d04f2 0x18c439f42378002)) (q (w 0x90631a87aa847b 0xa9211bc001046e 0xf2442a83030bb2 0x1e6c3d387ad078a) (w 0x18f431c862f0472 0x9e40e682370482 0x70c30e40018002 0x199c04281d4839b))))) (q (q (q (q (w 0x192418486790746 0x6d42e085c31382 0x189432785870b1a 0x12403240858002) (w 0xe640a48143027a 0x253423580f5069e 0x1e7c1e8843308ce 0x2143d486c50e92)) (q (w 0xd1c17184890c1e 0x216c379883f10ee 0x1a9c3d283b50dea 0x1be432785870a7e) (w 0xee427b84410996 0x1e7a032c0010c4a 0x1ea43a4838507e2 0x126c3078085046f))) (q (q (w 0x1943d081430f12 0x146c151815702e2 0x72c2ba82f30f46 0x216c353858d0f4a) (w 0x1be437a88770c9e 0x18941dc84cb0de6 0x13dc22082e30f4e 0x19600085fb068e)) (q (w 0x8e624d8609098d 0xbcc15181430f12 0x146c3d2818f0a82 0x431285790aee) (w 0x5241e742418f4e 0x1eb4120879d00ca 0x1962fd83470882 0x1bd442d88030c21)))) (q (q (q (w 0x50c3c4849b098e 0x63c0c982f30546 0x431285190a3e 0xd1c22087ad0f4e) (w 0x214231823684b7 0x4c40b8860f095e 0xbcc3d1851b0546 0x16343d281cb0aea)) (q (w 0x193c42d83b90cea 0x1be437a879d10ee 0x189426382410de6 0xb8c3d687a70002) (w 0x17ec1a384f70882 0x19612d80650906 0x27041ec80ad0cfd 0x17fc2f085b90416))) (q (q (w 0x1e7c22e84550efa 0x1ea422087ad05a6 0xdac2198800810b 0x178423f847b0446) (w 0x119c22a83670bfe 0x10a41ea86b2846f 0x1e8411b879f061a 0x1e8c27e84fb010a)) (q (w 0x153422080010aea 0x1ea43d685410f4a 0x2161dc87ad0936 0x17fc11bc41b0bc1) (w 0x1bd404280c68483 0x1634379884f10ee 0x132c37c864f0b16 0xbcc0e586250882))))))) (q (q (q (q (q (q (w 0x2163d380010772 0x1e7c36289d30081 0x103c1e8823508b2 0x183c15b89c1015a) (w 0x50c3be87890936 0x16e427e84fb028e 0x16742ba85ff0f46 0x15042a687a5010a)) (q (w 0x193c42d858d0b16 0x132c37c86f50dee 0x1e9c312879d0772 0xbcc0e584410f5a) (w 0x56c12040418002 0x216179814f03ca 0x1e942a0820d0c15 0x131c37a885b0aee))) (q (q (w 0x189404287890936 0x422087ad0f4e 0x162c2a0836284b7 0xf0c40e86f90c9e) (w 0x189412d81dd0ede 0x72c22087ad0f4e 0x207212dc00105e6 0x57211dc3c30476)) (q (w 0x8ec3b781dd03ae 0x174c2bb87a50a82 0x1e9c312825b0bfe 0xbcc0e584410f5a) (w 0x5240f2425b8002 0xe3c26e853d0372 0xbcc04284b30aea 0x21620c82910832)))) (q (q (q (w 0xbf43a483f100e9 0x51c0a184af0966 0x15043d285ff010a 0x1be4327858b0a7e) (w 0x1041dc84190996 0xbcc0e5825b0f3a 0x1eb43d380010c4a 0x183a020c0650882)) (q (w 0x82203ac85b041a 0x216124824d01a2 0x126c26380750de9 0x431281430f12) (w 0x1d622082a30f5a 0x1e24106c49b0639 0xa8c00086250286 0x19403a804084b7))) (q (q (w 0x1d2422c879e8083 0x16741a883d10d8a 0x1e8410387fb129a 0x21ec08987a30f3a) (w 0x15d414d857701ea 0x189429081a3053e 0x257415e82770882 0x18c2032c26f0d76)) (q (w 0x24ec05480bd06ba 0xcdc19880e901ce 0x17c1c540758c4a 0x1d603a86a506a6) (w 0xdf43d189550d49 0x9e631284670af2 0xccc11f84e70a11 0x6bc07388350b42))))) (q (q (q (q (w 0x1e7413c879f0182 0x17943d485c100ea 0x213c37f86850cb6 0x216c30585870de6) (w 0x162c0e8849b0dea 0x193c31287a50a82 0xf0c220881d0df2 0x1e8203ac7150002)) (q (w 0xfc4318812701fa 0x1e7c05e80b9010e 0x6bc07280e90b62 0x1384202840d09b6) (w 0x1d42ce82f70b92 0xadc32581550e82 0x162c308860b03a2 0x216c03287a50a82))) (q (q (w 0x197c427883f0c9e 0x1bcc37c86f50cb6 0xf0c40e849b0dfe 0x5240a1876f0f12) (w 0x9442f284410c4a 0x1df44ae81ab0bf2 0x4137879704fa 0x1063d687a70082)) (q (w 0xee427c819b0995 0x15dc2ba879d0f46 0x19622080010c4a 0x14142e282b91019) (w 0x182c30883bf0782 0x193c42d858b0b12 0x82c26386f90dea 0x75c3c4815d0936)))) (q (q (q (w 0x8ec3b781dd029e 0x1d60e580010c4a 0x1d42a080650f49 0x1eac22082f30396) (w 0xc24382896880eb 0x17cc0bd89c10c96 0x15d42c0879d0f46 0x431280650aee)) (q (w 0x15043d2854f0882 0x1f8c42d87e70c22 0x131c37986f50dee 0x16ec2e385c50936) (w 0xa8c0a1825b0f12 0x1104000862500ea 0x8cc0f940658f56 0x134c2d185a507b6))) (q (q (w 0x192c32287050cf6 0x1943d340759382 0x162c1dc885280cb 0x150431286f90c9e) (w 0x193205cc82d0f46 0x67205ec6250b76 0x1b8c0a7c52906ae 0x1a6433986a509aa)) (q (w 0xae415686450c96 0x27042ba86110f4a 0x16ec2e385c50f46 0x17c427c85050a06) (w 0x1c5c42d87e70be6 0x131c37986f50dee 0x18940a187890936 0x5ee12884410002)))))) (q (q (q (q (q (w 0x67630885810be5 0x1043d5817b00c9 0x2702020c7ad0f4e 0x1d2032c5c70b8a) (w 0xadc15685050a06 0x17c42f686330572 0x16ec30780950c16 0x216c37988910c4a)) (q (w 0x1d637b87e70dea 0x189428282630be5 0x15d40a787a482f7 0x53e0ea805f0cd2) (w 0x1dbc1e188fd0b19 0x131c37c864f0292 0x417981cb0c4a 0x7444d887aa83a3))) (q (q (w 0x8ec2c685410f4a 0x72c0a4876f0786 0x1be432787a705e6 0x1040008625098e) (w 0xc243d141d18f5a 0x199c2bb85750f3a 0xf0c0328503005e 0x5243be876f02f6)) (q (w 0x1e9430087ab028e 0x96c30885b90a82 0x216c3f381d10546 0x131c37c86f50dee) (w 0x1043d380010c4a 0x11243cf41d18f5a 0x193c27b858c83ab 0xf0c26486f90c06)))) (q (q (q (w 0x431281490ede 0xadc30741dd8396 0x162c28285e71382 0x1bd4327885b0b1a) (w 0x1dbc1e184c90df2 0x1df40a681510f12 0x1eac227845108a6 0x189417981cb03ba)) (q (w 0x2724307414d8002 0x5243b741518c4a 0x20e426481dd8786 0x431281510eb6) (w 0x250a0a6c14d0546 0x7440a687ab08a6 0x5363d680410f4e 0x534063c49b018d))) (q (q (w 0x2e43d2414d8f5a 0x17cc27c87a30aea 0x431286f70fce 0x216c3f3819c8173) (w 0x189437a86f70172 0x27dc3d041518002 0x207c07a887b022e 0x8d20cec5410f4a)) (q (w 0x19c4a682fd07a2 0x72410387a10aea 0x3d443d81170226 0x1e9440f81a30536) (w 0xbc4312853f0a82 0x9dc4ae86bb05da 0x23ec13781430292 0x5243b783c30992))))) (q (q (q (q (w 0x23ea033c0010c4a 0x19c224879f033a 0xf0c26486f3107e 0x9f43be81490ede) (w 0x431286bb12ba 0x19cc26a814e80cf 0x1e8c38286a50cf2 0x171432586490c8a)) (q (w 0x160427c85030b0a 0xadc2f985f102fa 0x1f9c0d982ad00ea 0x1bdc05c87890e2e) (w 0x5440a186f30df2 0x1e9c0008625098e 0x1eac12882e30f5a 0x1040a687a700ce))) (q (q (w 0x2e63d680c70f5a 0x114c3d580c700cd 0x5340a3877d0172 0x10602087ad0f4e) (w 0x19e010809f0015 0x120205cc3230879 0x31e1f9843f0752 0xa820a6c9950d91)) (q (w 0x46c240414f834a 0x676245894c82a3 0x6ce20d84110b61 0x21fa0e8c2c9053d) (w 0x24ea105c04507ba 0x210423542338776 0x1d941694235898e 0x1e3c169423f861a)))) (q (q (q (w 0x7ec14d425b87ba 0xa4643c83a084f3 0x13b2101c2030539 0x98427c85f31012) (w 0xa7c050829a854b 0x3c40c88038859f 0x3c642a847c8073 0x6461e1887311bd)) (q (w 0x81a16ac8b70bf9 0x19c21e42e78446 0x94c45f40678872 0xb6217bc6270c46) (w 0x91c1504319843e 0xcce1298848865f 0x10f2174c84b05d1 0x274005410b8216))) (q (q (w 0x189c3118332866b 0xcee22984cc8667 0x10f2174c25305d1 0xd5e19188f10822) (w 0xa7c15082bb040d 0x934132820886bb 0x237448e435f849e 0xd9625b879e86c3)) (q (w 0x6141b5c2090495 0xdfe4a3816f02b2 0x232a1c0c43111fd 0xe5c25643858fde) (w 0xa5c1c3c61f0c3a 0x1a242d3438b8b66 0x1ed43e981ed051e 0xa3a1c6c6270f62)))))))) (q (q (q (q (q (q (q (w 0x13440f685a30d12 0xe343cb87a90f32 0x16e42fc82090496 0x186c46482a3045a) (w 0x189c18183950c42 0xf1c3b7428f8aee 0xab424d83030322 0x1e243d687990f4a)) (q (w 0x1c07a8623051e 0x10f422083d106ae 0x11d41f881090236 0x11e41d788290aee) (w 0xe1419188f11196 0x1e9c2bc87a3026e 0x96419d41098ae6 0xab41ae8798851f))) (q (q (w 0x216c29486110332 0xcee39287270e2e 0x6442dc84410bf9 0x64631182ad0e62) (w 0x206423f843305a9 0x161c27b81910f32 0x238c3d484d10676 0x2c3d2836f0a82)) (q (w 0x188c09181530aee 0x20c06c80cb01a6 0x153c2c541918786 0x1a54318864f02aa) (w 0x7a40f7816302c2 0x94c17487eb0f52 0x1e6c3ec88e30666 0x2c0a1803b06de)))) (q (q (q (w 0x64431386230f12 0x36406980b70786 0xa840d287a482c3 0x1a4c3cc885b11be) (w 0x1ea449981e703da 0x220c471825305ee 0x5041b7879b0f12 0x5843b7800b0292)) (q (w 0x34c05b86270c46 0x586065877d01b2 0x584241809108fd 0x4f406c80d3104a) (w 0xeba0b0c8cb0212 0x120421b83eb112a 0x1eb40b087aa82c7 0x2440b1847e8323))) (q (q (w 0x4f406c80d30286 0x22ca048c8cb0212 0x1e9422980950e8e 0x11fc241877d0f52) (w 0x15dc005836f11c6 0x644048879b115e 0x36446587ad02c2 0x188c09e80d30196)) (q (w 0x42441287970212 0x42441287968123 0x185c12882d0812b 0x17f430185b90bb6) (w 0xf2c3b7828f0f56 0x1e9442a84d1068a 0x32c313877d0f52 0x10dc1d785770906))))) (q (q (q (q (w 0x238c23f84810866 0x244084882506de 0x36400588cb012a 0x267c084813d01a6) (w 0x2560ec80128123 0x10f2048c0910555 0x27d2065c347067e 0x24448e41098c2e)) (q (w 0x10ec00f80b48123 0xe5c29e40b5887e 0x15b20b0c36708fe 0x744a34163838e) (w 0x1a3c30e419186fe 0x7a614f829d0a66 0x2420f6c5bf1019 0x31c46541ef86c2))) (q (q (w 0x247409d813903de 0x4f2048c3650122 0x16c2063c115013e 0xe7414e41158b9e) (w 0xfec209847e83df 0x2406f42539032 0x35c19a40df800a 0x3c2147c24d0492)) (q (w 0x3c2168c30307de 0x3c617f849f1332 0x5640ab818305ad 0x92c12480d702de) (w 0x16c02e889c85ab 0x3e4054812880bb 0x14f414a820485af 0x186c30e838f043e)))) (q (q (q (w 0xa5429e42058aba 0xba630d861d08e6 0x11fa17bc6191181 0x14cc17b861f052e) (w 0x17fc41782e90a62 0xc0c23383470d9e 0x16cc2d880a5040a 0x18720d9c1b30b9e)) (q (w 0x8740ae855f058e 0x6cc3008925105e 0x173c2d985b1014a 0x81619380268367) (w 0x73e31c83b9039d 0x18e41dc82910995 0xba631c89608523 0x1894245875508dd))) (q (q (w 0x46c15042f78c4e 0xcce41c8738864f 0x57219dc3dd1299 0x45c14f433f857a) (w 0x11d420983fc86bb 0xd9645385ee86c3 0xd9e2d98769104d 0xdfe1ac83bb05ed)) (q (w 0x27821c2c14712fd 0x3fc1bf438d81de 0xb9617285f08723 0xa721cac01d02dd) (w 0x1d721ccc2a10376 0x189c31283bb06b2 0x1ef418687ba873b 0xece112829a8753)))))) (q (q (q (q (q (w 0x26a21dac7e711ad 0x234c2ef43bf858e 0xf1641881a88783 0x107c31081bf0351) (w 0x208c47743c7878a 0xf2e12781fd0793 0xf3e15081a30e95 0x23bc411839902b9)) (q (w 0xf2c121827104ce 0xf2e245839c8733 0xf4e27a857509bd 0x1bdc3f385f309ee) (w 0x18942f5888d0996 0x1fa21ebc7ab0c4e 0x18943cf888d061a 0xf5c3d1843d0c4e))) (q (q (w 0x1ac00e801f1212 0x122c23f87a087af 0xabc3d643d98906 0x7fc15180c30f52) (w 0x1eac31282a1053e 0x208c00581a104ea 0x9c4477826702ba 0xf6426486f510b6)) (q (w 0xeec1eb800b00a2 0x51407787890ede 0x9443138625027e 0x23743ce82751046) (w 0x1fc409e88ef0732 0xeca075c0eb11de 0xf042ee40ef843a 0xeec1e187c884cf)))) (q (q (q (w 0x1224245879484e3 0xece0b280b48733 0x1894236883f13cd 0xed42da43c18c4e) (w 0x131c3d486f703fe 0xe343cf888d07ba 0x944313862507a2 0x1e8424582750f56)) (q (w 0x41c3c483850d46 0xe3647780eb1046 0x110444680b90f39 0x122c1c6894d0782) (w 0x44c083800b0f12 0x1a8c41187a1022e 0x3ac07a88ef0c4a 0x2e61c280c904ea))) (q (q (w 0x28412784f31209 0x36c00580a3087e 0x9d64a5839481d7 0x114c0cec6250339) (w 0x1dbc1bf87a4871b 0xe563d087890f3a 0x1df21dac0f50aea 0x1eac3d08789071a)) (q (w 0xed411383d1071b 0x46408280f50172 0x3ac2ac814904de 0x133415543b581b6) (w 0x1dbc3d1848b08a6 0x1eac3d087890efa 0x9bc0a483b50af2 0x41405c82510ab2))))) (q (q (q (q (w 0x1472075c0eb0232 0xeec3f441058196 0x67208cc6270c4a 0x1e243be845301fe) (w 0x462155c7ab0f42 0x1dc43db83b588a6 0x1f4155877f0f66 0x294104800b07e2)) (q (w 0x21b21e0c3d100d6 0x1eac3be876f076a 0xf0448283210102 0x36c21d843d060a) (w 0xf44155432180d6 0xed646e894b07e6 0x5ec1a9889f03d9 0xfc43d387a50f52))) (q (q (w 0xaac2b2855f0662 0x1eb41d085f30be2 0x1d7c43b87e707a2 0x14fc37986f7087e) (w 0x4640e484cb060a 0x1e74024804f0776 0x94431386250102 0x1df43c487ab00d6)) (q (w 0x7260d5876f0172 0x10fa0f6c3c30fed 0xed448280a5075a 0x2e40ae81c911ba) (w 0x9ac132826f01b6 0xbb419084410f32 0x9bc13282f10292 0x3ac41285590286)))) (q (q (q (w 0x15c428f40eb8172 0x16bc27a81930196 0x5ac0b28325049e 0x32e00380db12e6) (w 0xaaa0b2c26b0ab1 0x1bf20e4c3d107e2 0x24ec2308121069e 0xc1418f813d0776)) (q (w 0x23c421f83b30f3a 0x1dbc22981c90876 0x50c0a487ab0efa 0x1405c86250f32) (w 0x1c06d855906be 0x7b43d3432181d6 0x1eac3be876f0f46 0x1eb41dd875e83db))) (q (q (w 0x15cc30f853f0f3a 0x7b423a88bd0b36 0xaac0e487890ede 0xbc40a482ed0fda) (w 0xf4420887990286 0x744748067027a 0x15641328321004a 0x189c31280cb020a)) (q (w 0x1406d80b904a2 0xe2065c0eb02ca 0x3ae21e802708b2 0x32a0b2c5ad0701) (w 0xb7c3cb40cb90ba 0x135216fc0cb0557 0xe7a190c64b0e0a 0x1ffc3d7435f86b2))))))) (q (q (q (q (q (q (w 0x42a065c0cb05be 0x10ea16fc8e9004a 0x1f9429640a7814e 0x18942458359098e) (w 0x126c41043818c4e 0xd2401c439f8776 0x253201cc43d004e 0x110431287a112e2)) (q (w 0x23a401283d1087a 0x45c08d81130016 0x90c150829b01ea 0xd264bf80db0196) (w 0x9cc0ae82c502a5 0x2f21d9c97f0172 0x1e843d4845312e2 0x9443d5877d0f5a))) (q (q (w 0x54c16482a30172 0x2c03983b30172 0xff4208843d003e 0x4f410e89ef1212) (w 0x36c12780cb052e 0x1dc00540bd92fe 0xccc2d343b380e6 0x16ec1dd84cb0667)) (q (w 0x1dbc3d687a90f3a 0x7c21e84410f56 0x144139800b00fe 0xb14164847f02ba) (w 0xf4405e81530262 0x79c48486270c4a 0xa5c09e83b3043a 0x2e406d89ef049e)))) (q (q (q (w 0xe9205ec97f0196 0xbac4b5869110ee 0x8843d287a10f3a 0x15d43cd86270c4a) (w 0x1f440c832b0ae2 0xcf400f800b00a2 0x2f421d843f060a 0xa5c09e806b0766)) (q (w 0x32c4f782510546 0x2f64bf80db049e 0xedc32b80710745 0x11bc1ad80430006) (w 0x131c3798877107e 0x1e240ce848b07c6 0x18943d087a90f3a 0x23c422083050c4e))) (q (q (w 0x36006843b087e 0x132426883b913e5 0x20fc39a86f30b52 0x1e24245846d0dce) (w 0x1e8c3d087a90f3a 0xff420883570c26 0x54c041800d07a2 0x45c08d81070016)) (q (w 0x189c312882501ea 0x79c06589ef1212 0x36c05c8349049e 0x4d40a9400d92fe) (w 0x7c00581170092 0x104420b8413087a 0x1261fe83b301b6 0x10fc00f835d0015))))) (q (q (q (q (w 0x2f400686fb0092 0x32c1a4890913de 0x364bf80db0172 0x126027801f0015) (w 0xa6400588e9049d 0x10fc0248825022e 0x504040407181b6 0x29c09e818504ea)) (q (w 0x2408981fd13de 0x1c606d8071000e 0xf3c041c89902b9 0x27bc0c2897f03fa) (w 0x3403880db0226 0x29e05c80cb12fe 0x11640de84a10269 0x2e4141815d02a6))) (q (q (w 0x131c2dd8332837b 0x129c3d487ad0f56 0xbf403481350906 0x1104313862508c2) (w 0x6f40ab827302a6 0xff40f3821d0162 0x1044484824f017a 0x124005843d003a)) (q (w 0x36c09e804f0766 0x25fc006807107a2 0x12605380b90196 0x8a40d4853b0b65) (w 0x1a605c828302b6 0x7c40ae81a309b5 0x10441fe806904d2 0x5ac0c28025087a)))) (q (q (q (w 0x46c14c800b049e 0x1c40538049022e 0x2e44bf80db001a 0xe4005400d8196) (w 0x207c16781170272 0x9bc2ba816d0346 0x10201cc2ed0292 0x5b42b884f10716)) (q (w 0x4e41fe800b01d6 0x52413786270226 0x10cc21885f90822 0x32c08b80cb001a) (w 0x1e941ec839c8093 0x1dbc3d0879d0f12 0x1ac005807f06f6 0x4f414f874b009e))) (q (q (w 0x10cc21880390092 0xbb40a4895d0196 0x7c09e4039801a 0x2c06c843d0093) (w 0xa7c0d181a10e96 0x25740d1839480d3 0x594103407181ea 0x1c41ca856f0536)) (q (w 0x2c18f83230bd6 0x4dc08b8113087a 0x32c01c806901ea 0x5244ae827704de) (w 0xa7201cc00d05da 0xfcc1f88069840e 0x9bc06580390236 0xe600682ed04ee)))))) (q (q (q (q (q (w 0x15c23383a706ed 0x120447a86fb103e 0xcd409e40718236 0x22ea053c323075a) (w 0x36402440b1866a 0xacc05380b10093 0x32c14f829d0342 0x34176814912ba)) (q (w 0x187402040a78072 0x23c41ca856f0ac2 0x10ec00585f908ce 0x3d409b81170226) (w 0xbb401c8071014e 0x257406586270292 0xe60068143001a 0x1c631386b70749))) (q (q (w 0x2c08b81a1053d 0x29e00682ed0196 0xfc4034c89900d1 0x1bec02b800a817b) (w 0x209405e40eb8902 0x1bec075800b009e 0x2f606588710f42 0x3ae135826502b9)) (q (w 0x1e94020839d1231 0xe640a486270ede 0xbb405e81a50286 0x45c14f80cb001a) (w 0x596065800d05da 0x19142a882b90c21 0x864054802b0c7e 0x394073802d0d16)))) (q (q (q (w 0x196c42d87e71136 0x131c37f86f50dee 0x1e243d687ab08a6 0x2dc3be87970ede) (w 0xe640b2806b027a 0x50c12886270c4a 0x2c08b803b0292 0x29c17680bd01d6)) (q (w 0x32c05c800d0072 0xac11e85ca817b 0x1a2c17c82190152 0x1f9c44d80e501ce) (w 0x131c37f86f70cb6 0x1e243d583d908a6 0x2dc3be87970ede 0x13c02b859d027a))) (q (q (w 0x2f4303829f00d2 0x3ac005803b022e 0x9443138625014e 0x50c01c80cb0172) (w 0x29e00682ed0292 0x7f444785770351 0x2405c829f053a 0x44c069813d0102)) (q (w 0xe406580a70012 0x29e00682ed0292 0xf441f885550f41 0x1e743d284db0b62) (w 0x1ea42b885730ade 0x1f9c2f885b90b76 0x131c37986f7107e 0x1eac020849b08a6))))) (q (q (q (q (w 0x18943be87890f5a 0xe405c82510c4e 0x1f4205ec00d0286 0x34e1cc87910936) (w 0x596313862505c9 0x22f423084190c3d 0x263421f8909067a 0x6fc4c041bd91d2)) (q (w 0xbf414d84ad02ba 0x10441fe846103fe 0x1a3c30f41f1800e 0x94484824f06c2) (w 0x6f40f8843d0092 0x364003826b04ca 0xa7c0f481a8837b 0x7c61e8838d01ea))) (q (q (w 0x26341cb84190959 0x16e40f8861d0c3e 0x1eac229848b02ca 0x223c3d0877d0f12) (w 0xe405c8251037a 0x1400682ed0286 0x6f606580bd014e 0x10fc0f4868f0789)) (q (w 0x46c37d8049053a 0x1406c80bd037a 0x3406582ed014e 0x164430e400d8072) (w 0x1262e7861c8073 0x1e74379830d0cd5 0x15cc24d84c70f46 0x1e243d684490ae2)))) (q (q (q (w 0x6fc024877d0082 0x2e4313862512ba 0x7b2053c29f12fe 0x2e412886270ade) (w 0x29c44781a90aea 0xa7414f809d00d2 0x2e406f80b70f3e 0x32e3f98016817b)) (q (w 0x18943be87a90892 0x4dc05e41bd8c4e 0x344bf81430292 0x15c43a887a2817b) (w 0x104216800d0f3e 0x131c379884f12fe 0x30422486270c4a 0x343cf80b90efa))) (q (q (w 0x1c1d580b083d3 0x4f414e8069009e 0x1e8408d86fb0902 0x30405e8149037a) (w 0x1bcc42781af07a2 0x1e7c2248625098e 0x2e43be897f001a 0x172c0b241bd8c4e)) (q (w 0x29c35587ab0e7e 0x6bc231811b07d2 0x2ac05486f3109e 0x1bfc32d80e5015a) (w 0x11243138625098e 0x944006879f0182 0x1df44bf81430f12 0x16740f486070172))))))))) (q (q (q (q (q (q (q (q (w 0x274c0d441e9837a 0x13c46e888f0f3a 0x4f414f8203014e 0x213c21680bd0286) (w 0x189c31284c70de6 0x1df4060897f0892 0x6f4006879f0172 0x1e742bc816c814f)) (q (w 0x11bc005892f004e 0x3d408b81130272 0x2a441f80bd014e 0x50c3c480e5015a) (w 0x39c015802f0052 0x1dbc12886ff0cb6 0x213c21683050292 0x189c31284c70de6))) (q (q (w 0x1df4060897f0892 0x1e84006879f0172 0x294466402783d2 0x11f430f829d0a96) (w 0x126c3d087ad0236 0x1e2401384830916 0x1e5c006897f0286 0x189c312855a804f)) (q (w 0x29e15d833e805f 0x2f61ad8351127d 0x25e2072c3970ad1 0x39430f416d8b72) (w 0x215425640e58c3a 0x6f620f84a90726 0x17fc30083470dad 0x106c17f86da83d3)))) (q (q (q (w 0xbca0f8c1e90bc2 0xe4c25642038582 0x18740de86208433 0x8f613d8202837b) (w 0x11f213ac35908dd 0xd1c28f42838222 0x1912159c5fb0326 0x120c31042e58cf6)) (q (w 0xc7e137801285f3 0x180a199c3dd021d 0x11243c3433584de 0x114c3c1433f888e) (w 0x16b405282088693 0xd243e743518446 0xd44125433f867e 0x1aec48580db0876))) (q (q (w 0x114c22487ab0f3e 0x110415585590efa 0xa141e44349850a 0xc6c2d443498692) (w 0x209218dc3dd002e 0xc3441a435190e2 0x42620f810886ef 0x23921b0c0a306c1)) (q (w 0x18ac157437b8c5a 0xe2e31688de855f 0xb4a00bc4bb002d 0x24402042d3897a) (w 0x73e25c81ce8083 0x1a9a1c6c6391339 0x12f412d43938c72 0x8ee31c823a84b7))))) (q (q (q (q (w 0x832087c4bb021d 0x18dc15243998c5e 0x7b604881ec854b 0x6ba18ac6350629) (w 0x12ec02241af896e 0xe3625c838c808b 0x1d7a148c4b90521 0x12ec10543a78c5e)) (q (w 0x8fe25f823e8417 0x4a199c4bb0665 0x11dc1bc43ab911e 0x178c2d9405580aa) (w 0x6c4e543ad8ed2 0x6761ee819c876b 0x189c037830f0745 0xede03588a0861f))) (q (q (w 0xf063128119106a 0x125424c81b71019 0x3dc0548127024a 0x189407f833a824b) (w 0x223c17940ff8692 0x1dbc1dd879c824f 0x189411c433b8ae6 0xb2c17942398c4e)) (q (w 0xeec3c643c984ca 0x52419d43cf8eda 0xf5e13282f28677 0xcee142833b0ab1) (w 0xf021edc2850ab1 0x1e7c0a4876f135e 0x20941ed833b0692 0x85a1efc79d0556)))) (q (q (q (w 0xe9c2db87ad0486 0xf4426885230f52 0x24ec21484ef02ce 0x1e941ca830d0fde) (w 0x15c412f856f0f46 0x1e243ce80f50556 0x1f8c42783db0292 0x18941a484cb0de6)) (q (w 0x85e0af86270676 0x1a921d3c0a10411 0xd4c05d8255080a 0x10a43fc85f309fe) (w 0xc343d5893b106a 0x1e8c3d2825104de 0x15c42b78217049a 0x1bdc43b884f0fce))) (q (q (w 0x4dc265877d0de6 0xd243138625028e 0x1e741ed833b0556 0xfc447442178f3e) (w 0xf4411342558fde 0x122c4a680050aea 0x9543d08121072a 0x934050821f0412)) (q (w 0x85c006824b05e6 0x18943c48149026e 0xf6c1558349050a 0xf6c1ef814301ea) (w 0x87c12540a18ae6 0x14447182088243 0xc34040879f0012 0x46400e821f0f42)))))) (q (q (q (q (q (w 0x1dbc126824b0796 0xbcc0a481390276 0x2840358349050a 0x15bc3d285710f46) (w 0x50c3c485730f3a 0x224a10bc2ab07b6 0x1c00487a10fde 0x16c43d4819105a6)) (q (w 0x10b42dc83d1016e 0x1f9c42685f10852 0x1eac18683a30d86 0x944006826f0f3e) (w 0x15cc3d1879d042e 0x1ac2b8825f0ade 0xa1431386250142 0xf6c19d82ab0692))) (q (q (w 0x646195843c8143 0x83210bc01b0499 0xe9a106c6270c4a 0x95609e824b0446) (w 0x2c4195c4d106c5 0x8243d480090b4a 0x7a444885b90b9e 0x79c0b486f30f46)) (q (w 0x6b4165881d003a 0x1043b7824d0496 0x1e9c0a481390276 0x9bc1a482850c4e) (w 0x122c07f42098556 0x1e243d4879f0f42 0x4dc06888cd08fa 0xa1412a810901b6)))) (q (q (q (w 0x3fe0a182ab04de 0x82407f85cf0081 0x14fc48a845e81ff 0x193c126858701b6) (w 0xf0c0d686f90312 0x1e9c3b78041103a 0x242c2ff84f7068e 0x18940a3814901fe)) (q (w 0xaac13783490c4e 0x156415580a110ea 0x18941bb40ff850a 0xab42dd83988213) (w 0x38a104c3490c4e 0x2a409280bb010e 0x8540da81550c62 0xc542c685870be6))) (q (q (w 0x193c37f865f0cb6 0x1bdc3f3817b0df2 0x189c31283490996 0xb4442a874e842b) (w 0x28402083da85a3 0x5ec19043158c0e 0x1bdc38b87e70a52 0x21c09643218de6)) (q (w 0x3ec095408781d2 0x2a40aa805d0c62 0x1a92043c0870156 0xc8432583530b7a) (w 0x21c14382a90a56 0x1fe40a18789061e 0x1bfc32f865b0786 0x5ec379871710ee))))) (q (q (q (q (w 0x1bdc3f385f30a06 0x18940a3877d103a 0x3ac0d580ff0f56 0xd2411d800d0f3e) (w 0xaac0a4876f0c4e 0x14fc05087a707b6 0x187430f879d0906 0xf0c3fc85b90af2)) (q (w 0x2843d381490ede 0x189c07f87ab0c4a 0x1eb417687a30692 0x39a043c3db062a) (w 0x65c1268029016e 0x21c17981ad02d2 0x13dc37f865b0f46 0x207437b87e70be6))) (q (q (w 0x51c3be81490ede 0x1eac05087a70c4e 0x1eb41a4862501fe 0x264415583db062a) (w 0x1dbc1e181ed0fee 0x189c0a381490efa 0x1eac05087a707b6 0x174045408781fe)) (q (w 0x38c29380a90b02 0x13d41a78029099e 0x8542888481032e 0xc1418382d107a2) (w 0xf043d0830f0856 0x4dc1c8879f0076 0x1e9405b86bd0c82 0x15d4042824d0f3a)))) (q (q (q (w 0x50c3c481690af2 0xbcc0d681710596 0x1eac043825d04a2 0x196c32c83c301fe) (w 0x1c5c42788770dfe 0x5243b7881d0de6 0x189c0a3877d0692 0xaac1ed80a10f4e)) (q (w 0xc2c10a412b850a 0x190441a803b0626 0x1e241a48625016e 0xf0c0a3877d0286) (w 0xaac1ed81490ede 0x1e9c07f87ab09f2 0x3ec149403b8142 0xc4c1858525042a))) (q (q (w 0x57c0f3888509d6 0x1e2401d824d0496 0x94417982a30286 0x1f8c37f8653010e) (w 0x1eac27c85870de6 0x193c31283c301fe 0x5243b7881d0df2 0x189c0a3877d0692)) (q (w 0xaac1ed80a10f4e 0x10fc0e487a88077 0x2214275830509a2 0x1e7c06d824d02be) (w 0x50c04382510076 0x1dbc40e86f30fc6 0x189c0a383490292 0x1eac27c82ab07b6))))))) (q (q (q (q (q (q (w 0xee05087a701fe 0x4944c4806d0c61 0xe0c1c4879d0522 0x1e942a9857705ea) (w 0x19840aa87210076 0x13e42c3858d036a 0x181c312812b0f46 0x6b40b881430f12)) (q (w 0x21c12e825105e6 0x197c1e180ff0f56 0x193c37988770dfe 0x5243b7881d0df2) (w 0x189c0a3877d0692 0x1041ed80a10f4e 0xe5201dc0a107b6 0x255c3f7406d8af2))) (q (q (w 0xf5426a4087826e 0x12041a7852d13aa 0x1b42bc879d010e 0x1a94056867f07a2) (w 0x1df44c885210a86 0x52435486990f12 0x19143258143028e 0x6dc14382110c92)) (q (w 0x13841a486270512 0xb6c3cd82510556 0x974056880c80db 0x51c3c4877d0252) (w 0x1bc04440878286 0x15e4015879d0143 0x3ec12e86450c7e 0x1e243be876f01ee)))) (q (q (q (w 0x72c0a181470292 0x21c16d879b0076 0xb6c3cd85430a8a 0x1b437f865f0cb2) (w 0x162c28285030bd2 0xec0e586f90c9e 0x1bd437988770e2e 0xd2431286270986)) (q (w 0xbbc30e40879322 0x1943d685b90a7e 0x162c37b87e70be2 0x189c26186f90c9e) (w 0x189401d81cb0692 0x140c04382db0f36 0x2ac10d40658a0a 0x1422043c1eb0552))) (q (q (w 0x4434d400f801e 0x2b4054838900b6 0x3a4073808b0112 0x16e043800f0302) (w 0xac044801101c5 0x4a404980fb0c86 0x1c440f582130b4e 0x5fc0368509001e)) (q (w 0x13840e5834900b6 0x50c3c487a90b72 0x5740eb876f0356 0x5a40a3877d0076) (w 0x26942ff85cf010a 0x15f402082ab09ee 0x1e6c14287ab0d76 0x1ac12a400f85b6))))) (q (q (q (q (w 0xcdc22f808901b6 0x51c3b7800f065a 0x2140b4815d03ae 0x10420d89a50b9e) (w 0x1eac35d83350bfe 0x2244327858b00ca 0x196c32f88770e2e 0x1be437a88390cb2)) (q (w 0x189426186ff0de6 0xec0e583490c4e 0xaac16d879b050a 0x102007c57d09ee) (w 0xc1427a85ab0c36 0x1e7c11d88350a7e 0x93412480b70d7a 0x7940ac8183010a))) (q (q (w 0xd24313862501d6 0x1e6c0ee857d0396 0xaac01d828505b6 0xbe402040118ede) (w 0x52400881c10386 0xec0ee800f0906 0x15f427b82db0f36 0x4627885b2801f)) (q (w 0x1632007c00f1259 0xec0e5862503ba 0x175c00782db0f36 0x189c31287a703ba) (w 0x15c416d879b0692 0x1eac2ca85fe801f 0xb540fc87a90412 0x1eb4156820d0b72)))) (q (q (q (w 0x50c3c4800f0692 0x76407581df02ba 0x1e6c142803b0556 0x35c487405b85b6) (w 0x164430e82230496 0x3ac0ef815d001e 0xec17782ab03b2 0x16e02d82db0f36)) (q (w 0x94405c826f03d9 0x3c16d879b0556 0x1c06b836a80cb 0x173c042818302de) (w 0x13e43d589a50bfe 0x1be4327858d09ee 0x1dbc1e18065103a 0x189c31280410292))) (q (q (w 0xec0e582ab0692 0x1e8c16d879b050a 0x3e02d87a7001e 0x92a01dc3590a59) (w 0x114c0b2405b801a 0x1b620a843a80cb 0xc7a01bc34b006d 0x26c14e408583b2)) (q (w 0x2224391829c810f 0x233a044c2bb02b6 0x33c125408b83be 0x2a60ff83668137) (w 0x2ae1d6816909b5 0x23e2b28267011d 0x2b6229849b02c9 0x572071c2b902a9)))))) (q (q (q (q (q (w 0x10542f040e983ee 0x3ee1f885b081ef 0x3fe313862505f5 0x4961c588ad06f5) (w 0xa8414f82c501d1 0x4b64df853c8257 0xa6a0aac075098d 0x84125416583fe)) (q (w 0x92a0b8c1ff1226 0x86010816701d2 0xd920b3c2670c39 0x18944b2417b8c4a) (w 0xd8430f417f8c4e 0xcf447541818d1e 0x5a0cbc43b087e 0x5dc2ef41ad889a))) (q (q (w 0x1fe20bbc0e502ce 0x189c31284530786 0x6de00e8216836b 0x7061a283430c05) (w 0x7260ff81f70bc1 0x7760bb81c302cd 0x3a20f5c0d50495 0x826125824d02d2)) (q (w 0x5b6236816d0c1d 0x84e28a82410669 0x8562ff82370c05 0x6a210bc26913f5) (w 0x9560df821b8a66 0x254a12ec2c30539 0x15c471428791c2 0x9ac0ae428980a6)))) (q (q (q (w 0xa4e00787988523 0xaae04882a98002 0xbcc30e85990bfd 0xbcc0ec8993033e) (w 0x67c16082aa833f 0xab62e785fe833f 0x1872168c2c10535 0x25740cf42d58582)) (q (w 0x5c42b84c485b7 0x217ac0c10892 0x67c13782a9004e 0x67e16d82cd0122) (w 0xb6e15e81a102c9 0x23ca17cc1ff0b69 0xb940f942fb82b6 0x191c356831683e7))) (q (q (w 0xbee05c82fa85cb 0x4f2185c50d0bfd 0x1da41fc431381ea 0x1b940b643158b6e) (w 0x22e43bb416d90b6 0xc7e2e7861e862f 0x7c2190c4d90365 0x18720f4c1e90446)) (q (w 0x7d20f8c229044a 0x7d643182ad068e 0x9220a5c1f90295 0x20fcc21f044a) (w 0x6ec16c421f92fe 0x1dea114c29d0542 0x9c613887750772 0x1d624d807501fd))))) (q (q (q (q (w 0x1f1a156c41f0391 0xd1c22f432d8776 0xcde30085ff0832 0x76e0ed81e102b9) (w 0x1e743d482d30f45 0x1bcc42782d38f42 0xe3425882e88677 0xee40cd838c85d3)) (q (w 0xd0e28686028337 0x9721a2c0e9134d 0x5721a3c15d01d2 0x197408142238446) (w 0x40e04980038006 0x10e237804308d9 0x621a4c30d09dd 0xe3c3104019830e))) (q (q (w 0xc3426887328697 0xd960dc815c86c7 0x77c0ae4367831e 0x23a1b5c2c102ee) (w 0xb2c0724377859a 0x8b42d9437b82b6 0x33c04c809a8707 0x5640ad81e48133)) (q (w 0xe260ec82f28137 0xc421bbc15b06ed 0x3c40f142bd857a 0x4442538283053a) (w 0x10fc012822681e3 0x2ac39541e3849a 0x13c426d40ab82b2 0x242413780a90723)))) (q (q (q (w 0xd121cac1ff0496 0x2221a2c26f010a 0xacc27a408983ee 0x68400583250bd6) (w 0xa7414f81fd0486 0x9ac0ac82128567 0xc9616683888427 0x7642cd88290379)) (q (w 0x52c0ae82cd0aca 0x15c40cf810504be 0x6f60e680e4820b 0x23b20e6c2cd054d) (w 0x11843f682fd06f2 0x19e002832300ce 0xb342af82670399 0x22f403685de839b))) (q (q (w 0x9ac0b8800a80db 0x52c494815d0e5a 0x14c2bd82bd0a76 0xb040b281ff053a) (w 0x1b40cb861e8297 0x9340c180e884cf 0xca2153c2030496 0x792011c023086a)) (q (w 0x143419a41e58386 0x2c0b5828e857b 0x1561c78054851f 0x16a01bc195006d) (w 0x3c170405b81b6 0xb3625e835e832b 0x732170c19f06ed 0x27404341cd82b6)))))))) (q (q (q (q (q (w 0x2760fb8286810f 0x482109c19f0425 0x56c0474121844a 0x89631a87f8811f) (w 0xbd20d8c6390361 0x12d40654287896e 0x3c616480f08197 0x66a13ac4bd04e9)) (q (w 0x12ec18d419b8c72 0x10e25e804285eb 0x94a18dc3bb0741 0x6e4488432380a2) (w 0xc0446a435f8026 0xdde44983fb0826 0x4e408d82df06a1 0x1fc2bd42df81b6))) (q (q (w 0x13c0fe82b30016 0x36c14f829d12be 0x7c08542b3904a 0x6fc0ae410b876a) (w 0xe2604d81dc86f3 0xb2e165809b07ad 0x93c18a853b0721 0xa7409b811b0226)) (q (w 0xe4616081ff02ca 0x65a1d3c1b90351 0xbcc1cb82b306c2 0xe240b384df0c3e) (w 0xb0416580db00da 0x5ac033857a80db 0xf1c08d81130016 0x24240b2829d00a6)))) (q (q (q (w 0x36c160806d03fe 0xa9a033c1470292 0x414047406d8522 0xb04044806d02ae) (w 0xb7c1af406d8ade 0x93412582a703fa 0xa34214410581b6 0xa360048322832f)) (q (w 0x14cc1538137053d 0x59c10183890386 0xace0a482cb0582 0x6fc1b5826b0405) (w 0xb040b3850106f2 0xb2e26882f484d7 0xbd6096857706e9 0x32a1afc3d10505))) (q (q (w 0x29c15443618912 0x191413180ac814f 0xadc15c87a90b76 0xe640008195015b) (w 0x1eb43be87890b76 0x1eac17182310f52 0x51c19f81470286 0x1e242dd820c84c7)) (q (w 0xade3d480010f5a 0x7fc05480ab134d 0x2a6154856f09b6 0x1042b882630082) (w 0x5cc02389d684c7 0x57416d800a808f 0x2ac04480dd01aa 0xaa42ba81ff072a))))) (q (q (q (w 0x114c05683988157 0x1ea43be81950b76 0x8c40a380010f12 0x1eac0a187ad05c6) (w 0x2ac02080a9015b 0x14a2054c263015a 0x1c5c2758527008e 0x20ac2df87450fc6)) (q (w 0x79c226817b0be6 0x94413682d10efa 0x6ac009853f06f2 0x59c0ee84d102ae) (w 0xa1404487a502ee 0x1e9c27c87a90582 0x3ac15940478f56 0x1e7c0008047039a))) (q (w 0x99a023c7a30152 0xde416882450302 0x7740ab80130ace 0x224135817702ce) (w 0x138582 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,770110),(1,2139948428184489377798),(6,14429921343),(7,516155),(8,1099011915244781735),(9,5132063721132225743675973453701303),(11,12618090910408166268950),(12,15436406921),(16,6899911046515666509959),(17,119310837670039),(19,846779546699481151),(22,84629271881429188815798289),(23,3394597274164025352214),(24,8523220018652224045194),(25,118211191816345),(26,954875282531164297),(27,128103306305670),(28,1139544862318100657),(29,13355924648408021327914),(31,8966153550553824026792),(32,16913400001),(33,856689267197407851383156326406),(34,12618090910408166268998),(35,41210976806737215751946748325016895582),(36,1139547611231781052),(42,128657693171867),(45,118209782366271),(46,15717511525130361974661126),(50,4464634533976249663513),(51,626472622134709642011631640759),(52,73146948904731627220058258),(54,626472622171517549671100113046),(56,227808473316528056540720521230),(58,309521584070648503351145373713),(60,1121528814004134022),(65,842274846687953050),(66,9187564022332975931565),(67,103366643605651),(68,1053948428227633333),(69,1085473625686335657),(71,9335169527061702738093),(72,95),(74,1085473625619234989),(76,534855084556336815274632355976),(77,131953543487632),(78,8966135536155247419546),(80,82209907568657337390530567),(83,106115557032030),(84,1135043458492719198),(88,7600864787373694730374),(90,8486470663288824971407),(92,12416393279),(94,27506272503543844001349638),(97,1139514622124433576),(99,120410684416142),(101,38689869393186286190911510),(102,103915929821352),(105,138553096110173),(111,963870386017198219),(113,14905532195049333653533),(114,9335151511563211866284),(116,842273747646120104),(119,102816753819818),(120,9335142492817742848157),(123,1135041812513841332),(125,1099011914909573335),(127,1585329197415915537),(128,1058466873409495179),(129,3062420740409147867142),(130,76473487283137006030749879),(132,31133086873890827478229014),(133,73148055835457595490033799),(134,1058449279075721355),(135,27808651550416138681237526),(138,1139547611231699154),(140,3246982779830578323470),(144,103916131229846),(146,37783101309053563100954672),(147,74960522106096258035064984),(149,6899906535768945041562),(150,1090000867967975594),(153,121508719665298),(165,626471110977417104378851451063),(166,12359895025875857899568),(167,1058448728715903115),(168,120410617757883),(170,21270183533375360719027403092029595677),(176,8670987648569556943002),(177,1135039063399170237),(178,1094478076094898346),(179,9335169527061367193780),(182,69290938346567771454956415572857290778),(184,1094477526137757831),(186,1139547609419415733),(187,626472622208523650349258932396),(188,891425031574052344718489616454),(191,1585333595462426649),(200,69521204589668203077222534),(203,287236849347507369561765331014),(205,508963938672173104),(206,34759975017706604103704602),(207,139104932995265),(214,103367622207080622914215958),(215,1540278906819895321),(216,4169432586702557675537),(217,9335174031210683580598),(218,36574286196909029418278929),(219,101167351849095),(222,9335151511563211866289),(224,136903225057464),(228,9298262511619103187123),(230,9335169527061300125869),(231,508966138500808783),(232,1139513521471725722),(234,14362026009),(237,132503232192657),(238,626472622208523650349258932401),(241,69521167673662056447795350),(242,1080994214576455824),(244,623997044361407791257462661287),(245,968375087236792467),(246,9150666050924545441848),(247,9335106446426121650314),(248,139104060121269),(249,17531416866987304787705874),(250,76473745663680668939780273),(252,103916131229862),(256,133603012305043),(257,1139516821147680944),(258,4665484109443757495728421985124487),(260,8523238036351483216022),(261,34760011924706101771681818),(262,4612208484366902853661),(265,9187568552321285021865),(266,9298280542513306992820),(267,136901614297260),(268,995415378645098652),(269,130303672017034),(271,12886392926),(272,131951059542065),(273,134702188298408),(274,4464634535077439209528),(275,8486470663288824971398),(276,76169411027718040785748122),(277,2941263),(281,4722762843072529743889),(282,38689094629935190389702730),(283,1135041812513890484),(284,4612172455569883889693),(285,4169450601101067157521),(286,9335174003719671251113),(287,284757342233196325944452268046),(288,76171514204269013099806900),(297,599229175598864247485581377675),(298,15906201738),(301,284757342233196325944452268058),(302,1139513522210095258),(303,1974499),(312,131955220938833),(314,12765628834750780792858),(316,1094478076094881962),(319,2974031),(321,990912328639144093),(323,34760011924705551545983001),(324,1094495120404078731),(325,842273747645841542),(326,73148092724462484783751307),(327,1040432681274458250),(328,869296445190471852),(329,1523775),(338,299615645461891774238419107865),(339,76471679376112044857458838),(340,1523806),(341,186),(342,9298262516566905512115),(343,14020088512500852293692),(344,1121523865061171369),(347,76171255562481382061703228),(350,9187564043225643098295),(351,133602675793983),(357,284758551601751309691830812694),(358,12322906976431257542726),(359,103366643761299),(360,1139516821147631786),(361,103372086837130244748148823),(362,1139544861982597307),(363,85837127803408787347546131),(367,73147945028910507017592978),(368,1139543762806513837),(370,30830781564451929039388678),(371,1103514961828012178),(372,508966138500841551),(378,73148720008353628869181578),(379,3357667750071486357530),(380,1099011913835569335),(381,1116998273120706623),(389,1121530463808970936),(391,100948516031621766676881415),(392,8966176069101918019757),(393,10067492891),(394,8966135553199758000274),(395,7464456616006681276377449464774704),(396,9298023808193931870364),(397,12322848423038628798478),(398,38690238436155800974721084),(399,1139547611231649980),(400,9335174031210683621558),(401,599229175598796675348692066443),(402,1139543209829400749),(403,120409074057386),(404,977398780709625990),(405,113807171838051),(406,981897974504890385),(407,6899906535768877908119),(409,34760011924705551143452694),(410,1121523865061171383),(411,9187577548526832779416),(412,995415378108162204),(413,106696632841070474978590807),(415,136353804386393),(417,1121528813870317752),(418,75264524637588223847489704),(419,9334894775044209442970),(420,13208332681419566997542),(421,1139540461855793340),(424,968376736503939206),(426,113809789468818),(427,968391031765778567),(430,103366643761291),(431,990912327095394387),(432,38690238431650551811465238),(433,284758551601733291994249576486),(434,98967926169768),(435,128105185681579),(443,599233709255209296722970951818),(445,9335151511563211907253),(447,32342123337931752686698513),(448,264948790447355718860477382685),(449,1094498966950027442),(450,12215066687),(451,9335151499467107565724),(453,14020088508102268911676),(454,193521630543951),(456,9335146993667181863095),(457,13577366650333239771215),(462,32342160285471894008897550),(463,309521584107388850967010287633),(467,128654740119690),(468,8486466149785069477952),(469,74960522101592658407694488),(470,9298276039463032750258),(473,9799082127),(475,10334953487),(479,76473487157030168680571050),(482,1139544861848199306),(484,1139516820879220912),(487,927827294809628700),(489,1089998668676251814),(491,869298094457921712),(492,111061009932317),(555,119311441690777),(563,136903762043084),(597,100065759387671),(600,3023201),(640,1139516821147566234),(645,1139547609687875765),(668,118207633956927),(684,12886425663),(685,38689094629933541055152150),(792,222652312666118),(800,12282159242),(803,224851335921670),(805,224853617901608),(807,3481969),(808,1932114615195107408),(810,21270183513565901537836806884918157372),(812,3547409),(813,3547417),(815,3547421),(820,128452353245149422426865676),(823,8929066404872709161106),(824,222656742391880),(837,1693419988129865753),(843,3547457),(850,224306009833544),(855,1585386929964130384),(873,824256598411174023),(879,3514711),(881,13356005721448725102666),(893,120409141239978),(896,1035929081647349937),(908,3416427),(909,264948790558054204299589271594),(913,128654404575387),(918,126457998663827),(922,3449203),(929,1053945129088532618),(933,128657021952147),(944,950360688727310483),(945,8633923006042299834539),(997,1094477525801844870),(1002,16644964481),(1005,105562780868657),(1006,1504246261309063238),(1011,3449209),(1015,14698111110),(1019,36574175471425634928361497),(1021,1558314196654440474),(1026,576512435524665406),(1027,576512435256164414),(1031,3481959),(1032,8486326530505945825414),(1033,1925232),(1038,1585329197550338065),(1042,118209782169742),(1044,118211527385238),(1048,139104596893867),(1050,4722762847470978908182),(1052,3514721),(1055,3383643),(1058,8080588240571584856128),(1062,3449175),(1063,3383639),(1064,113809789468811),(1066,139103053766856),(1067,2892119),(1069,3416445),(1073,1139547611231617208),(1074,869297544769192109),(1075,1139516821147631770),(1076,120409073827982),(1077,864771402401169472),(1078,9597706318),(1079,102814740201606),(1080,12550627462),(1082,1121502422705299632),(1083,3383631),(1084,2892111),(1088,990912328639307915),(1089,138548934615101),(1090,13208413754460270542886),(1093,842274297670213779),(1094,16644751449),(1096,3383667),(1097,8634062630277010899082),(1100,102816753819802),(1101,5679292589441038684265956960772106),(1105,3416435),(1106,13688060629973029552184),(1108,1612380482732572742),(1109,869297544769151147),(1112,120960977617083),(1114,7505387898412236316570225952514146),(1123,3481963),(1126,1103514963975757970),(1128,932350686452187279),(1132,113809252540554),(1133,1139544860908855483),(1134,13892731023),(1137,1094495120404332698),(1139,3449191),(1144,968389382498336903),(1148,113643749955257344492765209),(1153,126456253702278),(1154,1035928531555762310),(1155,136355885326525),(1156,1094477526070509718),(1158,1094477526070542490),(1160,869297544030929050),(1161,1094477526137757862),(1164,1974350),(1165,9039899997201130422428),(1169,1094498968963555482),(1172,1094498968359362743),(1173,1094478076094898330),(1174,1892464),(1175,27506161805062804009533446),(1176,8634067138824709456076),(1179,120409141239986),(1181,4722762843622621134918),(1183,27506272503542194532073478),(1186,134702725243050),(1190,4722780864069048614938),(1191,103366643826845),(1193,1099011914909311159),(1196,10469744731),(1197,102815746965565),(1199,128654404575375),(1201,8966176068551893532811),(1203,126455716831366),(1207,4722929484506019119133),(1208,103916398944347),(1215,12886392895),(1216,1139540462862344379),(1218,120960977158227),(1220,100949106390483070995275783),(1224,1892458),(1229,8486475169637500305608),(1233,1121523865061089449),(1236,8929070911221921120426),(1243,120960977551547),(1245,626471715514145429128184512692),(1249,1666430276203339874),(1254,12470512451469747757074),(1258,6775131975356348764950071230414920),(1264,118761685926041),(1266,38689906390261073732845630),(1271,842273746773524627),(1279,1121523315305275561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1876070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a402382f10209 0x80c1eb82908157 0x11c00981cd0156 0xe42023c0a90582) (w 0x11c0a5857700ce 0x15bc04440478152 0xb04045808f02ba 0x35c036839080cf)) (q (w 0x16dc029872d0016 0x7fc0b284db053a 0xb0402380670ade 0x1f32023c2a90152) (w 0x24ea033c447062e 0x192c352830506a6 0x140c2df85bd09ea 0x89412184f70a0a))) (q (q (w 0x94416883b9039e 0x1e94446879d0f52 0x6ac0df87ab0f4e 0x7740bb853f0406) (w 0xb0426f801302ce 0x2a42bc85750112 0x1943be4013808e 0x94413680010f56)) (q (w 0x260443285b90906 0x14c12a81a9078a 0x4c0ff8165053a 0x2a402385750582) (w 0x4e02385710552 0x552023c1fd03d5 0x9840f640658936 0x1e2a036c77d0f36)))) (q (q (q (w 0x1f043e287c300ca 0x19444182b680cb 0x5ba032c06d0282 0x194000408b830e) (w 0xb62047c33f0026 0xa740d084db013a 0x45c0a0890d12c6 0x240c48440a983fe)) (q (w 0x2a4005820101a2 0x23e047801300da 0x258c26d809d0759 0x204448440a983fe) (w 0xdbc2bd40ab83fe 0x23c15440ad86e2 0x1df42298064811f 0x35448240658026))) (q (q (w 0x19400040d583fa 0x7fc06d890480cb 0x196154808f00ca 0x1eb43d380750f51) (w 0x51409f876f0f12 0x12c4033407580ca 0x9c437d89e10d5e 0x1f40278319082e)) (q (w 0x4f409f80b30fb6 0x45c0ab80f3028a 0x2c0fb816f0116 0x2e4445824b049a) (w 0x1d43d380c90882 0x27ba033c0650026 0x1d6062888b1206 0x2aa033c0670001))))) (q (q (q (q (w 0xaa403280670192 0x7f440889ee80cb 0x4f4039800b00cf 0x2ce009879a811f) (w 0x10ac08b89850f41 0x31605b8641035a 0x1e7c06288710279 0x5fc03d848306a2)) (q (w 0xee442788390f3a 0x17cc3fb87450e9a 0x4c3be826100da 0x2cc3d184f90f52) (w 0x1f6c0d8876e80db 0x13e4009806d028a 0xf643c4406d8f46 0x14409f87db0336))) (q (q (w 0x2c0a2886d009a 0x22343be807506a2 0x1e8c27c806d08a6 0x185c23f404d8026) (w 0x136c02b8953062a 0x1b64b1829d0542 0x16c068800b022e 0x19402681ff0156)) (q (w 0xa7c1638346809b 0x1d624580ca80cb 0x1e9c009804d0ab1 0x1b60ff806c809b) (w 0x1ee43880730279 0x2ce22b813301e5 0x19603281a1068d 0x1b2026c04d0001)))) (q (q (q (w 0x7440a9406d8012 0x31609e8073009e 0x156a06ec28b0539 0x120423f83d10906) (w 0x13602687aa81d7 0x131a082c06d0151 0x15cc446879f0676 0x51c4ac87a0828f)) (q (w 0xd641194105820a 0x1e7c3ce876f061a 0x51e3d1888d0f4a 0x1320a5c4230269) (w 0x4140a081470ae6 0x1e84026856f009a 0xbfc2088190820b 0x2ac05a814787fa))) (q (q (w 0x2441280db00fa 0x344033407d820a 0x35400540b58016 0x1f603e80b4820b) (w 0xaa205ac147044d 0x21ac412407d80fa 0x15c0048252828f 0x21120aac6fb01ba)) (q (w 0x1d2c0cb800b061a 0x120c141847f07a2 0xa8c106831d0f16 0x1f0c3df84d102aa) (w 0x120c1af41738f76 0x25bc40289e50f16 0x1ce4241865082ef 0x1dcc2d2847f0776)))))) (q (q (q (q (q (w 0x51c03d81e700a2 0x41402d882501b6 0x5dc0b9801301aa 0x1f0c3de87bf09a2) (w 0x204063407b8026 0xdc4129408186da 0x1342b7807a818f 0x4c3e185bb00fa)) (q (w 0x203c454824c80f7 0x168c4f287370172 0x15bc3de87bf09a2 0x10f421d830507a2) (w 0x114c3dd8781019e 0x16ec03d8441088e 0x13400987c30f8a 0x168c13088a480f7))) (q (q (w 0xa0c09f83d10efa 0x83418e87890906 0x1eb43d184d10b76 0xa8c067c7a90f4a) (w 0x403d807d02aa 0x504040800a828f 0x1e24080847d08fe 0xa8c18e820d0906)) (q (w 0x1ea43d681550b76 0x31e00480c68103 0x1f40a380810001 0x33c027895a8103) (w 0x1ec03e8825020a 0xc7203dc0010102 0x15bc03d40818b76 0x22c04c407b809a)))) (q (q (q (w 0x4fc4f0824d07d6 0x1df4446800d01b6 0x1f404cc0010882 0x22d203dc07b08a6) (w 0xd446388a3093e 0x78404686dd0db2 0x4240a9842d0762 0x1ee405b80c90752)) (q (w 0xdbc1b4804b027a 0x134400482530646 0x3c43dd87c30f7a 0x33e14581ee806b) (w 0x11fc04584a30165 0x14412680c5053e 0x3441280db009e 0x33c0048065006a))) (q (q (w 0x196c07340358f7e 0x78404686e10052 0x54c21683b104c2 0x32418681090efa) (w 0x12c09e879d016e 0x24129832306de 0xa603280f10f3e 0x46425183050065)) (q (w 0x21b4028876f08fe 0x209404780c500d6 0x1e8c06780290a72 0x4c000856f006a) (w 0xa603d807d009a 0x1f401484530131 0x2943b040298552 0xcf41a080f28067))))) (q (q (q (q (w 0x12e054800a806b 0xa423e83f70552 0x241c17c407b80fa 0x7fc025829d07ee) (w 0x1f4014807b0552 0x7bc144806c8097 0xaa40ff890d0ade 0x134025807d0052)) (q (w 0xa408b886f0053 0xcb43bc40298552 0x13605c888a8097 0x209203dc0290f55) (w 0x1f60aa86fb009e 0x1c1ab83fd11e1 0x23e003810a8117 0x94a04cc57709b5))) (q (q (w 0x11ea054c009023e 0x14400540b386d2 0x89c09e847f07e6 0x24c2067c0db0fde) (w 0xdbc05440b38166 0x3c60ec815c81cf 0x49206fc0df0279 0xad41c540f383a6)) (q (w 0x3ce15a80f28203 0x1952082c5151345 0xd64371410b8122 0x49617e83388233) (w 0x87a0a3c0911009 0x14541a241738122 0xef40794177866a 0xf4037810281e7)))) (q (q (q (w 0x20fc1d0846b04ea 0xeec26486f310ee 0x1d0a081c09106b2 0x244000417b8f96) (w 0x104c20c899a8003 0x3940de83aa82ff 0x77c07841818582 0x61e0c581f481e3)) (q (w 0x14e495805302c9 0x132a0c8c2c70621 0x24426341958122 0x6b6048846c832f) (w 0x13220e6c09108d5 0x24421641cf8122 0x74e048842e83a3 0xe8a0f0c0910741))) (q (q (w 0x2441d241eb8122 0x7be048881c83db 0x2622106c09113a9 0x24411d421f8122) (w 0x89e048871a844b 0x6c2119c091100d 0x2440b641b18122 0x8ee048831a82db)) (q (w 0x4a053c091014d 0x24404040138122 0xa604880288103 0x8d2075c09101d5) (w 0x24403d42358122 0x24628a82b080f7 0x56428a827b0482 0x18940004241833e))))))) (q (q (q (q (q (q (w 0x6e00d808e84a7 0x143c4ff832909e9 0x446088812a84ab 0x312095c879039d) (w 0x45c0a740c5822e 0x65443c81ea829f 0x234409e42638772 0x9ae369890484cf)) (q (w 0xbe2136c17105bd 0x4c423f427b87a2 0x136c036831505b2 0x274036c92b03fe) (w 0x83c0f9409d89b6 0x7ce00785a90b46 0x24ac0b481210199 0x92a066c909121a))) (q (q (w 0x21e411d420f84e6 0x8ee31283bb039e 0x7f406e81210451 0xa262dd88f88507) (w 0x1561d7857700a9 0x364089826d0499 0x9b61c7837481b3 0x2a2148c2c7053d)) (q (w 0xc4a154c1a900ae 0x8fe11f825b00d6 0x1920d3c2a9034d 0xf740d64065822e) (w 0xaa61ee81d284b7 0x12020b6c49102d9 0x41c14f42b186da 0x6a44af80de8567)))) (q (q (q (w 0x296052820681bf 0x65215ac3c3039d 0x16e40da42b78772 0x56c2ed80e4836b) (w 0xc2c11b83428573 0x22642ab8722846f 0xa6a077c1f101de 0xe0c0f8c29d0e46)) (q (w 0x7ec0ad856f04be 0xfcc1f8820685b7 0x65442b801685c7 0x26c17940178892) (w 0x8fe1ac823e85e3 0x224a185c3850001 0x476004811d0e96 0x253a159c2c90565))) (q (q (w 0x6941ae43118592 0xc5e20c83868627 0xcda109c2130689 0x1044300431b855a) (w 0xaa207bc0f707f6 0x35c14542a9861a 0xab40a581c8863b 0xc6c20e81348297)) (q (w 0x36c162806308be 0x144c18e81170192 0x7fc10a851502ba 0xdca09ac1f7048a) (w 0x1640ed808d079a 0x106423e813b02a6 0x7f407b81170602 0x1410980c9006e))))) (q (q (q (q (w 0xc740d0856f01b6 0x8dc10a851502ba 0x4d40ff824503ee 0x1e8c16587a080b3) (w 0x4d63d4879f0f4a 0x117c02c81c5053d 0x36c28981170192 0x14540ae831d0342)) (q (w 0x7fc12281f7042a 0x4ee0ea877c80b3 0x8dc10980c902a5 0x71612281ff03ee) (w 0x18e16280630295 0x1cc03085930119 0x14064803703b6 0x18c0e281f702ba))) (q (q (w 0x14540ae80590c02 0x9140fb81ff042a 0x4d201bc31d022e 0x8c1e9856f1162) (w 0xa7c159891b0ae6 0x11040cf80db016e 0x15c40aa813480b3 0x233402c8295034a)) (q (w 0x145408285ff0882 0x45c01b806502ae 0x7f40ff81e701b6 0x141238245016e) (w 0x79c09a4037863a 0x4ec0ff80db016e 0x1662bc80c901b6 0x1e9c3d083b9002d)))) (q (q (q (w 0x1e743be87a90f3e 0x94c06480db016e 0x5e0ff803700b2 0x94c09d89710195) (w 0x1ea43d080598f3e 0x2dc0ff80170626 0x5e18e80c901b6 0x19407b831b1161)) (q (w 0x7dc0fe80ad04aa 0xdc0028247048a 0x45c06384df0192 0x7fc06d80e70152) (w 0x85200bc31d002e 0x7a201bc2730a2a 0x9cc01b824d0412 0x5c0fb81ff02ba))) (q (q (w 0x1861de81ea806f 0x742031c1850105 0x572041c4490182 0xbbc0ef81f103f6) (w 0x15cc020408d83b2 0x1e7416e879b015b 0x180c1b389a881ef 0x34179886302ea)) (q (w 0x1124229879f0f56 0xb041c2877d0882 0x7c2082c00f0f32 0x6e426888911386) (w 0x16e44d487a30de6 0x6f415c857903de 0xb043d2819f0f4e 0x4d63d4800f0f32)))))) (q (q (q (q (q (w 0x3c616080f103b9 0x4d407885730135 0xbcc08281490ede 0x3c3cc82c1001a) (w 0x6c427c87aa81e3 0x15e43d387a303ea 0xbcc0e580f1011a 0xb040a4876f001a)) (q (w 0x3c6082800f0f32 0x2343d381b50379 0x23600787990582 0x96404680270405) (w 0x5243b783850efa 0x1e6c00787990582 0x452046c23105ba 0x15e401784db07a2))) (q (q (w 0x2343d5831f0906 0x41400787990582 0x15dc078879f0182 0xe143be82dd0f36) (w 0x9c455402f8462 0x1d43d086fb034e 0x1e7c060802f0f52 0x3dc160810501e2)) (q (w 0x1df40a187890aee 0x1e6c3cc879d070a 0x1894007823105ba 0x188410c8054805f) (w 0x70c4b380250236 0x2374153824d027a 0x6f40fe80170bb2 0x67c43a87010aee)))) (q (q (q (w 0xb040a1857904de 0x3c3cc86250026 0x41c0ce8788804b 0x156007879901ea) (w 0xa740fe824506a9 0x46c02a87a080eb 0x3409d879f00ea 0x1d600787990172)) (q (w 0x1bcc3d380ff0edd 0x4ec41f8919028a 0x1e7c1ee8055035a 0x2c3c4848b01b2) (w 0x45c08981070f42 0x3c3cc80f50236 0x5c2bc807a811b 0x7f446e813d01ae))) (q (q (w 0x189403a808d053a 0x1e743d4800f0f32 0x16405b826680eb 0x4f402688dc80b3) (w 0x314005404d8192 0x344128047011e 0x118c02680590a72 0xb24012879b0f52)) (q (w 0x2362026c00f0f32 0x344128047018a 0x99a02cc79b0a72 0x1e6402c80e70c82) (w 0x1ea012c025001e 0x1fc46e81fd041e 0x2e40648209027a 0x189402687a1004a))))) (q (q (q (q (w 0xb0c163815d0592 0x152012c00f0f32 0x16c05c879f0276 0x46c14b808d0f42) (w 0x3c3cc8075004a 0x1b2012c7a90f3a 0x19044b180570af2 0x24340dd813d01a2)) (q (w 0xb040ff805b04ba 0x13600787991256 0x237432080cd00cd 0x1e74026807f10da) (w 0x136012800f0f32 0x242402cc16b0131 0x44c18a86410016 0x16c026811b022e))) (q (q (w 0x3c3cc802503fe 0x16418a40258f3a 0x1360ff890900b6 0x1344275817d03e5) (w 0xb5c17585770f4a 0x1e6c0ae88830356 0xa243d5826f04d2 0x2e40c2815f0efa)) (q (w 0x1894125824f04a2 0x1e243d684910f2e 0xcac2d4405987ba 0x1f9c39a805903ce) (w 0x1b9c34b865f101e 0xf740d686ed0dd2 0x1eb4248808b0f3e 0x1e2402687a30f52)))) (q (q (q (w 0x45c320800b020e 0x3d408d81130f42 0x15e400787990f2e 0x189409d8360809b) (w 0x1e642ce80e70f42 0x1e7c05b87ad001e 0x1663cb864101b6 0x6ec02b85790139)) (q (w 0x1ea4486892b12c6 0x34406d864100b2 0x1663cb800f0f32 0x1eac014816913dd) (w 0xa840dd815d041e 0x237406e81fd0242 0x164428813d00fe 0x1e5c00787990c4a))) (q (q (w 0x1fc14188dc80b3 0x4fc0648851027a 0x9402680ad00b2 0x3c3cc87970f3a) (w 0xbb40134025805e 0xbe2e781bc804f 0xdea026c0250001 0x15d438040598bb6)) (q (w 0xf240fb82650112 0x1d600b824c80db 0x2434031c1bb00c5 0x1fe043800a80f7) (w 0x92c127807b1255 0x56c1df407b83fe 0x1d603a82488113 0x1fa043c0870279)))))))) (q (q (q (q (q (q (q (w 0x30c155407f80a6 0x23618780248117 0xad2047c00701a9 0x18e415b40998c72) (w 0x2b61bf8024813b 0xa2038c0710049 0x1c03340298c6a 0x2ce44080b280cf)) (q (w 0xa22060c11b018d 0x8ec01240c38c56 0x31e1ce8024818b 0x5da066c1090049) (w 0x18b408540d5857a 0x39e17f817e81bb 0x92077c15b01dd 0x18ac04040f18702))) (q (q (w 0x1f608b807c8103 0x93427a80231345 0x143c0b4857904e6 0xa62f280288047) (w 0x98a07bc1050001 0x9c4bf40ff8c72 0x41608f828c804f 0x202084c11305bd)) (q (w 0x4a040c49b08a6 0x80c155401384a6 0x192085c01304de 0x42c13780750306) (w 0x5ac00582ab0026 0x60c0368365059e 0x42c009826f00ea 0x9b208ac2ab0582)))) (q (q (q (w 0x15ec096831308ee 0x5940e18981022a 0x1b41b2815d0a02 0xaac03a82c10306) (w 0x9bc026839b0216 0x166a036c0410026 0x7042b8856b0e02 0x1b40cf826f05fa)) (q (w 0x36c22f410b8026 0x3b42ff810b0836 0xdc12580d500f2 0x1d404280210ade) (w 0x1b4009819f04de 0x9fc0f640138556 0x84407140378076 0x7ac115888480db))) (q (q (w 0x2160b880aa80f3 0x132055c35903c1 0x122c02540d58736 0x12e0a38233079e) (w 0x38e18c81c70a79 0x8f2076c2bb04f1 0x3b6076815d030e 0xf41ee83e305c9)) (q (w 0x1f7413a81cd002a 0xd6443b883f0156 0x28c04f807a802b 0xf60ff8929062a) (w 0x1ab436889cd0419 0x1fec0e680930c8e 0x27e15787aa8127 0x1fc08b81f90451))))) (q (q (q (q (w 0x7fc48480d70c82 0x9ec11340a38ab2 0x24341148199045a 0xd640ff8053022e) (w 0x44c0bd4053804a 0x28c0b580530016 0x1ea424884d90f4a 0x181c26787890ab2)) (q (w 0x16c01e405392fe 0x28e2ac87a903fe 0x14e231897f00a6 0x15c43d280dd0f4d) (w 0x943cf83dd0aea 0x1e24248879b1106 0x31a029c60700a6 0x1dbc4c887890922))) (q (q (w 0x5ac1a8806b0766 0x3406d8047049a 0x14e4bf855900a6 0x2ec05f835b0005) (w 0xf740658235129a 0x4ec41c81968007 0x664267803b0e3a 0xafc48680a300b6)) (q (w 0x9431284630b3a 0x1564083813f0f36 0x4ec11a403b8f4a 0xd643cf83dd0c4a) (w 0x3143b740bb804a 0x2ec412814100d6 0x1e941ac803b0f52 0x41c09f80250aea)))) (q (q (q (w 0x4ec001403b8ab2 0x1894007807b0f52 0x4fc3be8123004a 0xe3cf8559020e) (w 0x12244bf803b00a5 0x1c41db810e801f 0x239c08c81788077 0x1b0436187130e32)) (q (w 0x112c22681ed0ce2 0x134409e823f00d6 0xf7401d848d091e 0x14e0128359061a) (w 0x74a038c30d0665 0x197c426812901c2 0x82c0d686ed0dce 0x78c3cf40bb87ba))) (q (q (w 0x941cd83d107ba 0xc2403581ea817f 0x3d407c892f027a 0x170405f81ad039a) (w 0x20fc42d821f0c1e 0x73c37986f510ee 0x1ea40a2876f0776 0x189405c80c9010a)) (q (w 0x3c3d18173004a 0x181c3cd88830ab2 0x1e92062c7890922 0x1e7c16c83630626) (w 0x5bc00580b502ae 0x6dc0f381f702be 0x2fc125824d00ce 0x941cd8463027a)))))) (q (q (q (q (q (w 0x16742ac87a302e6 0x184429f853c817f 0x1b643d2885b034a 0xec0e9834f06b2) (w 0x19043cf830d07ba 0x9431280b70a72 0x220c2ac87a302e6 0x1e2424886070f36)) (q (w 0x31e007859d09ba 0x32e02780e30625 0x1e9c110814d00c1 0x2c03b876f0ade) (w 0x14c1a787a50196 0x1e7c18683dd0076 0x1ac1358251001a 0x31c033813d017e))) (q (q (w 0x94312859d09ba 0x156400787a302e6 0x1df424886071106 0xee3c4879b018a) (w 0x1ec26d81a50c81 0x5cc3d480a3121a 0x118c01d80538ab2 0x1c241a4403b801e)) (q (w 0x16c0b6815f0f3e 0x28c15f8909099e 0x9431284630f52 0x220c3c4800f0f46) (w 0x45c32080f50f36 0x5cc30385590076 0x9418680ba80c3 0x1e7c00680d88147)))) (q (q (q (w 0x45c00580610146 0x1df401d80f50226 0x1e244418491018a 0x1e8c0b9879b0c0e) (w 0x209201dc559001e 0x36c04780b50036 0x5cc012839b0f3e 0x6e029859d0ab2)) (q (w 0x53c1518017013d 0xd6442d87a5021a 0x19040e980710db2 0x1e8c1868173016e) (w 0x14c00d83dd004a 0x3c2ac803b020e 0x1224001848908c6 0xec083801b084a))) (q (q (w 0x118c00781730ab2 0x1742a386688007 0x17c42e3802d1136 0x183a007c62504b2) (w 0x226c202825700da 0x1eac233837d0d4a 0x10e405b8441001e 0xf443188647027a)) (q (w 0x3e403583050612 0xb340e680f501fa 0x1e941ac82750156 0x1be410f80410ade) (w 0x20fc43b86ff0cb6 0x1e2437a885b0de6 0x1f9c3cb83850efa 0x1dbc1dd81cf0dee))))) (q (q (q (q (w 0x50c06980250292 0xc009862508c6 0xe4c496400f8c0e 0x1bc04980150662) (w 0x9d405582cd01fa 0x20fc43b87a506b2 0x1e2437c864f0de6 0x5243b783bb039e)) (q (w 0x118c0a180d3004a 0x3c3d186070c4a 0x1e8c2ba80030f3e 0x2642007c79f001e) (w 0x24fc02f86690a8e 0x1e8c05e82f701fa 0x20c0d7830d060e 0x1df43c4800f011a))) (q (q (w 0x1be443b884f0f2e 0x1dbc1dd81cf0de6 0xe140a1814901a6 0x94303862508c6) (w 0x282001c0030026 0x40c3c9400f8056 0x4ac0f040158eda 0x120423e834f0906)) (q (w 0xb6009879a8057 0x46c41f825b0f09 0x1dac3d480990de6 0x354058403b81ea) (w 0x219c03480070292 0xb040dc82f30342 0xea02ec0130112 0x1ea43d387a1050e)))) (q (q (q (w 0x46c138879f0f2e 0x9f424182e10292 0x1740dc82f302ce 0x6fc4c0815b0582) (w 0xee06a80130112 0x20c40dc85cf024d 0x49a02ec2c10026 0x4c4c0831f03ca)) (q (w 0xc2a02fc1570582 0x2b43d240618026 0x1dbc3d0801500d3 0xe3c29e8147004a) (w 0xcfc3ea86fb095a 0x120c09785d50b56 0x70c02f861d0092 0xa14101832503ae))) (q (q (w 0x17414d891101ea 0x56160803b00c2 0x13dc1c384190bf9 0x943d382e90df6) (w 0x14fc18f84830b9e 0xc7c09780010092 0x55c0ad8281033e 0x18402e80151222)) (q (w 0x5600982c10076 0xc840d9853501d9 0x4c2e7804901ca 0xee0cf80150582) (w 0x1262108097015d 0x181202ec277045d 0x8f40c5818f0832 0x12402e815d070e))))))) (q (q (q (q (q (q (w 0xb040a1829d126e 0x18140a883168093 0x8f40c5818f0a6e 0x4c0ae89a9014a) (w 0xb0407282d50286 0x5240f2405d833e 0x1740ac821d0406 0x1260cf82d50092)) (q (w 0x180a02ec2b10161 0x6a402e812508be 0x29414c80070012 0x2a02ec41f05ce) (w 0x4942ba8577040a 0x53c0898139026e 0x17414e81f1126e 0x63c0c1818d0292))) (q (q (w 0x5744d4823d0316 0x4c0a180490bb6 0x12601d80150582 0x1e8407b80550001) (w 0x1ea43cf89370026 0x156160803b053a 0x15417380090435 0x236c4c0850b1352)) (q (w 0xb04009803b0092 0x14cc4a2403b802a 0x4c46d89811376 0xeec25580cc8093) (w 0x943d181490ede 0xcfc00080558026 0x65202ec03b0f3e 0x15c402e405f8c6a)))) (q (q (q (w 0x1bec2ba80de80db 0x37c280406f8236 0x1e22038c0150026 0x12c3b787a100d2) (w 0x15d42bc807101ea 0x54160806f0286 0xcfc0a4805d0026 0x184036803b0faa)) (q (w 0x2600483a6802b 0xb4201dc2e103e1 0xbc3d4404b8ec6 0x1760828376805f) (w 0x264d48009040d 0x137a030c3f10f51 0x94c17540698b3a 0x1be2ce820680db))) (q (q (w 0xffa038c2530be5 0x7fc3d440838b3a 0x23647187a88113 0x20d2047c59d09b9) (w 0x248c3d4409384a6 0x26615f87a8812f 0x1ea204fc9630f51 0x8043d440a19212)) (q (w 0xfe01f87a88147 0x1ea2052c0fb0f51 0x254c3d440ab82e2 0x2be48987a8815b) (w 0x1ea205ac59d02cd 0x167409640bb85f2 0x2fe0fa87a8817b 0xb4a062c3210f51))))) (q (q (q (q (w 0x443d440c78b3a 0x32e2ce82f48023 0x422066c59d0209 0x94c07540d38b3a) (w 0x1f62ce807c81ab 0x1ea2054c59d0151 0x167406040d98322 0x3762ce82408183)) (q (w 0x1ea206fc59d07a5 0x16740d340e1921a 0x39649587a881c7 0x1ea2075c2db0f51) (w 0x1fc3d4407b80f6 0x3b62ce866e80ff 0xaa042c0850f51 0xf43d4402b84a6))) (q (q (w 0x1262ce8048807b 0x17201dc59d0075 0x1674004405d8b3a 0x180c28b815c8013) (w 0x224a07cc30308ce 0x1a5c036406180c2 0x400187a080db 0x13dc03840038f5a)) (q (w 0x46c3d040fb8fce 0x2dc427813d008a 0x3fc04986f300d6 0x11602683b9013a) (w 0x1eac06f844d060a 0x1e7c13981690326 0x1df40b985710f4e 0x24e00a80010172)))) (q (q (q (w 0x226432081130061 0x24c0ae80e900ca 0x37a018c01502e6 0x27418286f701f6) (w 0x984226804d008a 0x5a403a87ab008b 0x324320877d00ca 0x15c43d380310412)) (q (w 0x540b9879b0f3e 0x1eac022877c8063 0x15c401180c90f4e 0x3a409e802d02d2) (w 0x474193805d01da 0xe6c3cf806901c6 0xc4001811b009a 0x58c29e40238aea))) (q (q (w 0xdc42b78161053e 0x1dc09e402d834a 0x4c01382aa8063 0x11619f8054804f) (w 0x3aa026c3850ef9 0x1eac0ae839f0b76 0x943cb87890f5a 0x17fa034c2ab009a)) (q (w 0xbcc49b85950446 0x1dbc0a18069014e 0xaac01380950292 0xea034c0130006) (w 0x15bc07580390446 0x1a4160820302ba 0xe61558027012a 0x1e243d680810f55)))))) (q (q (q (q (q (w 0x80c026814301ba 0xe40ef82f30546 0xee00982ab004e 0x178c05280450f3d) (w 0x25c2b88159070a 0xc12f811b0076 0xaac01c81df0406 0x3e2022c013004e)) (q (w 0x1e7c046806106d2 0x114048844100aa 0x97c2b8803b012e 0xe14012839b0ade) (w 0xc08d8159012a 0xaac01c81df0406 0x104013c013004e 0xac03580868073))) (q (q (w 0xb0443382e300de 0x9c4155811b0072 0x9c012839b0292 0xaec178402b8026) (w 0xaac00681490056 0x24025402b804e 0x4c02c800d0406 0x2615582c1004e)) (q (w 0x219c03780070161 0x3c27d804301ea 0x72c32c883f0336 0x1dbc37f86f30bb6) (w 0xc4c1c683870406 0x39c00681490286 0x1343d087a30906 0xb0400485750092)))) (q (q (q (w 0x4c155802b0736 0x9c3d380250772 0x892003c02b0006 0x26c05a853f01ee) (w 0x524101876f0396 0xb0401387a7001a 0xac1558003000e 0x5415540078026)) (q (w 0x6c2003c039000e 0x2fc3d584f908a6 0x5400682030396 0x13401387a7000e) (w 0x4c3d181490ede 0xbca004c0270082 0xb04062800d005e 0x4c0038027002a))) (q (q (w 0x1e01380410012 0x10400985750301 0x1f9c3cb868b0b72 0x1eac229805f0dee) (w 0x5241388009000e 0x941cd8385009a 0x1e15580270026 0x35c014400985f6)) (q (w 0x5741168010801f 0x2bc07081690342 0xa3c08b80e50112 0x8e2008c2930066) (w 0x1e2400b8541111a 0x8a43d288690f5a 0xb1406080510546 0x2a403e815b058e))))) (q (q (q (q (w 0x45c00880230106 0x1c019828f000a 0x98406140118526 0x1d643be87ab0fce) (w 0x21a408080c9002e 0x3343d284830f12 0x1eb406080b30222 0xa3c0d080650006)) (q (w 0x55c008879b03fa 0x1c3cf82930046 0x19419380028027 0x4c12586410342) (w 0x4e149802302ae 0x8b419781a102b9 0x5a4005807f022e 0x2bc05180ab0496))) (q (q (w 0x4400980bb0112 0x24b2008c92d0526 0x120c05e87a501e6 0x26dc3b781c70f12) (w 0x1441d9807d0222 0x19441280030f5a 0x55c0d080d302d6 0x8241268099051e)) (q (w 0x4406d805b008e 0xa4c003879b004a 0x20a401a834c8023 0xc6442a815308b6) (w 0x55c0c481330262 0x2c0b780cf00fa 0x209400d801d0766 0x93404280d30032)))) (q (q (q (w 0x109406d805b008e 0xa4c00380250736 0x33443440138022 0x1e43d540158526) (w 0x2f41de86150bfe 0x1ac03980510ede 0xa4c18981a5004a 0x1e942b787a7027a)) (q (w 0x543d083dd06c6 0x1e8c009879f061a 0x79c1498117004a 0x5e0028011120a) (w 0x4c00b80150005 0x1e840718326802b 0x13bc38786df0552 0x91c0a787a509a2))) (q (q (w 0x55c0c48015016e 0xc34149800502de 0x443d180130f3e 0xa4a002c15f004a) (w 0xd2c05e401590d2 0x1e940d1855f0196 0x1e8416383dd06c6 0x840f380150006)) (q (w 0x1904005824b036e 0xa4c012815f000a 0x443d180130f3e 0x93400787aa800b) (w 0x44149800500ea 0x11fc098891a800b 0x38426d8057015a 0x55c08b809f00a6))))))))) (q (q (q (q (q (w 0x21401f800b00fe 0x4414980070156 0x3440334005800a 0x160088293000a) (w 0x1eac3d3844d0549 0x3640ae821701de 0xf40af818509b6 0x1384006879b0142)) (q (w 0x2e43be8025061a 0xa4c0038003000a 0x2e4006813a8023 0x560ce8013800a) (w 0x19043d087890022 0x41c08d811701ea 0x543c440118526 0x41c08d80f50f42))) (q (q (w 0x5ac3d140158526 0x5400586410142 0xa4c08981170022 0x46002800d0f3e) (w 0x56002800d0f3d 0x5e0128359006d 0x3e008800f0279 0x133c18880f10f11)) (q (w 0x3401e80030f42 0xa4c0a787a5000a 0x1134007802301aa 0x15c0ae82730f56) (w 0x2dc32082450342 0x34149813d1132 0x1df40cc80150022 0x1c2007c0050172)))) (q (q (q (w 0x213c3d3874509f2 0x941cd80c70ade 0x1e8c00a800504a2 0x204c07f80248033) (w 0x543d1830d0037 0x1743d0401d804a 0x1e94268801713de 0x664002800d0736)) (q (w 0x13c320807b00d6 0xc340088293001e 0x1eaa00bc025002a 0x740ae844d04e6) (w 0xa4c3d180170346 0x1405c877d002a 0x37a00bc00f00d6 0xc00f88310bee))) (q (q (w 0x240d1805d0016 0x941cd802313de 0x190403d8005001a 0x44149800f009e) (w 0x2444c80168013 0x2600880050526 0x64434806b0035 0x57413987ab089a)) (q (w 0xc3405c877d01c2 0x226401280150f46 0x4400482a1048a 0x1b2005c0050526) (w 0x7b401886c90442 0xb41a7806b0516 0xb1c05e813d0006 0xa8c00581c70ade))))) (q (q (q (w 0x1e6c150829f048a 0x384047800504a2 0xc3400882930012 0x9400a80070f46) (w 0x1e84009823e8017 0xa4c012839b00ba 0x540088005001a 0xa4c070813d0f4a)) (q (w 0xa4c00489ef0022 0xa4a005c00b0f46 0x15d402e400f8542 0x8c09e82910006) (w 0x3c0fe82450016 0x38400680250736 0xa4c00280110012 0xa4c045829c8013))) (q (w 0x2412181850022 0x18c49b400b800a 0x90c007800b0006 0xa4c00280110012) (w 0xc003897e8007 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h48 h59 h61 h79 h80 h87 h95 h97 h112 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have good : Claims4 f s1876070 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1277,(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z349 u87 87),Z1444,(R (R Z2328 u111 111) u125 125),Z3572⟩,⟨Z637,(R u98 Z1739 98),Z2656,Z3765⟩,⟨(R u18 Z986 18),(R u34 Z1910 34),Z2872,Z3925⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1322 82),(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2362,Z3637⟩,⟨Z669,Z1789,Z2700,Z3813⟩,⟨Z1057,(R Z1982 u55 55),Z2922,(R (R Z4024 u23 23) u87 87)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1366 u59 59),Z2223,Z3318⟩,⟨Z522,Z1530,(R u48 Z2446 48),Z3682⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1829 98),Z2755,Z3849⟩,⟨(R u82 Z1113 82),(R u48 Z2028 48),Z2971,Z4075⟩⟩,⟨⟨Z276,Z1413,(R Z2275 u112 112),Z3488⟩,⟨Z569,(R (R Z1574 u15 15) u23 23),Z2594,Z3724⟩,⟨Z926,(R Z1874 u33 33),Z2789,Z3882⟩,⟨Z1227,Z2080,(R Z3016 u114 114),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1286 u81 81),(R u34 Z2131 34),Z3194⟩,⟨(R Z378 u16 16),Z1450,(R u48 Z2332 48),Z3593⟩,⟨(R u79 Z648 79),Z1752,(R Z2671 u50 50),Z3786⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),(R Z2881 u55 55),(R (R Z3943 u23 23) u87 87)⟩⟩,⟨⟨Z141,(R u82 Z1329 82),(R Z2191 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z460,Z1506,Z2374,Z3644⟩,⟨(R Z694 u16 16),(R Z1794 u97 97),(R (R Z2722 u55 55) u61 61),Z3828⟩,⟨(R (R Z1072 u81 81) u87 87),Z1997,(R (R Z2938 u59 59) u61 61),(R (R Z4031 u23 23) u87 87)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1389 u95 95) u123 123),(R u48 Z2230 48),Z3327⟩,⟨(R u79 Z544 79),Z1536,(R u48 (R Z2459 u16 16) 48),Z3688⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1840 98),Z2762,Z3860⟩,⟨Z1126,Z2043,(R Z2989 u50 50),Z4110⟩⟩,⟨⟨(R Z296 u66 66),Z1424,Z2285,Z3495⟩,⟨(R Z591 u16 16),(R Z1631 u16 16),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨Z952,Z1887,(R Z2802 u114 114),Z3886⟩,⟨Z1239,(R Z2089 u33 33),Z3086,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1299 18),(R u98 Z2145 98),(R Z3201 u61 61)⟩,⟨(R u1 Z423 1),(R Z1471 u61 61),Z2339,Z3614⟩,⟨Z654,Z1765,Z2683,Z3794⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R u119 Z2889 119),Z3951⟩⟩,⟨⟨Z174,Z1341,Z2198,(R u63 Z3268 63)⟩,⟨(R Z509 u66 66),Z1514,(R Z2379 u112 112),Z3656⟩,⟨(R u80 Z713 80),(R u34 Z1802 34),(R u119 Z2729 119),Z3833⟩,⟨(R u18 Z1083 18),Z2011,(R (R Z2959 u123 123) u125 125),Z4045⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R u48 Z2240 48),Z3337⟩,⟨(R u79 Z550 79),Z1545,Z2499,Z3706⟩,⟨(R u80 Z820 80),Z1854,Z2773,Z3868⟩,⟨Z1201,Z2064,Z2994,Z4132⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1428,(R Z2302 u61 61),Z3505⟩,⟨Z611,(R u80 Z1649 80),(R u119 Z2633 119),Z3756⟩,⟨Z970,Z1898,(R u127 (R u119 Z2837 119) 127),Z3902⟩,⟨Z1254,Z2102,(R Z3094 u59 59),Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1308 18),(R u98 Z2154 98),Z3223⟩,⟨(R u65 Z440 65),Z1490,(R u48 Z2344 48),Z3620⟩,⟨(R u79 Z659 79),Z1777,(R Z2694 u114 114),Z3803⟩,⟨Z1023,Z1955,Z2898,(R (R Z4018 u23 23) u87 87)⟩⟩,⟨⟨(R Z193 u66 66),Z1358,(R (R Z2217 u111 111) u123 123),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z515,Z1520,(R u63 (R u48 Z2390 48) 63),Z3670⟩,⟨(R u80 (R u79 Z752 79) 80),Z1824,(R u119 Z2738 119),Z3840⟩,⟨(R u82 Z1103 82),(R u48 Z2019 48),Z2965,Z4067⟩⟩,⟨⟨Z244,Z1404,Z2257,Z3399⟩,⟨(R u79 Z556 79),Z1552,Z2525,Z3718⟩,⟨(R u82 Z907 82),Z1866,Z2782,Z3876⟩,⟨Z1223,Z2070,Z3003,Z1223⟩⟩,⟨⟨Z333,Z1436,Z2320,Z3546⟩,⟨Z625,(R u34 Z1723 34),Z2652,Z3761⟩,⟨(R u18 Z974 18),(R Z1903 u97 97),(R u127 (R u119 Z2849 119) 127),Z3908⟩,⟨Z1265,(R Z2112 u97 97),Z3113,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1280,(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z353,Z1446,Z2329,Z3575⟩,⟨(R Z639 u15 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2664,Z3773⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),Z2875,Z3929⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),(R u98 Z2163 98),(R u63 Z3235 63)⟩,⟨(R u65 Z450 65),Z1500,Z2363,Z3639⟩,⟨Z671,Z1790,Z2706,Z3823⟩,⟨Z1058,(R Z1983 u55 55),(R (R Z2933 u59 59) u61 61),(R (R Z4028 u23 23) u87 87)⟩⟩,⟨⟨(R u1 Z211 1),Z1369,(R u48 Z2224 48),Z3319⟩,⟨Z528,Z1533,(R u48 Z2456 48),Z3683⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1836 98),Z2756,Z3854⟩,⟨(R u82 Z1115 82),(R u48 Z2031 48),Z2972,Z4076⟩⟩,⟨⟨Z281,Z1414,Z2276,Z3489⟩,⟨(R Z587 u16 16),Z1606,Z2597,Z3733⟩,⟨Z937,(R Z1877 u33 33),Z2793,Z3883⟩,⟨Z1228,Z2083,(R Z3017 u114 114),Z1228⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1288,(R u34 Z2134 34),(R Z3198 u61 61)⟩,⟨(R Z379 u16 16),Z1452,(R u48 Z2333 48),Z3596⟩,⟨Z651,Z1754,(R Z2673 u50 50),Z3787⟩,⟨(R u82 Z1007 82),Z1929,(R Z2883 u55 55),Z3946⟩⟩,⟨⟨Z146,(R u82 Z1331 82),(R Z2193 u59 59),(R u63 Z3265 63)⟩,⟨Z471,Z1508,Z2375,Z3649⟩,⟨(R Z695 u16 16),(R Z1795 u97 97),(R (R Z2724 u55 55) u61 61),Z3829⟩,⟨Z1076,(R u119 Z2000 119),Z2947,(R (R Z4032 u23 23) u87 87)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1390 u95 95) u123 123),Z2232,Z3328⟩,⟨(R u79 Z545 79),Z1539,(R u48 (R Z2460 u16 16) 48),Z3697⟩,⟨(R u80 Z814 80),(R u98 Z1841 98),Z2763,Z3861⟩,⟨Z1182,Z2044,(R Z2990 u50 50),Z4114⟩⟩,⟨⟨Z300,Z1425,(R Z2297 u61 61),Z3496⟩,⟨(R u80 Z597 80),(R Z1632 u16 16),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨Z963,Z1888,(R Z2804 u114 114),Z3895⟩,⟨Z1242,Z2091,Z3091,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1302 18),(R u98 Z2148 98),Z3220⟩,⟨(R u1 Z424 1),(R Z1472 u61 61),(R u48 Z2341 48),Z3615⟩,⟨(R u79 Z656 79),Z1766,Z2690,Z3799⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R u119 Z2891 119),Z3956⟩⟩,⟨⟨Z176,Z1342,Z2200,(R u63 Z3269 63)⟩,⟨(R Z510 u66 66),Z1515,(R Z2381 u112 112),Z3661⟩,⟨Z716,(R u34 Z1803 34),(R u119 Z2730 119),Z3835⟩,⟨(R u18 Z1087 18),(R u48 Z2013 48),(R (R Z2960 u123 123) u125 125),Z4053⟩⟩,⟨⟨(R u65 Z237 65),Z1400,(R u48 Z2242 48),Z3339⟩,⟨(R u79 Z551 79),Z1546,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3708⟩,⟨(R (R u80 Z829 80) u112 112),Z1855,(R Z2778 u50 50),Z3873⟩,⟨Z1202,Z2065,Z2995,Z4159⟩⟩,⟨⟨(R u79 Z328 79),Z1429,Z2307,Z3517⟩,⟨Z615,(R (R Z1654 u95 95) u128 128),(R u119 Z2639 119),Z3758⟩,⟨(R u18 Z971 18),(R Z1899 u97 97),(R u127 (R u119 Z2840 119) 127),Z3903⟩,⟨(R Z1256 u17 17),Z2103,(R Z3096 u59 59),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1311,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),(R u48 Z2345 48),Z3632⟩,⟨(R u79 Z660 79),Z1779,(R Z2696 u114 114),Z3806⟩,⟨Z1043,Z1958,(R Z2911 u128 128),(R (R Z4019 u23 23) u87 87)⟩⟩,⟨⟨Z194,(R Z1363 u59 59),(R (R Z2219 u111 111) u123 123),(R u63 Z3273 63)⟩,⟨Z516,Z1527,(R u63 Z2394 63),Z3672⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1826 98),(R u119 Z2739 119),Z3841⟩,⟨(R u82 Z1107 82),(R u48 Z2020 48),Z2966,Z4068⟩⟩,⟨⟨Z249,Z1407,Z2258,Z3439⟩,⟨(R u79 Z557 79),(R u63 Z1557 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3719⟩,⟨(R u82 Z910 82),Z1867,Z2783,Z3878⟩,⟨Z1224,Z2074,Z3004,Z1224⟩⟩,⟨⟨(R u79 Z335 79),Z1438,(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨Z626,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2653,Z3762⟩,⟨(R u18 Z981 18),(R Z1904 u97 97),(R u119 (R Z2855 u87 87) 119),Z3914⟩,⟨Z1268,(R Z2114 u97 97),Z3117,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u81 81),(R u34 Z2125 34),(R Z3123 u128 128)⟩,⟨Z359,Z1447,(R u48 Z2330 48),Z3579⟩,⟨(R u79 Z646 79),Z1746,Z2665,Z3774⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z2878,Z3930⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1325 82),Z2170,(R u63 Z3236 63)⟩,⟨(R u65 Z452 65),Z1503,Z2364,Z3641⟩,⟨(R Z692 u16 16),Z1792,Z2707,Z3826⟩,⟨Z1069,(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61),(R (R Z4029 u23 23) u87 87)⟩⟩,⟨⟨(R u1 Z212 1),Z1370,(R u48 Z2228 48),Z3321⟩,⟨Z541,Z1534,(R u48 (R Z2457 u16 16) 48),Z3684⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1837 98),Z2757,Z3858⟩,⟨(R u82 Z1119 82),Z2040,Z2977,Z4078⟩⟩,⟨⟨(R Z294 u66 66),Z1421,Z2281,Z3491⟩,⟨(R Z588 u16 16),(R Z1629 u16 16),Z2598,Z3735⟩,⟨(R (R Z938 u17 17) u23 23),Z1880,Z2794,Z3884⟩,⟨(R Z1231 u87 87),(R Z2086 u33 33),Z3071,(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),(R u34 Z2137 34),(R Z3199 u61 61)⟩,⟨Z402,Z1464,Z2335,Z3606⟩,⟨Z652,Z1763,Z2678,Z3789⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),(R Z2884 u55 55),Z3949⟩⟩,⟨⟨Z158,(R u82 Z1332 82),(R Z2195 u59 59),(R u63 Z3266 63)⟩,⟨Z472,Z1510,(R Z2377 u112 112),Z3651⟩,⟨(R Z697 u16 16),Z1799,(R (R Z2726 u55 55) u61 61),Z3830⟩,⟨(R u18 Z1077 18),(R u119 Z2003 119),Z2948,(R (R Z4033 u23 23) u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),Z2233,Z3333⟩,⟨Z547,Z1541,(R u48 (R Z2461 u16 16) 48),Z3703⟩,⟨(R u80 Z815 80),Z1850,Z2767,Z3863⟩,⟨Z1197,Z2047,(R Z2991 u50 50),Z4118⟩⟩,⟨⟨Z304,Z1426,(R Z2299 u61 61),Z3500⟩,⟨(R u80 Z598 80),(R u80 Z1644 80),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨(R (R Z965 u81 81) u87 87),Z1892,(R Z2805 u114 114),Z3896⟩,⟨Z1248,Z2093,(R Z3092 u59 59),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),(R u98 Z2151 98),Z3221⟩,⟨(R u1 Z426 1),Z1478,(R u48 Z2342 48),Z3617⟩,⟨(R u79 Z657 79),(R Z1768 u33 33),Z2691,Z3800⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R u119 Z2892 119),Z3960⟩⟩,⟨⟨Z186,Z1346,Z2205,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z511 u66 66),Z1516,(R u63 (R u48 Z2385 48) 63),Z3665⟩,⟨Z722,(R u34 Z1813 34),Z2733,Z3837⟩,⟨(R u18 Z1089 18),Z2014,(R (R Z2961 u123 123) u125 125),Z4060⟩⟩,⟨⟨(R u65 Z238 65),Z1401,Z2252,Z3341⟩,⟨Z554,Z1547,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3710⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1860,(R Z2779 u50 50),Z3874⟩,⟨(R Z1203 u23 23),Z2067,Z2997,Z4163⟩⟩,⟨⟨Z330,Z1430,Z2309,Z3519⟩,⟨Z618,(R u34 Z1719 34),(R Z2644 u123 123),Z3759⟩,⟨(R u18 Z972 18),(R Z1900 u97 97),(R u127 (R u119 Z2843 119) 127),Z3906⟩,⟨(R Z1260 u17 17),Z2106,Z3111,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1316 82),(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),Z2354,Z3633⟩,⟨Z663,Z1780,(R Z2697 u114 114),Z3808⟩,⟨(R (R Z1044 u17 17) u23 23),Z1959,Z2912,(R (R Z4022 u23 23) u87 87)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1364 u59 59),(R (R Z2221 u111 111) u123 123),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z520,Z1528,(R u63 Z2396 63),Z3675⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1827 98),(R Z2751 u125 125),Z3847⟩,⟨(R u82 Z1108 82),Z2021,Z2968,Z4073⟩⟩,⟨⟨Z261,Z1410,Z2259,Z3445⟩,⟨Z558,(R u63 Z1560 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3721⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,Z2787,Z3880⟩,⟨Z1225,Z2076,(R Z3013 u114 114),Z1225⟩⟩,⟨⟨(R u79 Z341 79),Z1439,(R (R Z2325 u111 111) u125 125),Z3561⟩,⟨Z627,(R u98 Z1735 98),Z2654,Z3763⟩,⟨(R u18 Z983 18),Z1905,Z2859,(R (R Z3922 u23 23) u87 87)⟩,⟨Z1273,(R Z2115 u97 97),(R (R Z3118 u123 123) u128 128),Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1285 u81 81),(R u34 Z2128 34),Z3177⟩,⟨Z365,Z1449,(R u48 Z2331 48),Z3591⟩,⟨(R u79 Z647 79),Z1751,(R Z2670 u50 50),Z3784⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R Z2880 u55 55),Z3938⟩⟩,⟨⟨Z139,(R u82 Z1328 82),Z2172,(R u63 Z3246 63)⟩,⟨Z455,Z1504,Z2365,Z3642⟩,⟨(R Z693 u16 16),(R Z1793 u97 97),(R (R Z2721 u55 55) u61 61),Z3827⟩,⟨(R (R Z1071 u81 81) u87 87),(R u119 Z1996 119),(R (R Z2935 u59 59) u61 61),(R (R Z4030 u23 23) u87 87)⟩⟩,⟨⟨(R u1 Z213 1),Z1381,(R u48 Z2229 48),Z3325⟩,⟨Z542,Z1535,(R u48 (R Z2458 u16 16) 48),Z3686⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1839 98),Z2761,Z3859⟩,⟨(R u82 Z1120 82),Z2041,Z2978,Z4104⟩⟩,⟨⟨(R Z295 u66 66),Z1423,Z2283,Z3493⟩,⟨(R Z590 u16 16),(R Z1630 u16 16),Z2604,Z3737⟩,⟨Z951,Z1886,Z2799,Z3885⟩,⟨Z1235,(R Z2088 u33 33),Z3085,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1297 18),Z2140,(R Z3200 u61 61)⟩,⟨(R u1 Z421 1),(R Z1470 u61 61),Z2337,Z3613⟩,⟨Z653,Z1764,Z2682,Z3791⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R u119 Z2886 119),Z3950⟩⟩,⟨⟨Z159,Z1337,(R Z2196 u59 59),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z507 u66 66),Z1513,(R Z2378 u112 112),Z3654⟩,⟨(R u80 Z701 80),(R u34 Z1801 34),(R u119 Z2727 119),Z3831⟩,⟨(R u18 Z1081 18),(R Z2006 u111 111),Z2958,Z4034⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R u48 Z2235 48),Z3335⟩,⟨Z548,Z1542,Z2488,Z3704⟩,⟨(R u80 Z817 80),Z1852,Z2768,Z3866⟩,⟨Z1200,(R Z2062 u112 112),Z2992,Z4122⟩⟩,⟨⟨Z307,Z1427,(R Z2300 u61 61),Z3503⟩,⟨(R u80 Z610 80),(R u80 Z1646 80),(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨(R (R Z966 u81 81) u87 87),Z1893,(R u127 (R u119 Z2834 119) 127),(R (R Z3900 u23 23) u87 87)⟩,⟨Z1251,Z2096,(R Z3093 u59 59),Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1306 18),(R u98 Z2152 98),Z3222⟩,⟨(R u65 Z437 65),Z1479,(R u48 Z2343 48),Z3619⟩,⟨(R u79 Z658 79),(R Z1770 u33 33),Z2693,Z3801⟩,⟨Z1021,(R u98 Z1948 98),Z2897,(R (R Z4017 u23 23) u87 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1349,Z2211,(R u63 Z3271 63)⟩,⟨Z512,Z1519,(R u63 (R u48 Z2388 48) 63),Z3668⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1815 34),Z2736,Z3839⟩,⟨(R u18 Z1094 18),(R u48 Z2016 48),(R (R Z2964 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u65 Z239 65),Z1402,Z2253,Z3385⟩,⟨(R u79 Z555 79),Z1551,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3716⟩,⟨(R u82 Z906 82),Z1862,Z2781,Z3875⟩,⟨Z1222,Z2068,Z2998,Z1222⟩⟩,⟨⟨(R u79 Z331 79),Z1433,Z2311,Z3524⟩,⟨Z624,(R u34 Z1720 34),Z2647,Z3760⟩,⟨(R u18 Z973 18),(R Z1901 u97 97),(R u127 (R u119 Z2846 119) 127),Z3907⟩,⟨Z1262,Z2109,Z3112,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1319 82),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z2361,Z3635⟩,⟨Z664,Z1781,(R Z2699 u114 114),Z3810⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z1979 u55 55),Z2920,(R (R Z4023 u23 23) u87 87)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1365 u59 59),(R (R Z2222 u111 111) u123 123),Z3317⟩,⟨Z521,Z1529,(R u63 Z2399 63),Z3680⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1828 98),Z2753,Z3848⟩,⟨(R u82 Z1109 82),(R u48 Z2025 48),Z2969,Z4074⟩⟩,⟨⟨Z262,Z1412,(R Z2271 u112 112),Z3458⟩,⟨Z562,(R u63 Z1566 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3722⟩,⟨Z917,Z1872,Z2788,Z3881⟩,⟨Z1226,Z2077,(R Z3015 u114 114),Z1226⟩⟩,⟨⟨(R u79 Z344 79),Z1440,(R (R Z2326 u111 111) u125 125),Z3569⟩,⟨Z628,(R u98 Z1736 98),Z2655,Z3764⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2871,Z3924⟩,⟨Z1274,(R Z2116 u97 97),(R (R Z3119 u123 123) u128 128),Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
