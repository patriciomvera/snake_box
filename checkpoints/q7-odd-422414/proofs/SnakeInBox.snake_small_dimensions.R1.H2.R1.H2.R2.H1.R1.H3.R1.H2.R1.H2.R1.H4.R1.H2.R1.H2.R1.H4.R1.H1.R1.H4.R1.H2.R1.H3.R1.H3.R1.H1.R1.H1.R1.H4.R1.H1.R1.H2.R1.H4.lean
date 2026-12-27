import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 286739) (lf 11216124826914660876304) (lf 893029) (lf 138548935098396)) (node (lf 11879456905) (lf 1532063) (lf 2072819) (lf 133053121708086)) (node (lf 85232590957988797898440714) (lf 1695823) (lf 3522875) (lf 85232590957988797898440714)) (node (lf 123705863905425) (lf 14430126230) (lf 3473779) (lf 123705863905425))) (node (node (lf 11208417415) (lf 434227) (lf 59930565173291) (lf 138549069316126)) (node (lf 7748434236364146507923) (lf 1736908) (lf 8658067553) (lf 15704342595)) (node (lf 8043618172539944263818) (lf 16175079629) (lf 3359055) (lf 8043618172539944263818)) (node (lf 1482921) (lf 12765570287955625000986) (lf 3539327) (lf 1482921))) (node (node (lf 13624270987) (lf 450585) (lf 68726792478797) (lf 15436374118)) (node (lf 118207768879251) (lf 126457663250566) (lf 3547567) (lf 126458199326806)) (node (lf 10551960966121102950414) (lf 102158438020455122562727954) (lf 3178845) (lf 10551960966121102950414)) (node (lf 1450153) (lf 53332555767837) (lf 131951059927056) (lf 1450153))) (node (node (lf 96216999387275) (lf 4094124061) (lf 1135039063399170220) (lf 1425509)) (node (lf 87971199107220) (lf 120410416439435) (lf 3309863) (lf 133055940280416)) (node (lf 6509830175) (lf 5973385299) (lf 3359083) (lf 6509830175)) (node (lf 7315365933) (lf 1843297) (lf 131951596797976) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 1466419) (lf 196819494158374) (lf 100066161770526)) (node (lf 3422740499) (lf 102266796621982) (lf 2072789) (lf 117660227125306)) (node (lf 102814874558611) (lf 1504253957890457614) (lf 3522881) (lf 102814874558611)) (node (lf 352291) (lf 53332287348821) (lf 3187075) (lf 352291))) (node (node (lf 92919001391241) (lf 1499191) (lf 1630361895557480490) (lf 12215148598)) (node (lf 954862087519248530) (lf 56629748359175) (lf 1056865) (lf 117661569302606)) (node (lf 86322065875085) (lf 131956429406412) (lf 3490127) (lf 86322065875085)) (node (lf 56628540153895) (lf 14698561738) (lf 9663963152) (lf 56628540153895))) (node (node (lf 86321394720907) (lf 33539064487963) (lf 62129722466349) (lf 16107462768)) (node (lf 118207768879239) (lf 50033081294923) (lf 3293467) (lf 138552827412566)) (node (lf 10805829783) (lf 133605361361107) (lf 3375457) (lf 10805829783)) (node (lf 58827831861259) (lf 105181121517887267174711324) (lf 86871619387416) (lf 58827831861259))) (node (node (lf 113809185431687) (lf 68723570860061) (lf 1657395039200706608) (lf 16241770610)) (node (lf 1269787) (lf 1053955576194228362) (lf 3211569) (lf 16107044965)) (node (lf 2214797329) (lf 1745045) (lf 3244397) (lf 2214797329)) (node (lf 12684992653) (lf 12987084341976450695200) (lf 10940022812) (lf 12684992653)))) (node (node (node (lf 89070240874630) (lf 63225878470707) (lf 15503777959) (lf 117658348077086)) (node (lf 10403094675) (lf 401441) (lf 1711438235534458972) (lf 126456320278586)) (node (lf 120409073885339) (lf 113813078204559) (lf 3293509) (lf 120409073885339)) (node (lf 1400995) (lf 53332287332377) (lf 3416479) (lf 1400995))) (node (node (lf 2885804043) (lf 30239992635415) (lf 129758144512170) (lf 13825761358)) (node (lf 47832447000599) (lf 56630687883271) (lf 3227907) (lf 126457662455886)) (node (lf 846764701413228684) (lf 1728595) (lf 3342675) (lf 846764701413228684)) (node (lf 127005875298439) (lf 120410617757850) (lf 102264245534736) (lf 127005875298439))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 139104396091627) (lf 16912769148)) (node (lf 118208171532423) (lf 99740291179273090748661770) (lf 3473695) (lf 128657491050586)) (node (lf 1318945) (lf 120410953375891) (lf 3514795) (lf 1318945)) (node (lf 129204361715851) (lf 6510338127) (lf 102264782405656) (lf 129204361715851))) (node (node (lf 113810124955787) (lf 139100906021037) (lf 63228563054643) (lf 113261912113206)) (node (lf 50029859676187) (lf 7315497035) (lf 3424567) (lf 131956831289446)) (node (lf 88521357631633) (lf 48934106488855) (lf 3375473) (lf 88521357631633)) (node (lf 11745452175) (lf 63229100089443) (lf 113260167282716) (lf 11745452175)))) (node (node (node (lf 4764852231) (lf 133602945163411) (lf 1974441) (lf 126454441230366)) (node (lf 14161207443) (lf 680003) (lf 16980476092) (lf 138550948364346)) (node (lf 120409073868947) (lf 13893214353) (lf 3342663) (lf 120409073868947)) (node (lf 1384611) (lf 51133398278219) (lf 3408255) (lf 1384611))) (node (node (lf 10403029131) (lf 12282290327) (lf 1941613) (lf 14631067738)) (node (lf 30238650327047) (lf 127008023109831) (lf 3350935) (lf 138552290541646)) (node (lf 18144022421519) (lf 63227757748243) (lf 3178841) (lf 18144022421519)) (node (lf 1384489) (lf 68725987057755) (lf 123154966773776) (lf 1384489))) (node (node (lf 43432789794827) (lf 12550758555) (lf 139104127639725) (lf 13825851470)) (node (lf 7896026205551422750854) (lf 129207314784459) (lf 3195173) (lf 15033213024)) (node (lf 2214846489) (lf 981902380739747986) (lf 3342691) (lf 2214846489)) (node (lf 4094009387) (lf 6376087583) (lf 123155503644696) (lf 4094009387))) (node (node (lf 113811198828687) (lf 851282596235411612) (lf 1666395090623021106) (lf 12214640694)) (node (lf 32437673615371) (lf 13758980237) (lf 3391803) (lf 138554169589866)) (node (lf 123705863954577) (lf 12617996333166656798742) (lf 3539313) (lf 123705863954577)) (node (lf 7583703085) (lf 128658297348258) (lf 126454307012636) (lf 7583703085))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524526737) (lf 1892455) (lf 10603487262)) (node (lf 6493974569610265067656) (lf 1499311) (lf 1990869) (lf 138550679928886)) (node (lf 87421711769747) (lf 43435743043599) (lf 3350935) (lf 87421711769747)) (node (lf 725166411895472272) (lf 118211594469526) (lf 3539315) (lf 725166411895472272))) (node (node (lf 13355901063) (lf 1482931) (lf 1630362445917470794) (lf 1425443)) (node (lf 86321931657363) (lf 1630279) (lf 1056893) (lf 16107044931)) (node (lf 8043618172539877081226) (lf 15101173905) (lf 3408207) (lf 8043618172539877081226)) (node (lf 1482925) (lf 12765570287955624935450) (lf 83572547584016) (lf 1482925))) (node (node (lf 11476885643) (lf 1405152774043533336) (lf 68726792478765) (lf 15704342563)) (node (lf 87421443301511) (lf 126458200121478) (lf 3383707) (lf 128657222615126)) (node (lf 10551960965571011592206) (lf 120410953392339) (lf 3244381) (lf 10551960965571011592206)) (node (lf 1384585) (lf 68725987057741) (lf 133050571571216) (lf 1384585))) (node (node (lf 113809185431691) (lf 8389107771) (lf 1974385) (lf 15436464230)) (node (lf 84122707067016) (lf 129206509461643) (lf 3162411) (lf 138553498501216)) (node (lf 2214830105) (lf 6241853525) (lf 3391851) (lf 2214830105)) (node (lf 12684992683) (lf 53332555800609) (lf 133051108442136) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 1612345298024710182) (lf 102265185058846)) (node (lf 5570224147) (lf 499761) (lf 2072757) (lf 119859250413626)) (node (lf 120407060603027) (lf 1504253957890424846) (lf 3547567) (lf 120407060603027)) (node (lf 417827) (lf 48934106603545) (lf 3219847) (lf 417827))) (node (node (lf 92368641532038) (lf 3691405351) (lf 130307900137643) (lf 12482723875)) (node (lf 1237015) (lf 56630687948871) (lf 3162371) (lf 119860592590926)) (node (lf 103914386186381) (lf 123159128408208) (lf 3539279) (lf 103914386186381)) (node (lf 56628540137479) (lf 120410617757850) (lf 10939924496) (lf 56628540137479))) (node (node (lf 95118293082253) (lf 32439015923739) (lf 110016382146554406048989228) (lf 16241279011)) (node (lf 118209782161559) (lf 58829979639883) (lf 3359007) (lf 123159932829786)) (node (lf 10805829775) (lf 120410819158163) (lf 3408225) (lf 10805829775)) (node (lf 10994520700901422022666) (lf 105181121531399715324264476) (lf 10939990040) (lf 10994520700901422022666))) (node (node (lf 96217938927759) (lf 8389107765) (lf 202318730371120) (lf 16912859260)) (node (lf 17044376608787) (lf 1053962173263995018) (lf 3244337) (lf 16241279077)) (node (lf 6509830169) (lf 1761367) (lf 3309933) (lf 6509830169)) (node (lf 15906349229) (lf 12987084341976450662432) (lf 11678220316) (lf 15906349229)))) (node (node (node (lf 1105927) (lf 63225610002451) (lf 127008761233574) (lf 119857371365406)) (node (lf 14161191059) (lf 1441222253529661472) (lf 1711438235534458940) (lf 128655343566906)) (node (lf 120407194820755) (lf 113813011087502) (lf 3342661) (lf 120407194820755)) (node (lf 1466531) (lf 53332287234073) (lf 3473789) (lf 1466531))) (node (node (lf 5033287691) (lf 1396146124410372118) (lf 1062978719843958954) (lf 14362001443)) (node (lf 30238650327059) (lf 98530627489893313900199942) (lf 3260675) (lf 128656685744206)) (node (lf 846763051944411276) (lf 50033618231379) (lf 3359063) (lf 846763051944411276)) (node (lf 6715398561535624495238) (lf 120410617757850) (lf 113259361976336) (lf 6715398561535624495238))) (node (node (lf 17043571204107) (lf 1414163272302936090) (lf 132507057873101) (lf 12215238710)) (node (lf 118209782210711) (lf 99740291233316286277107722) (lf 3490079) (lf 131956025983066)) (node (lf 18144022470681) (lf 133605092909203) (lf 3539297) (lf 18144022470681)) (node (lf 6862972516324592599178) (lf 6510338079) (lf 113259898847256) (lf 6862972516324592599178))) (node (node (lf 113811198697611) (lf 139100906021021) (lf 203417369460818) (lf 117659958689846)) (node (lf 50031738724379) (lf 7315628109) (lf 3522871) (lf 138553901154406)) (node (lf 123705863954589) (lf 12617996333166656897094) (lf 3408241) (lf 123705863954589)) (node (lf 792729753094504590) (lf 106993846205060452603936802) (lf 117658213859356) (lf 792729753094504590)))) (node (node (node (lf 4764917767) (lf 133603213598867) (lf 16108011688) (lf 128653464518686)) (node (lf 12013756563) (lf 811075) (lf 1056863) (lf 14362001475)) (node (lf 120409073868939) (lf 16175079631) (lf 3162443) (lf 120409073868939)) (node (lf 1417379) (lf 51133398212635) (lf 3441023) (lf 1417379))) (node (node (lf 13624254603) (lf 100617260679318) (lf 68727060930667) (lf 15033172003)) (node (lf 47830836371463) (lf 118211393151111) (lf 3449251) (lf 119861129461846)) (node (lf 17044242358287) (lf 63228026183699) (lf 3359067) (lf 17044242358287)) (node (lf 335911) (lf 53332555816989) (lf 9664503824) (lf 335911))) (node (node (lf 43432789794823) (lf 1548349) (lf 130307900154029) (lf 14362722390)) (node (lf 84122774184073) (lf 120410282221707) (lf 3227941) (lf 126458870415456)) (node (lf 53328528793625) (lf 1089988771796639890) (lf 3359079) (lf 53328528793625)) (node (lf 7315234859) (lf 6376054863) (lf 10201374744) (lf 7315234859))) (node (node (lf 1187857) (lf 1135011022429913260) (lf 16309313747) (lf 126456051843126)) (node (lf 50029859659787) (lf 1941709) (lf 3440955) (lf 133057014022256)) (node (lf 88521223381137) (lf 12617996332616565440534) (lf 3359091) (lf 88521223381137)) (node (lf 3288670225) (lf 133056343859362) (lf 128653330300956) (lf 3288670225))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 196819494387782) (lf 10940039198)) (node (lf 1204243) (lf 1499295) (lf 1990837) (lf 12482797626)) (node (lf 87421711769739) (lf 1504253957890457670) (lf 3375425) (lf 87421711769739)) (node (lf 1008894837821505680) (lf 14430027926) (lf 3252619) (lf 1008894837821505680))) (node (node (lf 84122371432583) (lf 1548469) (lf 1630362445917470762) (lf 1425571)) (node (lf 99516339658901) (lf 47834058006599) (lf 8657969249) (lf 16241279043)) (node (lf 1286173) (lf 16174915729) (lf 3440975) (lf 1286173)) (node (lf 98967590600866) (lf 12765570287405265141786) (lf 85771570872336) (lf 98967590600866))) (node (node (lf 13624369291) (lf 1531963) (lf 68727060930637) (lf 15704809578)) (node (lf 100615985504407) (lf 5973286983) (lf 3244303) (lf 131955757547606)) (node (lf 88521357615255) (lf 133605092925651) (lf 3342685) (lf 88521357615255)) (node (lf 1400875) (lf 53332555702301) (lf 138548129792016) (lf 1400875))) (node (node (lf 87420906365063) (lf 68723570860085) (lf 202318730371180) (lf 15704899690)) (node (lf 87971199107208) (lf 129207314768011) (lf 3244331) (lf 15435874405)) (node (lf 2214830097) (lf 1745107) (lf 3457387) (lf 2214830097)) (node (lf 15906218155) (lf 12987084341976450695256) (lf 138548666662936) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 63225878454323) (lf 15504007367) (lf 10603749406)) (node (lf 3422773267) (lf 499745) (lf 138554707181748) (lf 123157785346106)) (node (lf 102814874558603) (lf 13893198023) (lf 3178821) (lf 102814874558603)) (node (lf 811043) (lf 53332287348809) (lf 3375485) (lf 811043))) (node (node (lf 1138699) (lf 3691405335) (lf 129207851638955) (lf 12483584058)) (node (lf 30238650343447) (lf 47834057990151) (lf 3187075) (lf 123159127523406)) (node (lf 720662262378037388) (lf 131955221430416) (lf 3162451) (lf 720662262378037388)) (node (lf 10847144904496058220550) (lf 14698561690) (lf 11678122000) (lf 10847144904496058220550))) (node (node (lf 112710479126669) (lf 11584825526706189451290) (lf 110016824868412175078228012) (lf 16241680498)) (node (lf 118208171532435) (lf 50033081278475) (lf 3408159) (lf 14630559834)) (node (lf 10671546511) (lf 133604958691475) (lf 3473761) (lf 10671546511)) (node (lf 10994736873683535806474) (lf 6510338139) (lf 11678187544) (lf 10994736873683535806474))) (node (node (lf 113810124972175) (lf 8389107757) (lf 1974509) (lf 102266795671606)) (node (lf 17044376608779) (lf 1679437) (lf 3326259) (lf 16912449637)) (node (lf 6509830161) (lf 48934106587207) (lf 3342701) (lf 6509830161)) (node (lf 15906218125) (lf 1843360) (lf 100066027552796) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 63225878437907) (lf 1974503) (lf 123155906297886)) (node (lf 10403111059) (lf 581699) (lf 1711438235534327868) (lf 131953878499386)) (node (lf 120407194820747) (lf 15101190349) (lf 3162439) (lf 120407194820747)) (node (lf 1859747) (lf 12691760790363645214744) (lf 3359103) (lf 1859747))) (node (node (lf 2885902347) (lf 12282388647) (lf 129758144315562) (lf 14362632278)) (node (lf 47830836371475) (lf 98531217785703672605851654) (lf 3293443) (lf 131955220676686)) (node (lf 846764701413179532) (lf 63228026216531) (lf 3424599) (lf 846764701413179532)) (node (lf 8486285992611741450374) (lf 53332555817045) (lf 117657408552976) (lf 8486285992611741450374))) (node (node (lf 17043571204103) (lf 1414162721943142426) (lf 132507057873069) (lf 12483674170)) (node (lf 118209782145159) (lf 120410416455883) (lf 3522847) (lf 133055537627226)) (node (lf 2214846493) (lf 133605361344659) (lf 3162467) (lf 2214846493)) (node (lf 1417261) (lf 6376087639) (lf 117657945423896) (lf 1417261))) (node (node (lf 113810124955783) (lf 139100905971869) (lf 203417369460786) (lf 119858981978166)) (node (lf 32437673615379) (lf 1679563) (lf 3211577) (lf 131957099724906)) (node (lf 88521357598865) (lf 103366625961301253300994070) (lf 3457393) (lf 88521357598865)) (node (lf 1450033) (lf 106994141370980030466244642) (lf 119857237147676) (lf 1450033)))) (node (node (node (lf 4765048839) (lf 6863008549520194945170) (lf 1925227) (lf 131951999451166)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 25636634718) (lf 14630469699)) (node (lf 6862900449933387776138) (lf 15101190289) (lf 3244363) (lf 6862900449933387776138)) (node (lf 1482915) (lf 50033349713947) (lf 3473791) (lf 1482915))) (node (node (lf 10403045515) (lf 450613) (lf 62129722712141) (lf 15033720928)) (node (lf 47832447049751) (lf 127007486173319) (lf 3482023) (lf 123159664394326)) (node (lf 10551960966121102983190) (lf 102157552558725185994768402) (lf 3391835) (lf 10551960966121102983190)) (node (lf 401449) (lf 68725718605853) (lf 126453501706256) (lf 401449))) (node (node (lf 9961593089371192508422) (lf 4094124085) (lf 139104396091565) (lf 14631157850)) (node (lf 720660063086346376) (lf 129206375243915) (lf 3309861) (lf 128657893703776)) (node (lf 2214846481) (lf 1089990970819895442) (lf 3424615) (lf 2214846481)) (node (lf 4094042157) (lf 6376054815) (lf 126454038577176) (lf 4094042157))) (node (node (lf 9731956877) (lf 1532087) (lf 16309182643) (lf 128655075131446)) (node (lf 50031738740763) (lf 1679501) (lf 3473723) (lf 138554572243056)) (node (lf 123705863938201) (lf 118211661586583) (lf 3391859) (lf 123705863938201)) (node (lf 7583703081) (lf 133056612294818) (lf 131951865233436) (lf 7583703081))))) (node (node (node (node (lf 1204359) (lf 1080961229026328744) (lf 196819494387750) (lf 11678236702)) (node (lf 1812127763) (lf 1433759) (lf 16980533461) (lf 113262180548666)) (node (lf 120407194837147) (lf 12322848423038629232654) (lf 3473729) (lf 120407194837147)) (node (lf 319523) (lf 118211594469526) (lf 3449251) (lf 319523))) (node (node (lf 92918464454791) (lf 1482901) (lf 1630362445917274154) (lf 12214255651)) (node (lf 117108525703317) (lf 56630151028807) (lf 1056881) (lf 16912449603)) (node (lf 103914654638235) (lf 16175079569) (lf 3457359) (lf 103914654638235)) (node (lf 1368103) (lf 120410684874907) (lf 86871082516496) (lf 1368103))) (node (node (lf 13624500363) (lf 33539064487979) (lf 68727060930605) (lf 16107044899)) (node (lf 118208171548823) (lf 1663051) (lf 3244315) (lf 133055269191766)) (node (lf 10805829787) (lf 118211795902611) (lf 3318163) (lf 10805829787)) (node (lf 58827831877675) (lf 68725987057693) (lf 85772107743256) (lf 58827831877675))) (node (node (lf 96216999387271) (lf 68723570860077) (lf 1657395039200706608) (lf 16107552880)) (node (lf 87971199090824) (lf 981897982156300426) (lf 3309867) (lf 15704342629)) (node (lf 6509830173) (lf 14295916693) (lf 3178861) (lf 6509830173)) (node (lf 12685025453) (lf 106390194929471084095537184) (lf 86871887822876) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 32439284424723) (lf 15504007335) (lf 113260301500446)) (node (lf 5570256915) (lf 4094042145) (lf 2072701) (lf 12483076154)) (node (lf 120407060603019) (lf 13893197967) (lf 3227973) (lf 120407060603019)) (node (lf 1368227) (lf 53332287348761) (lf 3391869) (lf 1368227))) (node (node (lf 1812062219) (lf 3691307031) (lf 129758144512202) (lf 13825064995)) (node (lf 47830836387863) (lf 56630151012359) (lf 3195139) (lf 13825253454)) (node (lf 846764701413228692) (lf 131956429389968) (lf 3277139) (lf 846764701413228692)) (node (lf 127005338427527) (lf 14698496154) (lf 100065222246416) (lf 127005338427527))) (node (node (lf 918828891648401546) (lf 1414163272303001642) (lf 110016824881924623227781164) (lf 16912449571)) (node (lf 118209782145171) (lf 99739700883462732043010058) (lf 3440927) (lf 126458467762266)) (node (lf 720663361889681550) (lf 133605361377491) (lf 3490145) (lf 720663361889681550)) (node (lf 129204361732267) (lf 6510338135) (lf 100065759117336) (lf 129204361732267))) (node (node (lf 113811198713999) (lf 8389107741) (lf 1990771) (lf 12214362166)) (node (lf 32437673631771) (lf 6241755211) (lf 3408183) (lf 128658296356966)) (node (lf 88521357631641) (lf 48934106587159) (lf 3285391) (lf 88521357631641)) (node (lf 11745452199) (lf 1859683) (lf 102265050841116) (lf 11745452199)))) (node (node (node (lf 2617368583) (lf 92487031301390908245950482) (lf 1892521) (lf 10604027934)) (node (lf 12013723795) (lf 614467) (lf 14020102025498287898684) (lf 133053390143546)) (node (lf 120409073901723) (lf 16174932173) (lf 3211591) (lf 120409073901723)) (node (lf 10773348927599370633250) (lf 1794139) (lf 3383707) (lf 10773348927599370633250))) (node (node (lf 5033385995) (lf 12282388631) (lf 129207784521898) (lf 14630469667)) (node (lf 47832446984211) (lf 98531217821732469624815622) (lf 3326211) (lf 133054732320846)) (node (lf 1302559) (lf 50033618214931) (lf 3490135) (lf 1302559)) (node (lf 8486322021408760414342) (lf 53332555817037) (lf 119856431841296) (lf 8486322021408760414342))) (node (node (lf 43432789811215) (lf 12685107355) (lf 139104127639757) (lf 1425475)) (node (lf 6715326495144419672198) (lf 129206509478091) (lf 3178789) (lf 138553095848026)) (node (lf 53328528793629) (lf 1089990970954121427) (lf 3309923) (lf 53328528793629)) (node (lf 3288703019) (lf 6376087631) (lf 119856968712216) (lf 3288703019))) (node (node (lf 113811198697607) (lf 139100905906333) (lf 203417369329714) (lf 123157516910646)) (node (lf 50029859659795) (lf 15906480331) (lf 3359035) (lf 133056611369066)) (node (lf 123705863954585) (lf 12617996333166656897046) (lf 3482023) (lf 123705863954585)) (node (lf 3288702993) (lf 133606435250403) (lf 123155772080156) (lf 3288702993)))) (node (node (node (lf 10134610055) (lf 8929061901273753084066) (lf 59930565173323) (lf 133051511095326)) (node (lf 14161436819) (lf 1745101) (lf 8658067569) (lf 15435874371)) (node (lf 8043618172539944263826) (lf 16174932113) (lf 3342667) (lf 8043618172539944263826)) (node (lf 1417385) (lf 12765570287955625001034) (lf 3506559) (lf 1417385))) (node (node (lf 11476787339) (lf 450601) (lf 62129722712109) (lf 15435874339)) (node (lf 87421443301523) (lf 127008023044231) (lf 3514795) (lf 14362124374)) (node (lf 10551960966121102983182) (lf 102158438002440724053245970) (lf 3490139) (lf 10551960966121102983182)) (node (lf 1384615) (lf 68725987057749) (lf 128652524994576) (lf 1384615))) (node (node (lf 87420906365067) (lf 4094124077) (lf 139104127393965) (lf 15033811040)) (node (lf 720660063086346376) (lf 129207314800843) (lf 3326245) (lf 131956428636256)) (node (lf 53328528793617) (lf 1744981) (lf 3457383) (lf 53328528793617)) (node (lf 7315267629) (lf 6375989279) (lf 128653061865496) (lf 7315267629))) (node (node (lf 9731940489) (lf 1532079) (lf 133605831098546) (lf 131953610063926)) (node (lf 85232590831888008332066826) (lf 15906480269) (lf 3506491) (lf 138554706460786)) (node (lf 123705863938193) (lf 14430126278) (lf 3424627) (lf 123705863938193)) (node (lf 7583703057) (lf 827491) (lf 133051376877596) (lf 7583703057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b2380c4010899 0x77c226470383fe 0xc12382c46508d6 0x1004382470787a2) (w 0x132e2cb84ca8e0b 0x165c28247098a0a 0x1c2638482928e17 0x1422386c0fd0279)) (q (w 0x3f434645098982 0x5841e983ea8e1f 0x1b3c07e86908e23 0x1c5626585488e27) (w 0x167c24e47178282 0x1c6626984bf0b3f 0x165424e471b8282 0x165c2ca471d8986))) (q (q (w 0x1c8624e871f8a92 0x165c27b472387d6 0x14442a384dc89ef 0x157a392c29d032e) (w 0x1c9e205855f897a 0x15c2394c2df0751 0xc64150472b8b2e 0x135626084d48e5b)) (q (w 0x113428785850ad1 0x2f4386444d853a 0x17f2397c3cf02c2 0x3241c2473184c2) (w 0x1cd607e813e8e67 0xf4c309473782c2 0xf6430a4739879a 0x16e239cc7390d96)))) (q (q (q (w 0x156a39dc16102ba 0x422adc4650e56 0x15442a7473d8c6a 0x1cfe2bb85268a9f) (w 0x18523a0c4a30c41 0x154429447438952 0x12ee25d84f08a53 0x184a278c71507d1)) (q (w 0x43c008474587aa 0x165c29d47478216 0x1d2e25f84fe8e93 0x13343a6c59109f1) (w 0x1d2e3a5853e8e9f 0x1d4625484a30dc5 0x1a2a3a9c4a90d95 0x423a3c62d0e8e))) (q (q (w 0x42408686398c72 0x1632084c7470222 0xf54364410d8e92 0x194400847478dae) (w 0x1d5631e80108ca3 0x1272316c62d0021 0xb541d747578b36 0xf441ed86bc8eb3)) (q (w 0x1ab403c865e8eb7 0x1aa403c865a8ebb 0x47a3aec75d079e 0xa8208fc1210016) (w 0xf743644121862a 0xf74354475f8c42 0xf6c30847618c1e 0x14d23b0c76107be))))) (q (q (q (q (w 0x1d9626787638b0e 0x42299c5970a65 0x102c30c46298c52 0x14ce29985488ecf) (w 0x134a3b4c5910b1d 0x18d40d244bf897e 0x18d6286829c89a7 0x12e60cb84b909bd)) (q (w 0x185226fc0990759 0xc4a3b5c3dd079e 0xd441c0476d86fa 0x9443a684ee8edf) (w 0xfdc21844ef8466 0x1dce1e783e88ee3 0x14f2290c5970a41 0xc84150453d8b22))) (q (q (w 0x13423bbc4890eeb 0x1dee18587798e7e 0x1df636284150d81 0x1dfe30383dd0cb5) (w 0x181a3c0c5870a49 0x18423c1c65907be 0xf6435d47458e8a 0xea23a2c74507ba)) (q (w 0x984300478585c2 0x1c2c2ca478784c6 0x19aa385c49d0526 0x423c4c5eb04de) (w 0x18c4008478b8c4a 0x1af41e986108c63 0xf4c30c476b8ed6 0xfc430d478d8db6)))) (q (q (q (w 0x1b723c8c61f0f1f 0xf4c370879387e2 0xf4c30247958f22 0x116c219463d8c7a) (w 0xe02219c2d7039e 0x63c0da4797868e 0x186407785f8836b 0x12f42ba47998d22)) (q (w 0x11421a83fc8f37 0x78c0f584348f3b 0x1e8617d84608f3f 0xeca197c29f065d) (w 0x161c2bf47a38662 0xbaa3d2c4fb0aff 0x1cac2b042eb85ea 0x15ee2cb857a8ac3))) (q (q (w 0x1cae06880cd0021 0x135c3d3c5890955 0x15f23d4c1970006 0x12ac001457d8b22) (w 0x1da42b944ab895a 0x1eae0898754895b 0x1402161c2c30625 0x6541fd44c18982)) (q (w 0x10c022843687f7 0x1eb616f83128a03 0x141a3d7c4510861 0xf4c30744bd897a) (w 0xf7c30a47b187a2 0xb7c3d8c7b10d5a 0x12f42ba47b38e72 0x19dc1e98608897b)))))) (q (q (q (q (q (w 0x1ede10884788f6b 0x181a31ec63d0021 0xeb23dcc65f07a6 0xf4c30d47bb8232) (w 0x15dc2b247bd8dba 0x89611284988acb 0x158a3dfc21104a1 0xd941ad45638b22)) (q (w 0x1f0e1f884288f83 0x93a3e2c4390931 0x162429647c78982 0x146e2c4851a8a5b) (w 0x1d1e3a381130ca1 0x1d603a80790f15 0x199a3e4c2df0765 0x10ec24b47cb8e06))) (q (q (w 0x1f3e1a783b28f9b 0x15723e8c43b08d1 0xae418947d38b0e 0x1f5e04a83808fab) (w 0xa823ecc2bb070d 0xc341bf47db85ea 0x5260a483ec8fbb 0x10bc21b81e50f41)) (q (w 0x172e2e580108fbf 0x130e261858d092d 0xa7400187a70a19 0x82c10787a88a1b) (w 0x6660cc80108417 0x1e9e32c83db0cb5 0x17323f0c4c104a1 0xe023f1c6530482)))) (q (q (q (w 0xb641d747e5869e 0x1fa61a483ac8fcf 0x4f23f5c34f0751 0x4fa3f6c3dd015e) (w 0x98c0ae82510e9e 0xf9e39083e68fdf 0xe7c3f8c53d0b31 0x12841dc87f3893a)) (q (w 0xb3428647f5879a 0x1d3c12947f78592 0xea402282e88ff3 0x5fc19642e9875a) (w 0x12723fdc29f07da 0x92c23c47fd894e 0x130c29d47ff8852 0x10ec21144c3873e))) (q (q (w 0xde429983ea8a77 0xcdc199850c9003 0x200e2ce849c8667 0x157420248058aee) (w 0xaac2cd88078b0e 0x1c5638a83ea9013 0xb9a405c0ef0279 0xe8a406c2a10686)) (q (w 0x166424e480f8772 0x204622b842e8b33 0x5b42d642d785ae 0x205640285269027) (w 0x1c6a40bc7190279 0x1c5409e481980ae 0x206e0ab85ea8e2b 0x1c320adc15b0b99))))) (q (q (q (q (w 0x9cc2f547198e32 0x20761dc83bb0cd6 0x163c2c8c5910b31 0xf9a40fc4910b1f) (w 0x58430348218772 0x144e289829c9047 0x3a4088881b0279 0x156e2ad84049037)) (q (w 0x181c14082630ca9 0x15d64028574904b 0x154429b480588ca 0x209e1de85ea8a6f) (w 0x168407e82630fc1 0x1f86142849d0c0e 0x127412a84c10b41 0x13ce28584f29053))) (q (q (w 0x142e1bf80230701 0x942415c72107c9 0xb041bf482d84d2 0xbec150482f8a16) (w 0xa82419c4831063 0x2f409e483586ca 0x143e287829c906f 0x13e241cc2bd0825)) (q (w 0x164612984f98b22 0x3040adc15b0c0d 0x189631280110e56 0x15241f483191025) (w 0xee424e85950b2e 0x1204335472b879a 0xa84417872b1077 0x20f616c83a88e57)))) (q (q (q (w 0xa84395883f8cba 0x197c090882e8e57 0xa8c1c1472b8e56 0x21060b083e88707) (w 0x1dca421c49f1075 0x165c0b687738a92 0x127418c85950b5a 0xdea422c65b079e)) (q (w 0x6ac19987f7016e 0x151c2ab83f50816 0xe24166829d0a22 0x149c1f28707071a) (w 0x15dc2a485350aba 0x166c2ce85970b0e 0x1ff415583cf0b2a 0x188c32b88450cb2))) (q (q (w 0xa84176841d0cc2 0xf3c32986630cce 0xa8441f83b90cb6 0xfb40b98788816f) (w 0x1ff61f784048a6b 0x149c18282c7085e 0x16742c385770aba 0xaac3d3849d0b36)) (q (w 0x2dc32f81210cb2 0x210c395865b08de 0x20ec33188330cce 0x5842cb8772816f) (w 0xa1424e86070b2a 0xf3c33388430772 0x1cac150883f0cb6 0x1dce05b86671086))))))) (q (q (q (q (q (q (w 0x82423f83ef1011 0x9f424e86550fc2 0x48432c87a7016e 0x1cac32d87730cbe) (w 0x20fc33186671086 0xa7205bc83b0542 0xf6424e472b8a22 0x1f860ef844c8ee7)) (q (w 0xee425083d707c9 0x16562ca85970a92 0x151c2ab83f50809 0xe341c4829d0a22) (w 0x166c2c3855d0b2a 0x20bc32d82ab093a 0x198431186570942 0x198c176841d08de))) (q (q (w 0x2dc18b865907ae 0xc8432f429d8542 0x20ec05b82a1053a 0x14fa05bc2a1107e) (w 0x120c05b429d8aa2 0x1446254865e816f 0xb9a27cc4f904a1 0x11e218842f008e)) (q (w 0xfa229fc7810ab9 0x15461dc87730e3e 0xc122aec72107d1 0x1fc41d04587902a) (w 0xaac1824595893a 0x166e15587068b2f 0xfdc21784830fb5 0xdfa05bc833016e)))) (q (q (q (w 0x15c09f471f8572 0x149c151830a8ee7 0x16740558577070a 0x15c293c49d0e36) (w 0x15c3bd813e8aef 0x1dee02b85ac8b3b 0xfe23c0c3270616 0x63c0d943f9832a)) (q (w 0xff60ca83fc8367 0x6da0e9c19103a5 0x64c10f41b7831e 0x8760c9821c843f) (w 0x732038c07100e9 0x12a438840758312 0xade14a82b6839b 0xb42169c29705a5))) (q (q (w 0xa5c16742d1852e 0x85e0c58216859f 0x112a227c401089d 0xa641a0444b8802) (w 0xcf614c833c8683 0x72a19fc299067d 0x61c0d641cb8312 0xad614a82b4835b)) (q (w 0xfca159c2950565 0x6341fa43f3831a 0x1c463ae876a87eb 0x1c323aec0c10f2d) (w 0xf34407470d87b2 0x1d1e3a3875e8f2f 0x1e7239bc3d30e6d 0xf3c400479d832a))))) (q (q (q (q (w 0x1fde14b87f68fe3 0xcca400c3cd1041 0xf4c38a43338532 0x16761ef859c8e2b) (w 0x206a2a8c3d30aa1 0x12d4001480987a6 0x12de25b8002896b 0xa257c4af0005)) (q (w 0x12cc00144b18962 0x12ce26b81968007 0x65a26bc4d9032d 0x13740cb44d989b6) (w 0x12762d0849c832f 0x145226dc5890aa9 0x162427144dd8b12 0x12be2c584ae89c7))) (q (q (w 0x12c226bc58b09ad 0x161426c44b18b0a 0x143e2c2850e89b3 0x1322001c56f0005) (w 0x151c25a44c98a8e 0x14562a3872a896b 0x12da276c50309d9 0x63c00844b78a06)) (q (w 0x6760ce8010831f 0x420cac1950021 0x64c00841918322 0x66e0cd80108327) (w 0x42281c6050021 0x193400845478c82 0x15be32480108aab 0x422c2c5e90021)))) (q (q (q (w 0x16ac00845898c8a 0x2600481a48023 0x692006c00d0349 0xa6c1f9400f801e) (w 0xfce14d83f4834b 0xfca0d2c3ff0349 0x1d6c38843f387fe 0x162e1ee883687eb)) (q (w 0x20022d0c0430f39 0x12842a845ab8942 0x17a641a80b68aa3 0x20cc23d82f5085d) (w 0x19aa2f4c0b70bd2 0xc8433346058946 0xc5432c46419086 0x165a324c3d70c8b))) (q (q (w 0x3cc416464d8596 0x1cae24182a08e23 0x1d6e00680090325 0x9422bac57508d1) (w 0xbd41d4479d84c6 0x203e16d83ae9003 0x98440ac0ef04a1 0x20861b2847e9037)) (q (w 0x15c4416c1ff08d1 0xc743818468906f 0x20fe13684b89077 0x1432421c7890525) (w 0xa4a286c2ad054a 0x1c7a422c263097a 0x1dec1844847868a 0x1e6c234477b864e)))))) (q (q (q (q (q (w 0x5e424b87030b26 0x209c1f6848f0a6a 0x20da29ac3ed02e6 0x181c02b83090a42) (w 0x16b4333843b0a6a 0x1cac16583230642 0x1cac32285e90cca 0x12b625684928a6b)) (q (w 0x1e2a2c9c4b70a61 0x1916006800f0012 0xfb40a887030e15 0xc8424c866704b6) (w 0x14d4335832305f6 0x10ec2ba45358e56 0x1e2408386068aeb 0x3a40b482930fda))) (q (q (w 0x5440be88428fdb 0x13543f685cd07da 0x10ec23485790a12 0x16b41d786670f96) (w 0x199419182f50642 0xcc41d645798cd6 0x20023f6c0e90f97 0x12042bc4801869e)) (q (w 0x14d432e88010cb6 0x197229ac72b0bd2 0xd3c3d345798c92 0x15e417a83150752) (w 0x1caa29ac72b0a6a 0x125229ac5350c82 0x163e13485798b1e 0x205a2f4c27d0ca9)))) (q (q (q (w 0x79423046418156 0x1e9e2178649886e 0x1fda400c0ab0709 0x11440234827854a) (w 0x15ae28a856a906f 0x210e13e80ad0ca5 0xe0428580950f15 0xea41d680451093)) (q (w 0xa84426c3431097 0x167c294877a909f 0x2bc0a988168ef7 0x111c222872482a7) (w 0x454089878a8e4b 0x1fdc07b814290a3 0x1e0415682a506e2 0x167c3bd84d50a52))) (q (q (w 0x15c3118661093a 0x209a3c0c3270b5a 0x1d8c1b9801b016a 0x1d5c3bd87810e36) (w 0x16b402b86230cc2 0x10ec232401b864e 0x205c42186548f03 0x173407883bd0b1e)) (q (w 0x5e40c085eb0c0e 0xfb40a8832d0ff6 0xcd400d458f8542 0xfb40a8835f0cb6) (w 0x163c32c85350cd2 0x15c29382a10cba 0x19641f681510c0e 0x19742c783270b5a))))) (q (q (q (q (w 0x5dc14287e28037 0x19ac1f6801b0a4f 0x11aa00dc2a10912 0x163e38e85710e06) (w 0x209e25b85190569 0xc6c18e858f0ccd 0x17a43f1401b8036 0x181c2e6815301de)) (q (w 0x1fec0bc81810bd6 0x54e15083ed065a 0x1dcc16380e9075d 0x135419385ad0ef6) (w 0x149c30345e9893a 0x54c0a885e90ef7 0x6c426865b07da 0x1ca20a9c6590542))) (q (q (w 0x122433545e986ca 0x1c742b8883b0876 0xc6c33385e90cca 0x6e150801b02a6) (w 0xcc40a9c2c70751 0x14a41bd83050fc7 0x1fee3ab859f0ec6 0xe023d3c2df0f4d)) (q (w 0x98c385483b8662 0x19741ec877a9087 0x149c3bf477b87da 0x1dec15083ed109a) (w 0xef41d0401b8036 0xb2c3f9452781e2 0x1fce198837e8ef7 0x214e21181db089d)))) (q (q (q (w 0xada40ec81d0931 0xade18487070032 0xa1432a82110ca5 0x6425b851890ab) (w 0xc2415b833b005e 0xade1cf83a30e0e 0x53a42bc0c70701 0xe8418580e900a2)) (q (w 0x215c1c283310546 0xfa40b08607018e 0x167c29e85290a9e 0xb1c1cf48598b32) (w 0xfdc198885b885e 0x21642e6485d816e 0x1ffe3ff83a490bf 0xe141bf809906b9))) (q (q (w 0x112e2b4844a90c3 0x6ca2b4c16f0f11 0xe123c4c0210196 0xfdc2174863818e) (w 0xdcc1cc870690cb 0x219e06583848733 0x12da434c2ef0609 0xc2c1828033002a)) (q (w 0x22c1a0853110d7 0xeba298c37306f2 0xd2405b486d820e 0x41c411486f8542) (w 0x2643c54823875a 0x143c2a183c890e3 0xeb4172884890e7 0xb6421748758752)))))))) (q (q (q (q (q (q (q (w 0x43c3c5445388a6 0x21de1d483af06a2 0xc2c182803305a5 0x212e1a7884a85a7) (w 0x189406880c902b5 0x1ccc1a8878a82b7 0x1f82312c2e510ea 0x1cce232846b05e6)) (q (w 0x108a3f0c2a30709 0x21ba43cc2f305de 0x10e4232487b85b2 0x1c1a43fc42f10fb) (w 0x54e1bf82a302a6 0x21923e7c10f0f9d 0x1940a748339066 0x17ac2d680c3020e))) (q (q (w 0x5ac0b3816d0b9a 0x10da440c60702a2 0x1262441c3af0086 0xafc1c2425784ae) (w 0x13c6278813c910b 0xd6e1d7809d06b5 0x221e14f82d9107a 0x1192444c421049d)) (q (w 0xc8400d488b888a 0x20ee055883a911b 0xeb4447c33108ed 0x224e16383ae9123) (w 0x17aa44ac1ff08d5 0x1441e3814f020e 0x153c055830b07d2 0x200c2cf87fb0e7e)))) (q (q (q (w 0xcc423948978556 0x225c1d681a51133 0x18d40b7810709b6 0xf1c1e185cd0bd6) (w 0xfa41c78389071a 0x167c2bf854f07d6 0x197c32b86610eae 0x19a4335841d0c0e)) (q (w 0x53c061887082df 0xb1c172830900a2 0x173408383ad075e 0x5440b3816b0bd6) (w 0x197c0b788030e7e 0x139403a416f8c0e 0x8f40eb887189b2 0x9441498035037a))) (q (q (w 0x12743a68509049e 0x195432982110b32 0x19844128281050a 0x107430386690c46) (w 0x344442489b8cd6 0xb64172880c913b 0x22044288875075e 0x196c180889b0c0e)) (q (w 0xa820b7c65f02de 0x9842f548518fce 0x2144074810704a2 0x8442cc874d0912) (w 0xa0414286550ca6 0xb6415048518c0e 0x1144217848910eb 0xb4c28d86349103))))) (q (q (q (q (w 0xe3415582ef1137 0x94244fc3630b36 0x1954329821104c2 0x19a2450c281050a) (w 0x19740b7865d10a2 0x201621d880482df 0x199420a88518cce 0x11e2452c66b1147)) (q (w 0x194c10882510fda 0x209414082850caa 0x22641d648a78c0e 0xf1c2f581071153) (w 0x15fc3a688a69157 0x198c1f887570b32 0x19ac332865d114a 0x2152453c16f0cd2))) (q (q (w 0x222423a48558502 0x119421c849904b6 0x215432a84150cce 0x15fc3a6879b0502) (w 0x19a43ab85991006 0x41c45085ea90ab 0x15fc3a688a901d2 0x198c1f887570b32)) (q (w 0x1974332866910aa 0x5be0b78607114e 0x16643b488250929 0x6c41098652904b) (w 0x21419c878b08f2 0x18d426d84ab034a 0x2134209865b054a 0xa8c00c805906be)))) (q (q (q (w 0xb9438383090542 0x10e421782c705b2 0x195c33084651116 0x6c6201841d0c46) (w 0x11e440482150ca9 0x18d42558339016a 0xa9400c805906be 0x196c38383090542)) (q (w 0xeb41bf82c705b2 0x188c32b86610752 0x15fc206888b1132 0x200c3cd873f0eae) (w 0x6c41f7859f097e 0x1d5c2bf866b0cd2 0x199c401879b0e7e 0xdea0d8c65f082a))) (q (q (w 0x196a19cc339016a 0xb1c17288490b2e 0x8ea2cbc3a9075a 0x10641118007036a) (w 0x194c1b2848d0f82 0xaac1bd80ab017a 0x213c19886630cb6 0xfec22986630b2e)) (q (w 0xfac44f83e8836b 0xaac3fd830b0272 0x153c401873f083a 0x84c25541398b3e) (w 0xe44329863508ee 0x56c3c583eb01aa 0xe142e6833106a2 0xa9c02c862506fe)))))) (q (q (q (q (q (w 0x1c1c18482a3055e 0x10e421782c705ca 0x195c33084651116 0x196c33586690c46) (w 0xfec0da86670272 0x1e6c2a781b10cc6 0x167c3b1857f0e7e 0x195c33087571006)) (q (w 0x6c632e816f0cbe 0x116c0dac04303a5 0xf9211dc42f086e 0x6d222dc3bf0712) (w 0x3bc12941b584b2 0xd6e1ad83a88b2f 0xfbc23947fb90ea 0x54c198887510fe))) (q (q (w 0x199c24486690ff6 0x1e7c24c47fb882a 0xe34399479f88b2 0x19841f483eb06c6) (w 0x1fea404c48f0cae 0x200c2bf873f0f36 0xe4439947fb8eae 0x17340ad83eb07d2)) (q (w 0xa8c1538625070a 0x198416382e5060a 0x10da312c41d0cae 0x11920dac79f036a) (w 0xb4c28d85670e0a 0x2ac1c282a310d2 0x3a40b0813d07d2 0x4e432d8625075e)))) (q (q (q (w 0x123c20e86570cc2 0x12fc401879b0e7e 0x2204333859f0a9e 0x1fec33183fb0cba) (w 0x6c432e816f0cbe 0x6c608583ac8273 0x98c149462586a2 0x196c44c837e8e0b)) (q (w 0xfc420282a30556 0x198c3ab857f0fa6 0x1fee3328669114a 0x199242ac7810ccd) (w 0x4e43fd485190a2 0x21fe15584048ff7 0x2ac453c8990701 0x196c45480e9102e))) (q (q (w 0x1d5c2bf87d310fe 0x21fe331816107e2 0xdc440548ad882a 0xb1c13887070caa) (w 0x1224245835b0c8a 0x10e421e849910e6 0x195c330841708ca 0xe341b1865d091e)) (q (w 0x197c332816f0cb6 0x167c29484bf0ae2 0x22b433383eb07d2 0x19a432e816f0ff6) (w 0x4e4332871d0a92 0x165c32a443d8cbe 0x108413b82710bd6 0x122c12d84730c8a))))) (q (q (q (q (w 0x105c23284390932 0x15c421e81530662 0x15fc2cf85290e3a 0x199c2cc874d0eae) (w 0x4e433287fb115a 0x197c334865d02de 0x21fc32f816f02c2 0x19940b7865f0cd2)) (q (w 0x204209cc65d0272 0x9c424c415385b2 0x6d60da83ae82df 0x12cc0e5c4e30395) (w 0x51c2bb8606887b 0xbd42d683af06b6 0xfb40a8829f0646 0x11ca2bbc1390cba))) (q (q (w 0x6a2cbc7570afe 0x209209cc1390aee 0x19ac32f81390772 0xee438e85491082) (w 0x15de09c865f0cd6 0x1fdc156886b06f5 0x100c0d28479011a 0x155c28983350c46)) (q (w 0x195c33082c90a2a 0x116413b84988a2b 0xe6415287328aaf 0x19841da880907c6) (w 0x199c247841d0cae 0xe2428a4399882a 0x20ac1d0839f071a 0x14dc14e857f0732)))) (q (q (q (w 0x1d5c2a485710a52 0x4e419a871d0b3e 0x15dc32f841d0cd2 0x122c20b86448733) (w 0x14561dd85eb0aae 0xfa40a8816b10bd 0x196c28a871d0a92 0x197c2bb81390732)) (q (w 0x21ac04484768733 0xdcc1bd838d0a26 0x195c33083350556 0xdce1da83b70c46) (w 0x145620c887d0ccd 0xe6c271807504a5 0x1c043838567059a 0x7e43998465054e))) (q (q (w 0xedc32b86610526 0xa40724733876a 0x17342d680c70ff7 0x5840b5816d0c0e) (w 0x195412d873302a2 0x199c28a881d0932 0x196c24586450832 0xeec2f5855706e6)) (q (w 0x15dc247865f083a 0x14a438e85710a0a 0x1d5c2bf859f0a6e 0x19a409c85990e9a) (w 0x144a1b9c3990cc6 0xe2404382c910d6 0xe841cf837b071a 0x198419a82ab1056))))))) (q (q (q (q (q (q (w 0x14dc29486230cae 0x19a409c859f053a 0x10bc17a8046810f 0x15aa399c4510a2b) (w 0xbb438083910726 0x216415081df0b9a 0x195c330846b08ca 0x5444158571091e)) (q (w 0x4e438e854907d2 0x155c2f5456b8912 0x199c20e856a8e03 0xc041cb83fb0e66) (w 0x4e41b980870cb6 0x197c2bb83990cc6 0xdce14f801a810f 0x11aa1ccc3fb085d))) (q (q (w 0x684246456b908a 0xc8c2c7448d8836 0x163e446801b0cce 0x9dc3224087810e) (w 0x17ac24c864584ea 0xb1415b48418776 0x21043bd882b066a 0x199c38384650872)) (q (w 0x195c2018415082e 0x15dc32f82cb0c46 0xa74294871d0ae2 0x4e404386650b3e) (w 0xcec25b42b78cd2 0x144c32a87ff0392 0x19841db83b5103a 0x10e421486230cae)))) (q (q (q (w 0x1fcc3bd433b8846 0xabc153865b0676 0xfc420282a30556 0x15fc2b182b70cc6) (w 0x1d5c2cc829d0fa6 0x199416586690b3e 0x15dc32f8139010e 0xaac430865a854f)) (q (w 0xc8c38142af8546 0x15c4153801b08d6 0xade20a86670e3a 0xadc33182af0b0d) (w 0x199416582a706e6 0x21e09c8397010e 0x20ca09cc3bb0e01 0xd5423f42a790f6))) (q (q (w 0x14dc1df8530855f 0xaac2cf882b0a52 0x199421c885c856f 0x15c414e878108ca) (w 0x105438e859f0cce 0xcee32f83b9010e 0x2dc198847b10b5 0x1dec198882e86e7)) (q (w 0x124421c83730cca 0x197c1dc80870602 0xa7438e858d0cb6 0x11ee335833b0b3e) (w 0x15de2cf85290c99 0x1994248843906e5 0x198c2c6829d0aee 0x21c19d871d0b3e))))) (q (q (q (q (w 0x19ac23d865f0772 0xcec425865c8677 0x1ff42294373810e 0x1054331886f0556) (w 0xaac153866288f7 0xe34287851d05a6 0x199c415888b08b6 0x195c330841d08f6)) (q (w 0xcec32e866b0cbe 0x1c742b88549010e 0x1d5c3e9859f0a52 0xc122bbc3730cb6) (w 0xaac2028491083e 0x1e0433384150cc6 0x15c433585770cca 0x167c294871d0b1a))) (q (q (w 0xdcc32d87570fa6 0x198c44f82b686e7 0x19843c08665054e 0x197c23786230cae) (w 0x14a438e85710cd6 0xdcc425865b0b3e 0xa9e043833b0cba 0x15c3038569112d)) (q (w 0x173424983250b5a 0xc2c1c783e3083e 0x188c32b8531060a 0x19941df858d08de) (w 0xa8432f866b080a 0x1f4c23d82ab0906 0x196c20a86630eae 0x14a429b83731096)))) (q (q (q (w 0xcec32e871d0b3e 0xa9e1538667010e 0xade1d482f505d1 0xa9a19dc04b0105) (w 0x21c29a80870902 0x1e9c14f835a810f 0xdce16a835a854f 0x11ee10084d709d1)) (q (w 0x15241f481611049 0x13a6335865f0e3a 0xd7c26e85390729 0xa8c16288610566) (w 0xd7e2038405003a 0xe5615c848910c1 0x2184150830d1021 0xe561ca83fb0912))) (q (q (w 0x105c1c287890825 0xdac1af45358572 0xff429a866307e2 0x173433483950cca) (w 0xfa4274865902d6 0x1d5c2a487d307ca 0x197c04383970e3a 0x1a4031878a86bf)) (q (w 0x18d428d82d089d3 0x1246248866a85a3 0x199c20a84510731 0xb44178849108ca) (w 0xb1c32b8661083a 0x105442a42d1806e 0x12461f884728733 0xc5c28dc4890541)))))) (q (q (q (q (q (w 0x107c23286670a73 0x198c1cc866b08e6 0x196416886650922 0x15c41c4838d010e) (w 0x1d5c2bf871d0b1a 0xa741cf83a11056 0x196c33483350b3e 0xfa2168c65f06be)) (q (w 0x16b4303815f0e2e 0xc4c02884e9029a 0x2ac043865905be 0x15240b583e886bf) (w 0xff429a871d0b9a 0xae41a8838506be 0x21c32c865b0e3e 0x1ca41b2835a86bf))) (q (q (w 0xdac043865905be 0x197c168865d06be 0x107e0fe84b88733 0x146c1b9c29f06e5) (w 0xdac1cc88a50a6b 0x197c043865906be 0x213a1afc2d10cba 0xe6616f842f05f6)) (q (w 0x194c0168213096d 0x32c0ad851908f2 0xdfc1c282b30662 0x101c15182c5003a) (w 0x196c3118657080a 0xfa41f2816b0b9a 0x1d5c2a487d30afe 0xe6433283f10e3a)))) (q (q (q (w 0x197404386590cb6 0x17a4150402d8cd2 0xb7c21782fb02b7 0xdb4202421387f6) (w 0x1f4c2bf83e508e6 0xfc438e87570a92 0xfec01682130cca 0xb4432e835f0cc6)) (q (w 0x19a432f80870cb2 0x84e16f82a6805b 0x107a153c3430e3d 0x2f40a042d183f2) (w 0xe6621d881e86bf 0x33c1c043e58cca 0x1cb4409441f86a6 0x196c05b834507d2))) (q (q (w 0xb432f80870cb2 0x2dc24183588a33 0xd343964569872e 0x5b42d68569016e) (w 0x21ba05bc0870cb2 0x16b405b865d0632 0x21c32c83e902da 0xb4390851906d6)) (q (w 0x199c33583e50cbe 0xa82016c02d0902 0xd4c1c040b7862e 0x23604684aa869b) (w 0xc7c2d6816d0ab9 0xb404386590cbe 0xf9605e870c805b 0x1e9a28cc2c70625))))) (q (q (q (q (w 0x7c44283fb0476 0x21dc08882bb0626 0x17ac42882df075e 0x19ac1dc865d078e) (w 0x21c32c865f005a 0xaf615e83128477 0x43c197878b09d2 0xebc1ad83fb013a)) (q (w 0xcbe39482df0426 0x1c742a483eb0cbd 0xcbc402866489d3 0x21c32c86670476) (w 0xf1c2f583b90cba 0x8ee335865f005a 0x19740adc31702b5 0x196432f802d0772))) (q (q (w 0x213405b432f810e 0xb41dc865d0cb6 0x19ac04386590cbe 0x205c017808c8ad3) (w 0xdc415884790e36 0x15f43e9840506da 0x198c1f885990eae 0x13a41c68635082a)) (q (w 0x8ec19786650ad2 0xefc31186570cc2 0x19a432f802d0786 0xd0c150408d8cd6) (w 0xebc16f88a28563 0x21c32c865d020e 0xf1c2f5808d0c0e 0x197c335802d0772)))) (q (q (q (w 0x16642be88aa865f 0xebc16f866507e2 0x19741e385eb020e 0x196432f802d0772) (w 0xcbc3314569810e 0x19a404686070ad2 0x19043ec408d8cd6 0x41c08586070f16)) (q (w 0xd3c3c283ad01d2 0x21c32c83c70bd6 0x19ac1dc865d011a 0x6c2197c65f005a) (w 0xd2415041b186aa 0x19641d783ad05aa 0x99410b4569810e 0x12dc018825504a6))) (q (q (w 0x1d3405e80b5027e 0x167c2cc8817097e 0x1e2c303801309da 0x44408781070caa) (w 0xe34289856901d2 0xcbc32d81b109d2 0x19742f5808d08de 0xee41e383bf0786)) (q (w 0x188c32b86610cd6 0x1c7a046c02d0cbe 0x6c615c83850132 0x10bc21882e303a5) (w 0x4e62288139103a 0x74e04383950cb1 0xae438f836510c1 0x1f4c1f88404842f))))))))) (q (q (q (q (q (q (q (q (w 0x101a12ac6630eae 0x18d426e82b3003a 0x195c3308255058a 0x197c01683b5076e) (w 0x1d5c3e983f1010e 0x74c33282170cc6 0x21c32c865b09d2 0x7632e8669011a)) (q (w 0x1c742b887c508c9 0x105c32284150cce 0x197c01683bb0bd6 0x15242b8880883a7) (w 0x107409c86670e3a 0x197c04680870cb2 0xfc42cb4139805a 0x198c1fd81390cca))) (q (q (w 0x197400e833503a6 0x221200ec669011a 0xc4c01e878b003e 0x1ca416f8351075e) (w 0x4e604386590572 0x1d643c5803d0625 0xe14150802105aa 0xff4209884d0362)) (q (w 0x196400e82b90272 0x740468535010e 0x6d209cc0870cb2 0x74043865905be) (w 0x6c609c83fb011a 0x6d644c87851091 0x11cc303836f102d 0x196c1c688731142)))) (q (q (q (w 0x197c32b8661036a 0x13a41b18397091e 0x22a407488790e9a 0x15f404683f10ac6) (w 0x6c4332802d0b32 0x7433481390cc6 0x23200ec0870cb2 0x8ea00ec01d0902)) (q (w 0x19640b685ad063e 0x23632f801d010e 0xc6415083491045 0x17ac046801d0b5a) (w 0x19740438659078e 0xb432f866b0772 0xb632f801d02da 0x146a046c33506ed))) (q (q (w 0x196401681398632 0x197c00e8813010e 0xb6170878a803b 0x181400ec58f0039) (w 0x742538666810f 0x7428880870eee 0x13e17c804e803b 0xe12043c0f30741)) (q (w 0x40c31441b18576 0xe1c18883b28207 0xfdc21b41b586a2 0xaec1d3831283a7) (w 0x414081423b8fb2 0x9560b285ec8207 0x12da132c4bd0fa1 0x1252159c0f501f2))))) (q (q (q (q (w 0x3ec25a42f984d6 0x34314431181ee 0xc4a197c009001e 0x2741d4438780e6) (w 0x12a42cf4395875e 0x21941fb8648874f 0x3c41ec813e897b 0x13a61a887d689bb)) (q (w 0x13b63d881b10ed5 0xeb2288c37f0ed5 0x14d61a884e989d2 0x18f41c080950765) (w 0x1ec428882bb0e72 0x1ce43d887850ed6 0xb84274863c8ad3 0x144415d87390ad2))) (q (q (w 0x1ee2274c7b10ed6 0x2dc3d8451180e6 0x1dac39c84e90686 0x13b600f84ec8ad3) (w 0x1ce41a783430919 0x13a42b484030ed6 0x1ecc418842e8ad3 0x13b4288863c8aef)) (q (w 0xd443d884ed8626 0x1472288c76b0e72 0x6dc0f9451d89b2 0x161e13c819f03ce) (w 0xbec24c82830916 0xf408d810f0f72 0x18f415083af0086 0x100c3d885110576)))) (q (q (q (w 0x1dac1a183510ad2 0xb5415845118e72 0x1ce43d885110ad3 0x1862288c4e90ed6) (w 0x1dac3d885110e3e 0x186415c84ec8b1f 0x163c1a887b10a22 0xa82276c7390ed6)) (q (w 0xd0c276851185aa 0x1dac3d887390b1e 0xb5616a83a889db 0x7c31e803d075d) (w 0x13a41a883850626 0xf63d8876b0e72 0x1e3424d843b0ab5 0x1ee414187b48b1f))) (q (q (w 0x160c26082510422 0xcc424c825b08e6 0x1ce4274834f0dc2 0x1b8c27683d30ed6) (w 0x3a408d868d0b1e 0x15dc3de8795075e 0xaec3c683fb0c7a 0x1b7c01e82a30572)) (q (w 0xd443d8831705f6 0x13a41a182a1069e 0x13b41e987390ed6 0x13a42b487b0807b) (w 0xf601e876b0e72 0x64a274c2f50655 0x88c10e4193812e 0x124a2b4c47f09db)))))) (q (q (q (q (q (w 0xd3c23f45778886 0xd3c111847e8b1f 0x16b410e847e8b5b 0x994382421d869e) (w 0xa1c01e426583fe 0x104c0df81b28b5b 0x17ae15c83848367 0x197a302c5ad0cb9)) (q (w 0x16b4302c605079a 0x18f608a87aa8c47 0x1962320c5ad0cbd 0x191632083d10b5a) (w 0x19262ea80cd0b95 0xf2038c0710079 0x1c4322414d829a 0x44c0da83f480e3))) (q (q (w 0xf4322862300e2 0xd0c0544071829a 0x9042e5885701c2 0x19620a6c629033a) (w 0xf442d6814d0476 0x45408382850c82 0xf40388623029e 0x676151840a829b)) (q (w 0xf3c2d6814d0cb5 0x16b432d414d8c82 0xeba0dac641079e 0x3443c582e1022a) (w 0xece3b683b28477 0x5340da823b0cb1 0xf4431185ad007a 0x33432d414d8c82)))) (q (q (q (w 0x1c40a68113029e 0xf3c31185ad007a 0x51c01e40718c82 0x12b4233414d80e2) (w 0xfd62be84768477 0x18140a682e10765 0x334068878b0b5a 0xb21d9c03d0b5a)) (q (w 0x19741c083af06a2 0xecc32f83cd0362 0x1ea2016c14d0b5a 0x19120a6c29b07fe) (w 0x1c401e814b005a 0xf61f6802d836a 0x11d2038c3f10da1 0xbdc21b414b87e2))) (q (q (w 0xaac18541b58862 0x183c07785f085ef 0x3bc2fe43b38d0e 0x10c2233c6950c3a) (w 0x129c37e44ad88aa 0x129423245ad8946 0x98c3e3849c8b97 0x188e25a84e68c0b)) (q (w 0x3c00680090c59 0x2400685028c83 0xfdc2094645801e 0x1a341dd85ee8c9b) (w 0x197e16583048cab 0xcca330c3f10cf5 0xa82166c2cd0592 0x79432243238646))))) (q (q (q (q (w 0x12b60e784ac8667 0xb94331c10f075d 0x18c03485028ccb 0x90407385c880c7) (w 0xa0c00286090056 0xebc1ca80a9023a 0xeec309819f0346 0xa7c2cf854f07d2)) (q (w 0xcac0c284e90952 0x181c3bb802d0c2a 0x179c2d3816504e2 0x14e422e849904ee) (w 0xeb4022811c80d3 0xc9428d41858752 0x11e2034c0690347 0x122c32243bb8afe))) (q (q (w 0xb2c1d146678832 0x14fe29f84048747 0xd7443080070581 0x1c0624f88048cd7) (w 0xcca38bc3b90c25 0x6d417a8865082e 0xfdc24284830542 0x1c860da82a08667)) (q (w 0xe1239cc8210541 0x1c9c40142398472 0xa7c196472787e2 0x25c11b84ec8eb3) (w 0x13b641083450702 0x1dae13e82850c15 0x1cec2d3816d0c29 0x1db622b84988e77)))) (q (q (q (w 0x10d23bdc0ef0bd9 0x39a3c4c2f505f6 0x30c314478b814a 0xec02740bf817e) (w 0x18e0368062809f 0x1c1205fc0c5017d 0x3c3ad40c58946 0x1d6e24f87cc8e0b)) (q (w 0x149a046c3d50119 0xf7c3b943d587b2 0xf3e1e7845a8a4f 0xce222dc3d90e69) (w 0xf741af433987ba 0xe9e1e983a686bf 0xfa20a6c18d0299 0x12943c04735894a))) (q (q (w 0x99625382648ee7 0x1c922b5c49f0ad5 0x128c17c47258802 0x8ee24f823a85f3) (w 0xc221e7c4a1079d 0xf4439a478187a2 0x1cd6251884287a3 0x172302c4a30c09)) (q (w 0x47202ec4b1098a 0xeba262c005000e 0x1cc281478d85be 0x6d4230479580ee) (w 0x23435e47ab8862 0x10a23d8c6e10d96 0x43424a47b38596 0xcd423943d587aa))))))) (q (q (q (q (q (q (w 0x3400781948f6b 0x3c0c747b98012 0xaf603b82bc8f7b 0x12da3e2c34f0a15) (w 0xeba075c0ed01d6 0xaac30740ed8222 0x14c615585308223 0xcce30f83330c35)) (q (w 0x19222e6c2870b99 0x642324c36b01a2 0x18c23e3c00f0012 0x1f36007800d0012) (w 0x1b2a3e8c0ef0be9 0x1f423ebc6ad0596 0x2b42ea47d181fa 0x243aa47d9817a))) (q (q (w 0x179a3f9c00d001e 0x183a3fec0f301fa 0x19ca3ffc3d707b2 0x20163ec85cf015e) (w 0x200a404c34f0759 0xd403a4811893e 0x1182409c24f04a2 0x122c3a842ff85fe)) (q (w 0x207e1088604903b 0x13e23d8c5370f61 0x208e308876101de 0x9bc1de84a307a9) (w 0x9ae135883e87ab 0x84e3a282130ec1 0x20961e183bf0a25 0x10ec38e85710b95)))) (q (q (q (w 0x20ce17284369057 0x113241cc1af1071 0x1594212444d85e6 0x21061dc83e8907f) (w 0xcfa421c2df0729 0x3e4255433f86c2 0x83c12984b3108b 0x181426081f903fa)) (q (w 0x1afc34d849d0e6a 0xf4c13184a30c66 0xd24090484982c2 0x128c1dc85789097) (w 0x213e1e98263109b 0x77c07c805b0f51 0x8b424982530282 0x12fc2c684c1041e))) (q (q (w 0x1c7424e86050e6a 0x1afc34d86a9074e 0xf4c13184a30c66 0x1b121d3c23d02c2) (w 0xb0c05b80131092 0x1aec1d382df03e2 0x1b0c0e2823d109e 0x120c26981b9082e)) (q (w 0x1b0c0e78673090a 0x112e26c844a9093 0xf4c424881f0d8d 0x17ca40fc1c50ce6) (w 0x17541f680ef02fa 0x1274260824104a6 0x71413184a30ce6 0x1d142f481209093))))) (q (q (q (q (w 0x207c35e88490ec2 0x204240fc6c30c22 0x16d2424c43b107e 0x2dc1d3484f864e) (w 0x128c41586c5047e 0x19cc24183a787a6 0x4843b04851838a 0x124c2c6871d10ab)) (q (w 0x215e3ba86c50876 0x1af424182630946 0x1a2440f861110a2 0x11e43f1874490a3) (w 0x15941f886050852 0x93c27d857f09fa 0x47227dc1c504c6 0xebc1ca817d0086))) (q (q (w 0xb43a282c7007a 0x159421d8605084e 0x714131824f09fa 0x13ec3be44278d12) (w 0x84412085d5084e 0x19cc40f88510d8e 0x5441f644278d12 0x115417a843489f7)) (q (w 0x120c20c84d30542 0xc8c2da4455890a 0xb1420244d383fe 0x20940e683f309fb) (w 0x1cd424a82d10ab2 0x5842a4858d0abe 0xb435e871d1006 0x128c31986bf0d36)))) (q (q (q (w 0x8ac40947e384c6 0x13641f784e5080e 0x124c21c84470862 0x200c2c684c10abe) (w 0x98c251871d093a 0x1f8c42a823d047e 0x1154362823d0906 0x184431986bf0d82)) (q (w 0x1ce222ac46f0d86 0x19cc22a83f7036a 0xb7c3a244558d86 0x163438e87398ec2) (w 0x10c421b84390926 0x1f8e13184a307f6 0x75c26c84e51025 0x18140b084c10e6a))) (q (q (w 0x1afc01686bd093a 0x207e13184a30c66 0x1c7423a83ef0425 0x1e9440942138af6) (w 0x13641f784e508ea 0x124c21c84470862 0x10543be82130b1a 0x1f8c201823f047a)) (q (w 0x128c24786330d7e 0x1b1c10886c304c6 0x16d2109c4550ce6 0x13f4391444783fe) (w 0x125425c8421104a 0x16342af81c70926 0x1c744018161074e 0x1afc34d802d0d7a)))))) (q (q (q (q (q (w 0x1b0413184a30c66 0x10863ba86c4874f 0x8f44108857074d 0x128c33983f9047e) (w 0xe9e308841d04c6 0x115620a87730d89 0xc742da815d04c9 0x1c742b8845489cb)) (q (w 0x115635e802d0946 0x1df421d84d30475 0xe9c20184550906 0x11d21d3c21304c6) (w 0x115625185990afa 0x1d8418d84e50d89 0x1b041f88455005a 0x19cc36382110c22))) (q (q (w 0x8cc00b871a89a7 0x71c07a814d0172 0x11540b084f30392 0x1af424e860509f2) (w 0x84413184a3005a 0x1c7418e87608393 0x7fc24985b50b1a 0x7243be843b0476)) (q (w 0x134c201823f047a 0x109c10983a70d8e 0x1a2413184a30ce6 0xfb435e41c98c22) (w 0x8ee0a881610427 0x1aec3a280fd09f1 0x20841ac43a78c22 0xa1c0e4442788fe)))) (q (q (q (w 0x11561e383e88393 0x1752269c49f1081 0x13f633984e58482 0x8fc11e81f70f51) (w 0x141409e82930166 0x13dc02a8053097e 0x128c12887ef09fe 0x2e4255457b84c6)) (q (w 0x2e402a871a8d83 0x7dc11e84b30956 0x1df6251873503f6 0x16d42bd80f501f2) (w 0x1a6c0be817b005a 0x82433986330d7e 0x15ee0a886890392 0x11523f1c1c503e5))) (q (q (w 0x120c210445587a6 0x1af40c085b503fe 0x153c282829308aa 0x3bc12884ff09ee) (w 0x54427e857b0be6 0x98c25181c90412 0x802210c6890c22 0x13643be84eb1056)) (q (w 0x8f407a80f9103e 0x181427c81d7047e 0x18cc35f869b0e6a 0xf8413184a30ce6) (w 0x18440e4820907a6 0x8ec21082130d12 0x88c10f42018c22 0x72614381c90402))))) (q (q (q (q (w 0xf4c07e83b909e1 0x117424c42018942 0x87e0be83ec8427 0x7260e484810d91) (w 0x2cc05c80310955 0x3f4386845b1052 0x115610f802c8843 0x1366254821f0d79)) (q (w 0x13e42be80e91121 0x84426c83a70b32 0x115434486730d8e 0x108411f84b2874f) (w 0x532210c59f097e 0x2cc05c8031047e 0x3a440b8829027e 0xcc421086bb075a))) (q (q (w 0x15f425f847508ee 0x1afc34d85990b3e 0x136436382110c66 0x11541d3825f04ba) (w 0x72430886730d12 0x60422386c4874f 0xa4c01683ed0636 0x14143a685991046)) (q (w 0x1844077825109ee 0x98433986c70422 0x1aa4293884e8843 0x129c35e86c50636) (w 0x13fc25f84210952 0x17cc13080ef04a2 0x1b1c1088611074e 0x139434486730392)))) (q (q (q (w 0x726308823b0ce6 0x7221d3c21109f1 0x13dc3df41c9850e 0x72432d44218a0a) (w 0x111e07a88448393 0x2cc36044558966 0x13961f9840689b3 0x12cc26d81a508e9)) (q (w 0x7740f08468834b 0x136e0b983ec83bb 0xa82275c8050c21 0xa0c32d44f7864a) (w 0xfc423c44fd8392 0xbc6178844e89ff 0x1d82227c2850e89 0x6041f6457b850a))) (q (q (w 0x17ce02b835e8b6b 0x40625884c70201 0x12c614a829906f5 0x402263c23d0965) (w 0x1fc2080c05900b6 0x1722319c2a5071a 0x1aa61b588050162 0xe82360c00d0f8d)) (q (w 0xad21b7c29d06de 0xdbc40b42b58a2e 0x10d21b7c3e70b3e 0xda405443e785ca) (w 0xb2c3cb40918122 0x17141dc85b68153 0x145e38b862086d3 0x1c5e2fe80f10da5)))))))) (q (q (q (q (q (q (q (w 0xf061e283c10a25 0xdba1e2c4a90d79 0x13d4121436f81fa 0x1aec05e86748487) (w 0x1aee1db855c89eb 0x209235ec04b0261 0x88c382426b84d6 0x1df607e866c8447)) (q (w 0x1af2026c04d0259 0x9d409746bd84ee 0x2940704797814a 0x59c0b685a48f8f) (w 0x1fc6155840a8fdf 0x1ad2409c0310969 0x39a40fc6b30876 0x9d43204823814e))) (q (q (w 0x3c2b7427584ee 0x109a412c00d0012 0x1882382c705001e 0x202a415c69908b6) (w 0x3bc2d2415782ae 0x5ac2e448418b62 0x2431c484582c2 0x1b5a427c00f001a)) (q (w 0x3f436b482b9056 0x243de48518d32 0x3c43454009801a 0x21560c884368f7b) (w 0xe3e2e8838f0d11 0x2420f6c1ed05fd 0x1e43ca4091844e 0x89e063864880f3)))) (q (q (q (w 0x9d217fc2290d51 0xf6c17b427584e6 0x19261eb865e85ef 0x55a32fc4a71129) (w 0xf34269415787a6 0x10f60c4843c89a7 0x1132225c4010895 0x5ec1f6444d8802)) (q (w 0xf4e1e984f08d53 0xe8a105c18b0415 0x127c2ba43a387ae 0xf361e6884c89e3) (w 0x14c22bac2770425 0x794360453187b6 0x446088861883cb 0x1a6a3cac73f05ed))) (q (q (w 0x7ac3d544b18962 0x17e407986ce83d7 0x20061518800909b 0x167240ac2691029) (w 0x1f44309485781de 0x6443d548598ffa 0x216e067876e8f57 0x7242ec16b0ba1)) (q (w 0x1a84392485f8506 0x1c6435547258c86 0x5ec35e486f8d0e 0x20ce0e8883290ef) (w 0x21e60b381610bcd 0x186243dc1610c1d 0x584281487d82c2 0x65c00a881290ff))))) (q (q (q (q (w 0xabe10c82ae9027 0x11e2445c05b0fed 0x13fa446c18b031a 0xa1c00e44ff866a) (w 0x26c04e847e9123 0x16160b385848137 0x225614182850efd 0x1b0e30d83dd0d85)) (q (w 0x1aaa44bc2830efd 0x1ffe3ff861307be 0x3540d8489f850a 0xa0c3c148a1912a) (w 0x1ad2450c8a10f07 0x2282451c61d07be 0xf7c2e948a1850a 0xf6430c48a58b92))) (q (q (w 0xf6431048ab8d9e 0x8dc23f48ad8dae 0x8de1a78381069e 0x22be28183df0c61) (w 0x22c631083df0d71 0x654459c2e50751 0xd3c11b83f9083e 0x187211bc8a1112a)) (q (w 0x181a20fc6d307b2 0xa0c303c65d07b2 0x8dc22780d3112b 0x22d61ec868a81a7) (w 0x48445bc3450701 0xb411b844f01a6 0x8641a9847e81a7 0x8dc069889e889f)))) (q (q (q (w 0x1cf41ee850281a7 0x1b141ee861c846f 0x227e08d83ae8e7b 0xd0c3eec7dd0751) (w 0x22bc45cc02d0242 0x225c42d88971142 0x1b441ec861a9177 0x225645d8894917b)) (q (w 0xb43c283430241 0xebc08781829177 0xfb4191851b05b6 0x225401680cb0912) (w 0xb041c248bf912e 0x225c45088bb117e 0x22ec44b48bf912a 0xb6c1d448bb912a))) (q (q (w 0x230e1ef86b69183 0x231630d83df0d65 0x20ba461c8c30c3d 0x232624688c78686) (w 0x22ec06988bf112e 0x22fe1b380de9177 0xf6636a83d90c3d 0xb4465c4890241)) (q (w 0xdfc151855a919b 0x123421d855b86ca 0x22f41f888cd115a 0x1ffc20f88ab0936) (w 0x34c45d83d9112e 0x10dc0e88606912f 0x22ec3ff889705c6 0x34e06983fb112a)))))) (q (q (q (q (q (w 0xf7430582650b4d 0x1584232460789fa 0x34a2b0c49b0846 0xc6c01640d3850a) (w 0x22d43b5489581a6 0x454407476b84fa 0x15ee44a857a912f 0x1dd244fc2db113d)) (q (w 0x15ec44a87ff118e 0x34e142802d01a6 0x227c45783510f75 0x1a1c1ef860a8af7) (w 0x225646082e88f77 0xf5e32c83d70cb9 0x19762d983df0b4d 0x22bc459c8b305d1))) (q (q (w 0x1ffc150834310b6 0xb418d83210ec2 0xf74305485b9142 0x22ee27e80c5116b) (w 0x482344c8b50d11 0xa9e069802d054e 0x1dac38181510ad5 0x107c456828307da)) (q (w 0x1e0c18e885b054e 0x54401e42a7805a 0x65421c85a08ed7 0x1e9c2348395075e) (w 0x141c361879b0e72 0x169c3b588bb04ca 0x1c0c34484fd07ba 0x1cf43af828304fa)))) (q (q (q (w 0x228424d82a70e8a 0x1e0c18a831d10b6 0x232c3c1427d805a 0x48213ec27d005a) (w 0xb43c180d3108e 0xfbc2b040d384fa 0x1d1c163843b055e 0xea43618487046e)) (q (w 0xd243948785075a 0x34c3a2873d0242 0xb442d878304fa 0x19c2069c2851142) (w 0x8de069860907be 0x1dd445182651189 0xadc1a183230cba 0x9f60a8802d0ec2))) (q (q (w 0x96c23b87a50f7d 0xbec1d7849901d2 0x22c410882a105ea 0x8dc46183ed04fa) (w 0x1d8415b83430662 0x84209427d805a 0x15ec010c885057e 0xff424788c9065a)) (q (w 0xadc1a183230eea 0x9f43dd802d0ec2 0xbec12b83ae854f 0xa9c45882a105ea) (w 0xadc1a1827d0f76 0x25445742578ec2 0xe0413ec3ad1166 0xc843ba83430a16))))) (q (q (q (q (w 0x9f2153c761005a 0x1d842858381107a 0x5f412088a484fb 0x10d40218259023a) (w 0xcb417a82fb0fce 0x9f41a883430646 0x1d8401683ed054e 0x22e411bc257046e)) (q (w 0x181c13f877e84af 0x1cf401e8151063a 0x1b0c3af802d0636 0x4842f4823704ae) (w 0xc5428d8237005a 0x52a01ec02d046e 0x1ffa11bc4070456 0x156a10bc745042e))) (q (q (w 0x10ec10b88ab07e2 0x22b41ec849b117a 0xb43a28121083e 0xc343ef42578ffe) (w 0x85c1fd836506fe 0xb418d812104ae 0x85e01e87ff0e8a 0xf410b88cd0ffd)) (q (w 0xd3c3ee82b6807b 0x95e17f84ea842f 0x1d8412cc4830241 0x85e01e802d042e) (w 0xf41a7872904f9 0x212c394427d842e 0xb410b827d0ec2 0x9643ff4217807a)))) (q (q (q (w 0xf610b802d007a 0x19b210bc3af028e 0x1a0c33e85af04ca 0xa1c1eb42598cfe) (w 0x9f621d872484cb 0xf2153c19b0f55 0x654153426584ca 0x19cc1ed8670854f)) (q (w 0xf6c2ea40d381a6 0x90406942af8ba6 0xade0bb83ec81a7 0x6a17fc345105d) (w 0x1054196401b850e 0xe040a283ab05ea 0xfb40bc88b9105e 0xfb20a2c02d007a))) (q (q (w 0xd0c15082f5042e 0x9042f04145828a 0x179210bc67f02f3 0x51401643ab8482) (w 0x51415780d3028b 0xd2439440d384ca 0x19fc2b5866c828b 0xbec21742658d06)) (q (w 0xf415b80d2855f 0x126c00d40d3805a 0xb40698315007a 0x1b5a016c71d0037) (w 0xf637c86b90746 0x34e0ae81550b49 0x1c6438d80570b6d 0xf5e00d886f0036))))))) (q (q (q (q (q (q (w 0x5f41ecc2410ba1 0xf7643d86ac87b7 0x184a1efc1610db9 0xf7c30d441f82c2) (w 0x126e00d873487bf 0x15e2275c1590b8d 0x6c44845078036 0x158600d885e8ab7)) (q (w 0x16fa2bcc41f0d95 0x9a4283457b83fe 0x1d6c08683a28a0f 0xe8e0aa84ea821b) (w 0x1852275c22b0815 0x169643c85f702aa 0xe042b4809708fd 0x17a600d870a8bab))) (q (q (w 0xe8c2e481630bcd 0x181e25186d68747 0x721c1c3310705 0x197613f801d8036) (w 0xafe15f81af0825 0x169a339c01b0ead 0x1962344c5e702ca 0x58430446c384fe)) (q (w 0x6c2ca47038cee 0x34e06986888b2b 0x50209ec01b0279 0x6c1f541418036) (w 0x4fe00d813e87d7 0xe820a1c01b0285 0x6c1cf43a18036 0xfa600d83e8873f)))) (q (q (q (w 0xdea1bcc01b06f1 0x6c1bb437b8036 0xe9600d83a486ef 0xc221bac01b06e9) (w 0x6c18543098036 0xc1e00d83068617 0x1c6a182c01b0609 0x6c26146898036)) (q (w 0x1c2e00d880a8987 0x166224ec01b0939 0x6c2cf45998036 0x1c6e00d88028b3f) (w 0x21aa169c01b05a5 0x6c414471d8036 0x1ca600d88168e4b 0x226a39ac01b10d1))) (q (q (w 0x6c39147398036 0x181600d86048e47 0x1c02043c01b010d 0x6c39347018036) (w 0x165e00d85968e4f 0x13e22aec01b0ab9 0x6c40844f98036 0x1d1600d88488e7b)) (q (w 0xdba278c01b09e1 0x6c35d436f8036 0x164600d85908d77 0xe9a3a3c01b1031) (w 0x6c1cc43a78036 0x12c600d84b08733 0x1bfa00dc01b0e31 0xde238cc7770946))))) (q (q (q (q (w 0x95c30447578a6e 0x128c3644257900a 0x1d6e09e87408d93 0x17923afc4a30d05) (w 0x128c37947618946 0x1c1624287048ed7 0x14fe155853f060d 0x1dd23bfc4a30d71)) (q (w 0xdea38cc7190906 0x128c2e247658eca 0xc8423680468f07 0x21e3a580868643) (w 0x72236c0570281 0x200418547a583e6 0x1eee024812c8f57 0x144a3efc83b0749))) (q (q (w 0xc2a1c8c3910726 0xbec19643938546 0xb842aa47ff8932 0x20061db83e88aab) (w 0xc2a401c2f50651 0x3bc09f48058ef2 0x187c14386689017 0x135424e481182c2)) (q (w 0x20663b48598902f 0x204640884fb0dc1 0x20a602481050259 0xc4a08bc117075d) (w 0xcd41d242eb85d6 0xb2c3cf86f4908f 0x16b2424c3a5058e 0x1d02425c7510636)))) (q (q (q (w 0x2c405e876102ee 0x135409f47618ea2 0x51c3ad485b8a56 0xcd430383ad01d2) (w 0x16b438c837b0662 0x13543a883ed02a2 0x51e29287630a56 0x51c3b085610ebd)) (q (w 0xc2c3a883ed0d92 0x16b20a3c84b0efe 0x51c155876b082a 0x212c3bf86c900ae) (w 0x1d442d683270f06 0x51c2ad8740828f 0x14961b2882e828f 0x16b43ba831b028e))) (q (q (w 0x201423641478ea2 0x10540a3452b80ae 0x12a43f941478b5a 0x12a425386de8b5b) (w 0x1b2625486da8c0f 0x1b7238cc4a70df5 0x14e40a347418952 0x1d6e25486e08ea3)) (q (w 0x20923afc4a90ced 0x12240a34761894e 0x1d4430383150542 0x1d462538694862b) (w 0x1b4a3b5c4a70bf9 0x129c30e477f894e 0x201625385e08f07 0x1ab2412c4a70d89)))))) (q (q (q (q (w 0x16e2425c3150952 0x76c129485f8952 0x129c37841e183c2 0xc5425386b490d3) (w 0x21be0bf83ec90d7 0x1cfc1bb82cd0611 0x134415682a50ec6 0x15c0a0852b099e)) (q (w 0x150c1e583a0899f 0xb243fb850f01ee 0xb2629e873f0612 0x3b43a8821108ed) (w 0x2182076c3a90662 0x21243b043cb8902 0xa9443482cd082e 0xf2c41282ab055a))) (q (q (w 0xa8c29e873f0612 0x13742ce84cd09a2 0x1d643b5871700ae 0x5f424587830b82) (w 0xc540a381770b6a 0x54425386e90c8e 0xb363bf860707da 0x13441b6838b0591)) (q (w 0x49423684cf099a 0x1e0c0c180af00ae 0x191c2548147091e 0xfb40a886e90d46) (w 0xb34402877f0c0e 0x129c2e082a5055a 0x122419142a58ab6 0x181c0a382a5055b)))) (q (q (q (w 0x181c1568146854b 0x2be057852a855b 0x1704057855b0f05 0x54425382a5055a) (w 0xb34402860707da 0x3f41398750815f 0x1e0c0c1859d0266 0xd74049809d0ab6)) (q (w 0xe0419682fd0902 0x1dfc1f68151028e 0x170405786c5059a 0x181c18a8759094e) (w 0x14ac0a487828127 0x5442e080930156 0x24e253860707da 0x1d6404982a30795))) (q (q (w 0x51c05786c5055a 0x15ba049c4a7062a 0x19fa057c897113a 0x38c3a680cb0f7e) (w 0x1314293802b099a 0x1d4405787830306 0x9dc13880e90122 0xebc1ca835b04b6)) (q (w 0x1d8417d82f50932 0x1c64245832d0836 0xfb40a883150902 0xc8c2e081470126) (w 0x15c4a70c0e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600871),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,4722776342873476685846),(14,174),(16,127008761372807),(21,1080980470076809295),(22,3383424),(30,856730678146176996341057290266),(35,8707921672962785788108),(38,7563885732483294199953),(39,111611974123661),(46,193138594659002634868287946758),(49,932325396946477086),(52,1139543208487010334),(56,8634058074443668545626),(58,1342130966025822218),(60,932341339932188702),(67,11621863147636018077725),(70,12618090910408166268950),(72,10470252693),(73,131956026122319),(77,133605830647955),(84,104576695564622343550132250),(91,16174973135),(95,716156463526002742),(98,1441220604195110944),(105,86871888756769),(117,123615100178952994481725446),(118,916148172700941998905667510327),(128,14955417426364607916704153666395979791),(129,6715331001493094449206),(132,707150362641645626),(134,309519165923766794971609792538),(136,8486430102296889712670),(139,120410080764063),(143,981886983952629915),(144,15101231311),(156,16980238481),(158,1288047087694594070),(159,1288047087694594062),(160,1288047087694561294),(161,1288046537603203086),(162,1094503916765880527),(163,2064513),(165,1666395091227172914),(166,29922832695026112912244742),(169,1139539913509396685),(171,10551974491763392094230),(173,132506923524303),(183,139104060137645),(188,131951596798007),(194,8080619762471717273746),(199,91819019944070),(200,94018043199622),(201,98416425255046),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,1612398074918617126),(209,16980517009),(210,61479127544630898690383651207710572578),(214,1324114368224616454),(216,118211392749703),(217,8523413684433464967302),(218,129207784546474),(219,1035927981128999046),(228,117660227911766),(229,1751932143837470730),(230,193520556769311),(233,1094503917571096746),(238,1657395039200321581),(240,1414190210337841178),(242,130304208887976),(245,76171182140359338062487722),(246,138554573168781),(256,37782510941167465194053654),(261,2028404386284037923462673126735878),(265,139104395690157),(267,131953610391664),(270,73450582456316567458594962),(271,15100780697),(273,12013895848),(274,16980476085),(275,968361341193633816),(283,111838846701082762631987255),(284,118210789040295),(285,117653515804703),(289,1765440744233173016),(298,819740897712545809),(299,963870386419859479),(300,623994323982922532391624294432),(306,76171181910646608464576544),(309,2535548817784198423396314847182882),(314,1139514620849135674),(318,579393721486876025016562384936),(334,3514715),(339,9298240006262598221958),(343,129207784546506),(344,120410953375948),(345,123615100291544634567647238),(346,14462706763836066160646),(347,15100797081),(350,1040445326933483655),(351,1040455773166362759),(353,8486466158039661658246),(359,12175256455500821782538),(360,15089945614031377539106),(361,100957481266341228218777670),(362,120410617798861),(363,1139539913509298381),(372,1053962723422486732),(373,8634058125027579117706),(376,13429788193594314154028),(379,1504258906229694478),(380,208915598639157),(383,1094501167718375630),(386,183623744045126),(387,1504245711217672206),(388,183623744045070),(389,183623744012302),(392,122407096840658888262115334),(394,1695873),(400,8892389113700351164622),(401,15101231249),(407,819754099772031030),(409,1040418382992457758),(412,12618090908207934595091),(413,53199119357155448965939336),(414,12470404365078758055954),(415,12470512453119216607250),(416,12470512453668838203410),(422,133605092409491),(429,1089991520709935306),(431,10551929453568162258958),(436,9298140877039728304144),(439,316941969902793790093026131999),(441,1089991520709894349),(442,12617969311018801217558),(443,1540279456911474710),(444,1540279456911376406),(445,1540278906820018198),(449,118207566995527),(451,932356186829086859),(455,7896044216647773003834),(456,123314123386405014953541657),(457,183631797149710),(458,14698496147),(460,576529479364337756),(463,1558296054712647754),(464,1558296054712647706),(465,86871888822305),(466,1558295504352788506),(467,4722884429816101527578),(469,138548666662967),(473,7600896314770914394139),(477,1896078671618916402),(480,123314123386407213708361757),(482,123159664664662),(486,68725987041340),(487,1585335794821423189),(488,12987016787981905813536),(489,38689205310367193228328982),(490,562999986703556637),(491,4422075381112613579960434238414870),(492,102264782405687),(493,8301872591221211742263),(494,1008919576832491553),(495,1053965468711075873),(498,86441553801713007995387935),(499,1062978719373934731),(500,1585337444088905760),(501,1585337444088872992),(505,194621209395299),(506,229255892582450),(508,15705358563),(509,16242229475),(510,16242262243),(527,981871586695659553),(528,11843327642267988451354),(531,8966135553199758000274),(537,8670987641972487217325),(542,30225285546889652440727562),(547,117570471193471488694116358),(549,277331515939561726010775109666),(550,307042076882487431396084695084),(551,1094498968694874259),(553,1085496717980950733),(554,16616688732437931716369072554770653190),(557,10551947470165694996494),(563,8855274911783164182555),(566,10551893412126692392977),(573,277328793864097631546246447120),(582,1135040163112337620),(584,1666395091227172946),(589,68723436552224),(590,3539072),(597,14351864145614343323654),(598,1085496717980590253),(599,14499438098204019736582),(600,188030850195478),(601,14315123789751604543522),(602,14942159955973048975366),(603,15089733908562725388294),(604,15089887040847405711394),(605,3449143),(606,76171292834334579537576138),(607,3514655),(608,3547451),(609,316950432973831408656149200956),(611,14315123791400871985186),(612,3318043),(613,3383583),(617,12987070839973862924320),(618,3547423),(619,14499591230488700059682),(620,117570471175457090184601610),(621,15100797085),(623,120406859243667),(625,3186987),(626,13209463093723405279270),(628,123159128400016),(629,13208332681418425950259),(630,1094498968695120058),(631,18136064257745605194104854),(632,68727060914224),(633,3547447),(634,8043744286519219970071),(635,16174973073),(636,576493741612089370),(637,1843233),(638,14362820694),(639,111829881547431942942285874),(640,129207784136843),(641,711649014735487006),(643,576529477954658333),(644,3547457),(645,14430126215),(646,16617114724944771795730637837180223498),(648,120410752016587),(649,15052993570294320398402),(650,1062978719844090062),(651,9298140884736309698590),(652,113812742193227),(653,2072780),(654,12212194965348715659298),(656,3383631),(658,126458267345102),(659,10551893412126692425745),(660,3514703),(662,3187027),(664,465561775529117575924051373723523167567906),(665,2892119),(666,14698602643),(667,3514711),(668,16980517071),(669,13356005721448725102666),(670,3416411),(671,3800470679781707956238),(675,1035908187906162790),(679,3514721),(680,563003285842427935),(682,73148092692946082948235378),(683,139103992914077),(685,159),(686,70375254491168),(687,3481959),(688,183),(689,3416427),(690,3481963),(692,8966135548799832473746),(693,563012079788097568),(695,1080944184179867760),(698,139104395567261),(699,14020102025498220527661),(700,1008926173902356513),(701,1053921485226065969),(702,3416435),(703,3449203),(706,5756041752418271895585),(707,38219138714800128892264596842663231622),(708,1053922586415644778),(709,10551929453568162258970),(711,1094498968963571890),(712,576493741612023834),(713,12507189738243388162054),(714,576511335945879578),(715,70376462499922),(716,3408000),(717,12322888965331752706122),(718,2914900833214291722257),(719,3506304),(720,1090000867430719627),(722,123155906789409),(725,563003285842886688),(726,1008905284121591937),(730,15100747921),(741,202317723697249),(742,10671554584),(746,8966135551550222188726),(756,70372771102752),(757,127008023109782),(761,86441406191729420733243409),(770,68723436568618),(771,16107962497),(785,11031450212346624032774),(786,120410952933523),(788,819735405792378934),(790,837749804301860922),(792,927821796849270862),(793,38689205287875036433350678),(794,14315123807345938333762),(796,981864992377716826),(798,8265127720761850642528),(800,837768498281513018),(802,810742502202261534),(804,1504261105521385542),(806,1094503917571063974),(808,1134987379708313724),(810,8264979100320718872634),(814,187),(815,24696987665),(816,8486321992267675230262),(817,120410080518283),(818,129207314391179),(819,1139543208419901470),(821,73148498570861901959028942),(825,3440768),(836,576478346570022926),(852,123705595469969),(861,576514084724908064),(862,9334831712004035788945),(864,98967590625448),(865,13825957966),(868,126458870636646),(896,8389533803),(897,1008906382692761633),(898,8966135553199757951144),(899,1504255607157899334),(900,1292603465826435104),(901,10551803340134145040406),(902,10551947470165694996502),(903,8264979067335235330075),(904,11585118278274758623261),(905,8486484160886587252763),(906,38689205292352794718846998),(908,133057014145138),(909,3473536),(910,1012735900356279738309762277394),(911,127008023134415),(912,129207784603818),(913,70375254458400),(914,576493191252230170),(915,4722884455657577693222),(916,576478346570055702),(917,1990860),(918,14228775057),(919,86441775180671684450902047),(920,1080949679992578107),(921,9335137998015014060238),(922,1504253408134668358),(923,10551974509357457203214),(924,55497419007053436558225097851637645378),(925,123155906691105),(926,28455182449),(927,3481935),(928,128657893892202),(929,123155906568222),(930,563012083009732650),(931,4722722284834474082321),(932,3383643),(933,2842939),(934,3416379),(935,2580767),(937,123159933100122),(938,1008886590141939808),(939,1932092624492609558),(941,133055940403314),(942,118211795427475),(943,123157517180982),(945,3449175),(946,1292580927314640918),(947,108207347069405839422177310),(948,3416445),(950,139103993176252),(951,120410952876179),(952,1094504467595583658),(953,1657393389933256801),(954,16175079636),(955,16980517089),(956,2744607),(957,6715317436811363737627),(958,6863008500583537827867),(960,1504255607157899278),(961,131951999590430),(962,120410617798795),(963,138548934582331),(964,15772262570),(965,815239504021627016),(966,129207314800794),(967,8633787858466026315806),(968,8929278060856559296542),(969,8634085096041432768608),(970,1914086472320409614),(971,9334867740801054752921),(972,8486340030308973068315),(973,3481969),(974,1414199006430904346),(975,139103993151661),(976,138554573168812),(977,120410080493651),(978,96768433111182),(979,76171182131347190535807180),(980,2028404384168011861222355525255174),(981,1504320478343520270),(982,1058466322848465038),(983,1139543212648317098),(984,1062225701984066208323351543830),(985,13355924648408021327914),(986,1666395090623094871),(987,13651108582383788974135),(988,124806650757288),(989,5903665253400882323595),(990,8043618117555973234715),(991,11585073225236054728730),(992,133055269986450),(993,13355960682153647882282),(994,133605361377415),(995,815239504021627030),(996,1058466323049865370),(997,14698102867),(998,927840490828922958),(999,8966104026352293486731),(1000,981870484633411611),(1001,3449191),(1002,1040449725315760270),(1003,8265123242997524987979),(1004,963853886832238615),(1005,1736907),(1006,120410953367759),(1007,12766115222959639707671),(1008,14429634631),(1009,792729752825872427),(1010,133605361377430),(1011,129207314784410),(1012,133605361361050),(1013,133605361377482),(1014,14697521179),(1015,85771571437601),(1016,13208332681419566997542),(1017,1008905284121591904),(1018,563003285842837578),(1019,2028466290842674116885172300431366),(1020,1292566082363932698),(1021,761196308224721041),(1022,711654509138894875),(1023,1139542660946034832),(1024,12987084341976249245728),(1025,131956429406411),(1027,231454110662726),(1028,133605361377434),(1029,10551803340134145040398),(1030,7933050324479871901834),(1031,120410281820299),(1032,16241279009),(1033,16616688715104353277841031299877453839),(1034,11585118260681968443421),(1035,2351232),(1036,3121280),(1037,1414162721943052317),(1038,15033868417),(1039,8855491110951476633678),(1040,133605831123122),(1041,959354692097482888),(1043,2068998919981883390543564107759622),(1044,5903674262249404506251),(1045,708177872841491411418101317646),(1046,1657395039200706577),(1047,126458267320526),(1048,1941716),(1049,1058470171944280203),(1050,1728716),(1051,76473450479738995181469900),(1052,1040455772629491847),(1053,14429085719),(1054,129207314825421),(1055,1914089222441812010),(1056,6862891436128740794384),(1057,129207314800787),(1058,86871619936289),(1059,12765664862997775466522),(1061,15033442382),(1062,8486484144393913065499),(1063,981883686357368922),(1064,9298140900131283918875),(1065,7383693401798483610300883088785451),(1066,8670987639219748421766),(1067,23878867747289217819189265),(1068,981871590654828571),(1069,1508723469435748366),(1070,837753100084658209),(1071,123154967044112),(1072,1089990971021230278),(1073,118210788843673),(1074,1094504467595583690),(1075,118210789040281),(1077,16107184206),(1078,120410080534685),(1079,15100780689),(1080,262473513392650549699564290058),(1081,2515266406971510306941989988876316),(1082,129207314841803),(1083,9334831710354567012497),(1086,1035914782559707169),(1087,5829828728713110102049),(1088,1139543212648317147),(1089,1058470171944501387),(1090,127008022642823),(1091,1090000317138518221),(1092,94904698711896048877920306),(1093,16617195854583186365523331486006263823),(1094,203417369329699),(1095,203423812050994),(1097,14698102859),(1098,1053962723422486667),(1100,203423812051042),(1103,120410282090635),(1107,1666450069694341218),(1108,1666452268986032226),(1113,986403780941152395),(1115,133605092925590),(1119,7859263322892843270280),(1123,1035948325248606414),(1125,16980385999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c07180c90331 0xe541ad82790122 0xbec17a8499075e 0xc540be81c3065a) (w 0x67c0d0860707da 0x1ffa048c1470902 0x51c18a811704f2 0x6841f681830fb6)) (q (w 0x181c1918091033e 0x354076867e8123 0xa8c26683850afa 0x43c2ce85270332) (w 0x1f6c1d7839501d2 0x54404881730f06 0xc8c2e0809307da 0x120438c84a70c0e))) (q (q (w 0xd6a015c1470056 0x24c240802b0fb6 0xae0a38489028e 0xd5a048c00b05cd) (w 0x2be24480938cd6 0x51c21782f5106d 0x1de429340e3862a 0x216c18440ed8612)) (q (w 0xea41d682c701d2 0x15c0d1885e822f 0xac2ad87770e86 0x12043e04133828e) (w 0xc2416383950752 0x1d7c1af84d10e7e 0x1d0c0a381330ac2 0xc1a0a4c36b0ab6)))) (q (q (q (w 0xe141d782a3058e 0x50409f80ab01d2 0x160c2c084d50e7e 0xcc4248874082e7) (w 0x20bc36483fb1102 0x5cc0158315082a 0x1d6c099855b0e86 0x51c0a483c50902)) (q (w 0x106440e85ac8293 0xac0a485a50aea 0x51c3bb81470ab6 0x106401541498056) (w 0x60e3ca84d082e7 0x20ba0ccc48b028d 0xfc429f83c5015e 0xfec07187410596))) (q (q (w 0x16b422e84810eb6 0x51c20a86c90332 0x5cc099802b062a 0xac3bb81490ea6) (w 0x1ddc425402b828e 0xae0a3802b10d6 0x1a22057c3350741 0xcd41bd40e38056)) (q (w 0x51e015802c8267 0x12620a4c02b0ab9 0x5ce22e87af03c6 0x66629c82830cb1) (w 0x15fc0cfc21108e9 0x66433886730343 0x1a1a0ccc02b0a72 0x14e435b81990d86))))) (q (q (q (q (w 0x1ac424086b707e2 0x1f320ccc4150a72 0x122c24c81e30832 0x66435984510f5e) (w 0x12041fd41998a72 0x15c20ccc4150332 0x9ce23581c3805a 0x166213cc3bd0a0d)) (q (w 0xab62be82a58056 0xdea164c02b0b3d 0x206424942cd8a6e 0xd5e0158596862b) (w 0x16621c5c5370591 0x63421443c587ea 0xc0c1bd43cb8312 0x17a2181c3a50286))) (q (q (w 0x1cfc38d437b8056 0x13f4140861087eb 0x12fc164423b8476 0x4b2248c13d0837) (w 0x159438d44a78146 0x10ec24f83148953 0x13161158406862b 0x196a267c02b0939)) (q (w 0xe920e4c1c904fe 0x19f419a84d18596 0x125a26ec6750ce2 0x71c3d445079032) (w 0x4fc1298031002a 0x1d342cf84bf0e52 0x6425a450f8b32 0x14ae3838781005e)))) (q (q (q (w 0x14fe1c4838d0a25 0x1572076c05701d9 0x1c8a250c4a1078e 0x7fc2f445438056) (w 0x9841bd45818056 0xaac3ab859e8b2f 0x167601586728b33 0x1b7a283c2630a0d)) (q (w 0xb2c07645ad82c2 0x181e2e086f50d6a 0x33e06780d50add 0x10a206ac2ad08e9) (w 0x3f434a44a98952 0xbcc22546118da6 0x12a601584a88897 0x1c9232cc2630629))) (q (q (w 0x1d3c40a465b8422 0x1b0e24f859e8cd7 0xd942a887dd0da9 0x1cb437084890dfe) (w 0x1f7a2a8c811063a 0x187a364c70d01fa 0x1bea2a8c2870aa2 0x98c2494717863e)) (q (w 0x10c238cc02d0b1a 0x11a2392c49903c6 0x15c412d84990872 0x126c01685e90dfe) (w 0x1d0601586971022 0x1b5407483650759 0x1b1c1f2858b0e5a 0x156c30f88110aa2)))))) (q (q (q (q (q (w 0x131a2a8c2830d02 0x14ac3704743888e 0x8f42f181970d52 0x192c37586a50482) (w 0x3d41d785ff058e 0x156c30f80e901de 0x14ae015859f0a52 0x12d4128825d032d)) (q (w 0x2cc05c80590416 0x130426a8729027e 0x1b522f1c02b093a 0x1adc2f180fd0a56) (w 0x1a9424e84d50aa2 0x187c408864b0dd6 0xa0c340802b0ab6 0x7fc0fc86690b86))) (q (q (w 0x14ae34b874103fa 0x1c5a2a8c81708b5 0x115409f45e38a56 0x2e411e823f04be) (w 0x127434485e909aa 0xd442aa44558056 0x3a41c081b1075e 0x116c09f86c70daa)) (q (w 0x1a2426a80ab017a 0x156c30f8811093a 0x97425945558056 0x17fe09d84d904a2) (w 0x82c2ff87430e51 0x17fe015849d0982 0x17fc0fb825f0bd1 0x14c02a802b047e)))) (q (q (q (w 0x192c37586a50aaa 0x1a042ad861f1022 0x170c34b801d0506 0x74421b41f78bc6) (w 0x1b24363455585c6 0x220428a45e387ca 0x1146228841507f6 0x124c24a81df0895)) (q (w 0x163406281bd047a 0xac408864b0a0a 0x114437f802d04c6 0x1bec01582830d02) (w 0x17fa225c01d083a 0x97c11f805900b6 0xb4282829308aa 0xc942e144518056))) (q (q (w 0xac24e84d50a4e 0x1156408855b0c3e 0x3f436a82f5075d 0x156c30f845501d2) (w 0x204416585e288ab 0xba22e1c55b0c3e 0x11542e186d5106a 0x19a414186810df6)) (q (w 0x127426a859f053a 0x14ac22586f70056 0x7de34b81f70d6e 0x137a174c2df1105) (w 0xe4c1c2444b812a 0x1156056801a8727 0x54420f83ed0d95 0x7fc3848526883f))))) (q (q (q (q (w 0x17640ac8614893b 0xac2cc452b908a 0x170e3c986da8b33 0x186c30e87730c41) (w 0x1d8c3e583768bc7 0xac0e143778ce6 0x4ce15581328387 0x17ea325c14b0da1)) (q (w 0xd941ae46738296 0x1a2628b86148d03 0x1a5e0a880830e75 0x3522aec6890ab9) (w 0x187e30f86190f22 0xc4a1b7c3b906dd 0x19ac38546a585ea 0x1ade074812c8cd7))) (q (q (w 0xfa2363c1711051 0x12941f546c9894a 0x1b863c288948dab 0x21c237bc7851165) (w 0x127c1cc46fb8312 0x5c60b883ec8733 0x141a24fc02b0525 0x129439145078946)) (q (w 0xc8618d8320894b 0x1ef2133c2670aed 0x3f407645778fa2 0x3b618086cb0fae) (w 0xf1c1d781090bdd 0x3b42dc46ff872e 0x1c2642e868c81db 0xe8238bc87d0db5)))) (q (q (q (w 0x2b433a43a18662 0x214401e47418bae 0xe409a403d8c42 0x1a1a01cc123023e) (w 0x47e30786ab01fa 0x11fa091c0fd09a1 0x1a3210dc3530436 0x185435686dd01da)) (q (w 0x13462d6861c81db 0x16b60a881310b49 0x169a3a1c23d05a1 0x18523a8c61d03fe) (w 0xee435c455d8aba 0x28606080a08ea7 0x1e1c2f7826f0d31 0xe601c812e84df))) (q (q (w 0x10da3a9c7530d55 0x196a0f2c42f03ca 0x5942dc465b8056 0x1f3a3abc7ef0bee) (w 0x105c0f2475985ca 0x65423f475b87ee 0xe041d68193012a 0x1fac1a7850b05ca)) (q (w 0x1d7e101873a85cb 0x1d86012817501bd 0xc1417782970e71 0x1dae24281e48ec7) (w 0x125c17c81df0965 0x1bea0efc293037a 0x944127803503ae 0x80c1028644892f))))))) (q (q (q (q (q (q (w 0x19c012833a8ef3 0x2361c5808c8677 0x17a203cc0790039 0xc74069477f8ea2) (w 0x1e0e32e860a8f03 0x17ba38dc02b0e35 0x1f4434580f10ffa 0x19c429385ae81e3)) (q (w 0x1ca42cf80bd097e 0x12760ae849c8f0b 0x19d23c3c15d0b5d 0xac3bf477d8efa) (w 0x18740aa85fc8eff 0x7341c683c08f23 0x6ec203479387d2 0x116622c87248f2b))) (q (q (w 0x26a392c483016d 0xfc4348409b87ee 0x198433e47a98d26 0x11b402b81828cc3) (w 0xfd601583f48307 0x18720a1c41b0285 0x182220dc5c102ba 0xb8c1c345c18f0e)) (q (w 0x1ef602b830a8f0f 0x30e03280c3029d 0xcd43e5c0fd0749 0x1bac3da86be8f9f) (w 0x186a35fc3ff0d9a 0x13fe30c861309fe 0x1bae2cf87230f61 0x1c8e04c80950f91)))) (q (q (q (w 0x16923d8c4fb0b49 0xa2c23547818f02 0x7ae0f584308faf 0x1f7631087010c39) (w 0x8b433c866f0a1d 0x7ec11081890112 0x126c2c884f90e52 0xa820fdc4a304c6)) (q (w 0x4540ca44a38d4a 0x1f941d680d1019a 0xae425140d1869e 0x87406881848573) (w 0x10342ea40d1869e 0x103410d45d586fe 0x190a10dc37f0baa 0x17560c4818d0f66))) (q (q (w 0x50409e8055088d 0x7de13f81f68fbf 0xe92109c2710425 0xa7407b87290116) (w 0x7dc334408b8b3e 0x1d4044862283ef 0x786129825103c2 0xc0a138c02b0b21)) (q (w 0xc2a181c337016a 0xcde252830b86e2 0xb7c15d80770625 0x16461fa864880ef) (w 0x1dd2311c86f0b45 0x1dd2334c31b05fe 0x105418d85258a4a 0x21bc07785c68e53))))) (q (q (q (q (w 0x1ca43eb85e08b8f 0x171c1d347d78056 0x15840ff85cf0b46 0x1ca42f087d70526) (w 0x15c4282855b0b92 0x7dc27d802b005a 0x7fc0ae849a805b 0xb601685d08527)) (q (w 0xe8c2e4815d0c45 0x7fc2d145c78ab6 0x1794241856b0646 0xb42e385d10902) (w 0xb632e87290bc2 0x15ae02b87ab08d9 0x18d22e3c64d03ed 0x21121dac3b5076e))) (q (q (w 0x7da1dbc5d90b9a 0x15c338458f8b1e 0x2b401645cd8b5e 0x11fe23f81f68bcb) (w 0x11fa105c20b049d 0x11c619883ef08e2 0x1f62311c0bd0391 0xd340fb45e58bca)) (q (w 0x1cc43c885e8869b 0xf022f4c02b0d2a 0x16c09d80eb0c66 0xac13940eb8056) (w 0xf06015874684e7 0x168e2d381590b45 0x168c0b4815d0b91 0xc861fb832082bb)))) (q (q (q (w 0x12fc3c2835f0ef9 0x1e722cfc02b0b3e 0x3dc18145a381fa 0x84411e84968607) (w 0x1dc40fb464d837a 0xd3e1a781f68e53 0xff21fbc3f703ed 0x11bc1ae43fd88de)) (q (w 0xfae01583ea86bb 0x7da243c48703ed 0xd240fb4345868a 0xd561aa81f68693) (w 0x11a21a9c35303ed 0xac23244698056 0x124e015849288cb 0x12521f4c02b07d1))) (q (q (w 0x120c0fb44958056 0x86610c81f68907 0x1682235c02b08d5 0x11bc3e045a188de) (w 0xfee23783fa8e8f 0x7da261c02b0985 0x12040fb47718fd2 0x1c5601587148903)) (q (w 0x7da3cec46f10c1 0x21940fb47ab9042 0xd6e237835a8f83 0x7da3ebc46f110d) (w 0x12f40fb421d843a 0x1236237848c897b 0x7da393c02b0e4d 0xac1e947c58f8a)))))) (q (q (q (q (q (w 0x13b627681f687a7 0x13e22b4c56903ed 0x20240fb44f98056 0x1f963f281f68fb3) (w 0x772213c42703ed 0x74c0fb41dd8056 0x1aee01586ba83a7 0xe9a319c02b0c65)) (q (w 0x113c0fb43a78056 0x6e015801a889f 0x16523f4c7eb03ed 0xac13c45958056) (w 0xf5e01583d684f3 0x200223ec47d03ed 0x11bc04947eb8056 0x1c1638281f68127))) (q (q (w 0x1152287c02b0a1d 0xac1bb44558056 0xdbe015836e86ef 0x187a1b9c46f06e5) (w 0xac1e2461f88de 0x1276015849c878b 0x99a340c46f0d01 0xac3c242678056)) (q (w 0xb9617281f68f0b 0x7da3adc75b03ed 0xac4164485890a 0x154601585508fdf) (w 0x15723c9c02b0f25 0x1d640fb455d8056 0x1c9639281f68eb3 0x7da0efc02b03bd)))) (q (q (q (w 0x3440fb476b8ed6 0x26e04d81f681a3 0x1afa395c72b03ed 0x22dc0fb46bf88de) (w 0x1c6601587188ffb 0x7da17fc2ff03ed 0x11bc3754145828a 0x86c0fb446f8056)) (q (w 0xae015808a8437 0x7da045c66903ed 0x75c24f41f78642 0x8b4259825f049a) (w 0x1304284823f047a 0xc863988694849b 0x80e10282030019 0x20fa043c0870e21))) (q (q (w 0x48a102c71b07e2 0x1c9c34846698662 0x129434646eb8d26 0x129433f47118d2a) (w 0x20062da85ae8fff 0x211a013c0270105 0x58c2f648058066 0x594400867682c7)) (q (w 0x16d4381416582ce 0x40c253862882cf 0x1f603e805f00ca 0xa1c35e81c1040d) (w 0x3920e0c0a709ee 0x704082c105017e 0x1b1c05f80dc8383 0x70603e80830382))))) (q (q (q (q (w 0x53c08181290ec1 0x1f40e08049017e 0x1af43cb832e80fb 0x1f401280290206) (w 0x17b203ec15102ce 0x173a03ec07d02ca 0x19da0b1c07d02c6 0x1f42e7816b10de)) (q (w 0x58e2e0807d82c6 0x58c0b684db0ced 0x16bc12a807d0b5e 0xa1c329407d80fa) (w 0x5540b2c60902c7 0x2fc38141558bda 0x30c38140dd81ba 0x54409480a30c52))) (q (q (w 0x54406e81550092 0xc8a061c1550092 0x5540a880c31046 0x3760a880e68187) (w 0x39e0f3828104f5 0x4140aa81510261 0x374052870301ce 0x54406180830d52)) (q (w 0x18a203ec15500fa 0x1c0a02fc05f00ca 0x374051805f0d52 0xc8a02fc07d02aa) (w 0x79c13d4065814e 0x1c0c035865280fb 0x552035c1550d52 0x1b1c05f40c38d52)))) (q (q (q (w 0x1c0c081814f01b6 0x17c012815502a2 0x170202fc0c300d6 0x37a02fc05f02c6) (w 0x5a42d7406580ca 0x17c0ac85ce80d7 0x18240b8806a817f 0x17c2e78155017e)) (q (w 0x1ac0b5867680d7 0x11aa035c05f0b9e 0x7fc13940bf8ae2 0x30e33f886f0b5e) (w 0x12fc06ec5290ad5 0x173407182c904ae 0x1824035831b0ce2 0x21bc0b1817d0b5e))) (q (q (w 0x15aa061c3ed0186 0x52206fc4cb0a42 0x156c03440e78772 0x1d5c1d780e90b16) (w 0x13a43f481c90aea 0x8a43ba80b709ee 0x1a626784d5090e 0x11d2081c0e9074d)) (q (w 0x1ea411b41058456 0x15fc3e986910d26 0x3a43d141298b3a 0x8441d3847702ab) (w 0x16742bf82f50252 0x78c1fd87af0a36 0x117424c825b082a 0xe9a034c0690426)))))))) (q (q (q (q (q (q (q (w 0x131423a412984c2 0x16742bf87d302c7 0x59c10987a882cf 0x1a420b4c3fb02e6) (w 0x5a622e816902de 0x4a642681290bf1 0x7143d7807102c5 0x9843df824f01e6)) (q (w 0x133c260821107f6 0x4a42ce857f0fa6 0x1c6034857502d2 0x4a403881730ce5) (w 0x5a4108859d0afe 0x1054034857507f6 0x7d41bd40698902 0x1d540af801080e3))) (q (q (w 0x163c04b87e481e7 0x2543f24097843a 0xeb402287c50c52 0x16ba094c34f0fd2) (w 0x30c2da85ed10ae 0x1cd439c415f80d6 0xe3416481490a52 0x19bc33c85430712)) (q (w 0x4a40e4839700d6 0x57c33b4169883a 0x4dc12b866d02d2 0x784232415f8252) (w 0x3bc134880b00b2 0x19dc26a80c30bda 0x1294267879b0e9a 0x189c341873d054a)))) (q (q (q (w 0x1204336806b0cde 0xdc405d841d0cfe 0x5a60af81290392 0x88c00384ad0365) (w 0xa841a487ab0ad2 0x171c0df816908a6 0xa8c155867b07ee 0x1e09481c902be)) (q (w 0x57e03587ff0ced 0x1c420b4c38d0fed 0x5be384868d071e 0xf120b8c2cd0591) (w 0x7061088173866a 0x1d520f0c43b0409 0xd2415041e390fe 0xec022812c83cf))) (q (q (w 0x1161c3801c8077 0x482103c17b0f75 0x2643a3421386ca 0x7c01186a503ce) (w 0x8e2b0809901b2 0xd62038c07103e5 0x8e04c802306ca 0x36601183450e59)) (q (w 0x6440ca830f086d 0x876039801c83cf 0x8c064809903ce 0x6c32e862c83cf) (w 0xb8c281863901e6 0x2ac06481e70626 0x364011837d0132 0x1a2c3ef863481b3))))) (q (q (q (q (w 0xf0c34e86370d9a 0xda425f88510772 0xb24248854306c6 0x7c25140f38292) (w 0x35c011834506fa 0x35e04c856101b2 0x35c06cc0990d01 0x79e3c3801c81af)) (q (w 0x79c0c88195086d 0x35c3d682df003e 0x35e011837d0132 0x140c3aa887f0281) (w 0x2640558051003e 0xdf416484bf0626 0x8c1be80450046 0x11601183430a22))) (q (q (w 0x264281801f05d5 0x35c011804506fa 0x145c28c839e803f 0x18541be83310902) (w 0x114164829d0c26 0x8443c141e78046 0x8740f3878f08f2 0x16742bf8331003e)) (q (w 0x35c2b086090c32 0x1e41a282b8803f 0x1e6011801f0132 0xa7c30d851b0fb9) (w 0x7c03c879d082a 0x11406b802306fa 0x11602280d8803f 0xee0a8803b0b49)))) (q (q (q (w 0xfc42ce82110775 0x1e62c485470c5a 0xd1407180510945 0xdf4022801f0156) (w 0x1cb439d401f8046 0x8c0228345003e 0x14cc1ba401f8426 0x156c00f402387d6)) (q (w 0x19b41008682803f 0x182403586770cea 0x23c2c98340808b 0xaac2cc817106c2) (w 0x38c248802f00b6 0x3663a8849e81af 0x79e34d80bd0961 0x84e38f801f0bd5))) (q (q (w 0x31210ec2870c19 0x1eda111c2630c9a 0x1f2a11bc2990536 0x8da12ac299052e) (w 0xfd41834237855a 0x95612a821c84af 0x167211bc2370d09 0x1a7c14d8295100e)) (q (w 0x195a140c41504f7 0x87211bc23704fe 0x95434e809703ce 0xfdc164829d0a6e) (w 0x9ec11b827f0d0a 0x1a9a0f3c2290cae 0x1c6c2b2853b0902 0xa5c11b81e70d42)))))) (q (q (q (q (q (w 0x79e14086a30536 0x195c0f382830cdd 0xb6440683ac83cf 0xfdc23e87aa843b) (w 0x171c0d7801c846f 0x7bc2768720835f 0xfdc0d985c704fe 0x120c0904255835e)) (q (w 0x8dc1ac427b85ce 0x6d413d800b0ad2 0x171c13f81ef03a6 0x9540d783f70366) (w 0xfdc11a847e8367 0x8d43d541ef8b8e 0x8d60d985c707ee 0x7bc11a823906b1))) (q (q (w 0x7be00581b30b8e 0x6fc1fb87db0ed5 0x8640c741bf8b8e 0x6cc0f781bf0f56) (w 0x63e1fb85c7035e 0x6be24183f70e41 0xa820d9c30d05cd 0xa820dfc457090e)) (q (w 0x48428a41ef8f56 0xfdc0df84870433 0x8661fb8218837f 0x86414f830d008d) (w 0x11e0c783f70f82 0x6fc14f81f70979 0x63e0d780470856 0x11e0c78831008d)))) (q (q (q (w 0x3ee02c80fb027d 0x63e202838308f1 0x6be3d382df055d 0x3ca0dfc7f90279) (w 0xa82079c543071a 0x12143ad41f78ffa 0x86a10cc1f705ba 0x8640c88353089e)) (q (w 0xfdc0fb81b5110a 0x3dc00c88268433 0x12440b8838d005e 0x79c19a808d01c6) (w 0x6343f8863e8437 0xb142c84235830e 0x143211bc1e7076a 0x204c405423983ce))) (q (q (w 0x12fc10681d7037a 0x124427c82710bd2 0x187437486470592 0x1e4419085fd0d2a) (w 0x8b427c425583ce 0xc8434a827b8922 0x3a400e82830cfe 0x42c3c8861d0232)) (q (w 0x4661d681138226 0x27c08c428186aa 0x4662338254813f 0x144212ac1610c39) (w 0xeb408983af0696 0x158433f42878226 0xa5e0608380852b 0x19214cc3f10de9))))) (q (q (q (q (w 0x13c1d7406580fe 0x4bc09681e900ca 0x206a027c0a302fa 0x1c2c032c4cd0e9a) (w 0x1fe30e85fd0f22 0x44c03f84df009d 0x2f40bc865d0d2a 0x1a542b0867f0422)) (q (w 0x1b1430e82810cba 0xaac39a8148809f 0x12dc270853f035a 0x3e402d8543096a) (w 0xb24294849101c6 0x6ec0b0807f83ce 0x2142ce84bb0466 0x1b7c35a86e90c8e))) (q (q (w 0x1a541088287009e 0x1b1405e82810cba 0x1940ab404f8c3a 0x13e027829480cb) (w 0xd4400580cf0701 0x28c08c40cf809e 0x21406782170142 0x27c140865d0226)) (q (w 0x13e2ad804f06a2 0x1b60ba806d029d 0x1eca042c0c10699 0xa04fc2cb10a6) (w 0x79c25a400383ce 0x33e0f384b68143 0x144a089c1e710e5 0x79c255412f83ce)))) (q (q (q (w 0x5d60f384ae82af 0x1ce20bcc1e70e39 0x79c18841e983ce 0xa060f382b2842f) (w 0x136214ac1e70a61 0x79c223429b83ce 0xabe0f3844c855b 0xe42080c1e70201)) (q (w 0x79c28742b383ce 0xb360f385fe8573 0x14fa16ec1e708a1 0x79c02e42e383ce) (w 0xb9e0f3879280bb 0x9aa175c1e70fbd 0x79c105426b83ce 0xc360f383b48417))) (q (q (w 0x35a075c1e701d5 0x4942bb40d783ce 0x3c609b80f083cf 0x9c2122c24507ad) (w 0x161c24c430f81de 0xea41a18831044a 0x1584021810f04fe 0x1cc00282e10faa)) (q (w 0x1ac33c82b88623 0x83410a86090cfa 0x6e427c83a70316 0x140d381b70dd6) (w 0xfec17480710546 0xc4413780e9070e 0x1584021878104fe 0x45403982e10faa))))))) (q (q (q (q (q (q (w 0xebc17087e9021e 0x1d1c370407185c2 0x162a0dcc4830016 0x1dfc12c80bd0eca) (w 0x6e439683a90662 0x15840e483870546 0x1e0407482e100e2 0x46c087826f022a)) (q (w 0x1cc03882c3082a 0x120208dc2e1000a 0x1c408d851b06e6 0x46c20682e88237) (w 0xb8403982c3070e 0xb841d78071000a 0x210c42a4005803a 0xe540028195000a))) (q (q (w 0xe341c4811280e3 0x1cfc0a481cd0e6a 0x1ce0a385490e36 0x44e37181610c41) (w 0x40208dc73505c5 0x40609982ab0672 0x6e6127803504a1 0x56436f86a90bc1)) (q (w 0x18743c8841b02c2 0x736210849e82b3 0xfc42af857f02c5 0x1bd4128c71b0b3a) (w 0x9fe01886fa84b3 0x13e432d855104be 0xb8611e823f0422 0xa6a12cc2590de1)))) (q (q (q (w 0x55c25942e980a6 0xc4e1fb85688623 0x4d2190c1610c15 0xec2025c04b04ee) (w 0x1d2c05741358216 0xaac12b40af84a6 0x7460e883e684a7 0x52212bc03100b9)) (q (w 0xb24294830905de 0xb140ab830c85df 0xe6c18283090032 0x1f22184c0fb01ee) (w 0x3a085c3510216 0x1a32007c0a30096 0xfb439d404b8642 0xe8a190c55b02a2))) (q (q (w 0xc84012852b10de 0x32407240258ab6 0x13ec0a8852b004a 0xd4409a40258ab6) (w 0x32433181e28193 0x1692064c5a5004a 0x29c15040e58c4a 0x3940f1803b05b6)) (q (w 0x3242d2852b004a 0x4c4052807c8077 0xea03ec049040e 0x3343b7403b89f6) (w 0x53c02083ae814b 0xa8c4314041818e 0xb242948893060e 0x1b40a7863100a2))))) (q (q (q (q (w 0x5ac00883b7044e 0x294012875502da 0x4601d84fb02a2 0xeda020c1510081) (w 0x104142806b0482 0x4601d84fb0022 0x45408385850c79 0xec05284fb0022)) (q (w 0x21641d34011804a 0x10614683a68077 0x14f40918689073d 0x1b632482cb0a46) (w 0xa7c17e84a706b9 0xbec20a8328814b 0x13dc0538206818f 0xfc06d86968193))) (q (q (w 0xca43c4820700fa 0x54428a85a10192 0x1cec2d280490a56 0x3041be81e30626) (w 0xb040088561018e 0x156c27d852b004a 0x29404e835c807f 0x86420a8329053e)) (q (w 0x14ac0a8803f0702 0x4401282c10b4a 0xf7a01fc55b09f6 0x442bc803f0b22) (w 0xa8c2ad84fb07ba 0x105c3dc8514807f 0xf7c24580c70aae 0x15e41ee82a30b22)))) (q (q (q (w 0x13ec2d280250582 0xfe01f80110ab6 0x10203ec34506fd 0x29c03e81510d6e) (w 0x219c03584f700fb 0x1cec2d280490a56 0x80c040878a814b 0x6dc39483de8103)) (q (w 0x10c1d281f30596 0xca409682fb01d2 0x204041802901b6 0xf74295815100c2) (w 0x7439d85a50092 0x219c2bc82c9053a 0x940f180a50a56 0x1e7419883850096))) (q (q (w 0xfc2ad84fb06fe 0x78c024807d0022 0x12c39d85a5004a 0x14ac01f886700d6) (w 0xe12012c55b09f6 0x14ac01f80250182 0xf32012c55b09f6 0x1224089803f84c6)) (q (w 0x32c07040438af2 0x98c24183a700be 0x29c0a884890226 0x185429580fd0b4a) (w 0x12c2bc872d0086 0x942ad80110e76 0x57410f80d28023 0x156c0128011063a)))))) (q (q (q (q (q (w 0x9600f837e8023 0x1aa021c06f0039 0x132024c01d0506 0x1d741c082a1013a) (w 0x42026c0c10146 0x156c1ef40118cba 0x124441d859480bf 0x1ae17183ea80c3)) (q (w 0x33c171406f8786 0x20602d828080fb 0x12a2041c0f70921 0x8ca01bc035006e) (w 0xdc40bc409d8422 0x35c36740a3816a 0x82423840a58c6e 0x4fa060c171014f))) (q (q (w 0x150c3564037806e 0x150c36d40c78b32 0x28427040c7818e 0xcd434540c9835a) (w 0x32e23a84730422 0x1932066c70f0d95 0x2f404e40d38516 0x19ec2f985bc813b)) (q (w 0x3862e682f681b7 0x60c0d485bb00fd 0x36c07080bd013a 0x14a427987d3046a) (w 0x133c2ce80f5097e 0xb7206dc7850592 0x1ab4346867701a6 0xa943a6863b0db2)))) (q (q (q (w 0x55c18686c881c3 0x2d405d80ce81cb 0x150c10d86bb05c6 0x28c08d83d0820f) (w 0x844147824e822b 0x51c28282228237 0x1a62096c2a50e9a 0x4c636b868307ca)) (q (w 0x6416281750569 0x1542046c08d02e2 0x19b43be8107100a 0x2234164829d0cee) (w 0x41e19a82a50afa 0x2f42c5821b0199 0x15f435f888d020e 0xcd416482a5097e))) (q (q (w 0x162c26e41078392 0x53e32c86dc826b 0x1b420b5c6df0dc6 0x196433f416d8cb2) (w 0x19c20bac66d0cfa 0xb8a003c0bd000e 0x33c2ac40a38146 0xa6c11b417987e6)) (q (w 0x19a41c041838a86 0x2a434941a98cfa 0x6d404840a98d1a 0x8240e2842703a6) (w 0x175a048c5a304e2 0x86427e41ad843e 0x13f20dbc0ab017a 0xa6c25942038426))))) (q (q (q (q (w 0xd741b38038840f 0xe60bd8381009a 0xba4386404d84b6 0x6942c184d508b6) (w 0x97411f82110966 0x100c0ff81cd04be 0x2f4101417b81fa 0x57610f815c834b)) (q (w 0xbaa0e6c3c307d1 0x28427342038536 0x135406e422380ea 0x1ae206ec4cf0592) (w 0x8741d74227825a 0x1304069421d8cca 0xb8a142c2dd099e 0x16c2a48281039a))) (q (q (w 0x38c2a181470922 0x16402d82cc851b 0xb7407181f903fa 0x7415e8070851f) (w 0x7215ac2df00e3 0x26c18942bd857a 0x16c204dc7710692 0x2f414642c18646)) (q (w 0xeb440782b085d3 0xbcc2e542b1821e 0xbce20085ca85d7 0xbde0c586050c9d) (w 0xbee077826104f5 0x2f417ec7e509f9 0x99c25c43078156 0x8f40a4806f04cf)))) (q (q (q (w 0x51c2a4858d047e 0xc4e05c8140861b 0xc8624880e906ed 0x20607180810921) (w 0x20405c80b3019d 0x15c18583c08103 0xb2429486870b62 0xc2e14582dc80af)) (q (w 0xc8e11080890571 0xc3a194c7d909f9 0x3a4138430f84c2 0xd163f1801c8683) (w 0x3f415686cd0965 0xd2e02c813e8693 0x94a1a6c0e90f19 0xcc416381710276))) (q (q (w 0xaac07483ad075e 0xd5615684b286a7 0xd66366812d0ce9 0xd760e384430849) (w 0x91c21282f10951 0x97c25c856d08ea 0xbc62ce857f04ba 0x12a400a80330141)) (q (w 0x9241238491027e 0x97c0cb8475042a 0x15fc16484bf04ba 0x87c2ee40338b3a) (w 0x21bc2e242478bf2 0xc3c13f880a8493 0x88a12ec2c9097e 0x75c0188015042a))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c405881b0312 0x130416484bf061e 0x83415c4215899e 0x22624884f90112) (w 0xf4213fc1f50689 0x4ec06b42b98612 0x7e4166425384a6 0xd1616e805903fa)) (q (w 0x14c126c29b0499 0x16f21b0c491099e 0xd9636d85dd0b6a 0xd921b3c7fd0e59) (w 0x18fc33d80ad06c2 0x12fc09f84910dca 0xee403043658592 0xe5c449825286eb))) (q (q (w 0x1004249425381d2 0x4f405581f686ef 0x1d640c241f790a2 0x162a005c34f0016) (w 0x15840034185869a 0x1cb21bec39701ae 0xf74014801f117e 0x1e5c35e83530fe6)) (q (w 0x4411d8151075a 0x4dc39d85a50a56 0xb1c182402981d2 0x10c422c86c0860b) (w 0xa843ce8457081a 0xd4e20b848b0912 0x11ac0fc8389055d 0x150c1f486330b96)))) (q (q (q (w 0x38408f813b0c22 0x4dc141859f0f0a 0x51c2b88549082a 0x123c1a984fd003a) (w 0x181c36940e1883a 0x16442d942838c22 0x11ac0ff857b0b6e 0xa8c157c1470ae2)) (q (w 0xdc412243538f3a 0x15e2a182af00ae 0x15c27e848906a5 0x4dc07080ed0506) (w 0x3741b44057882a 0x38602b81490ea6 0x1b8c36f82630939 0x1a3435680cd0b72))) (q (q (w 0xda41b887bc81db 0x52407985290ea6 0x13f2079c2c90a86 0x15c07680f301c2) (w 0x1342e94057882a 0x11541d380ab0be2 0xd12026c01b05f6 0xa3c070c551002a)) (q (w 0x16c1a240ed8cee 0x1b2c07686de81e7 0x1a3431d86d90d5a 0x19fc18583a6848b) (w 0x1ad434a86470dd2 0xe42e842838c22 0x4f413a80ab015a 0x12fc29486550612))))) (q (q (q (q (w 0x19b438882c90292 0x4dc347862b0d16 0x151417783c8815b 0x2041b1813b027b) (w 0x1b342a18149051e 0x1df407c80fd0c6e 0x73c360408183ce 0x7cc1a2867d044a)) (q (w 0xcc4208888d0246 0x11941c083850872 0x14402d80ab03ea 0x9cc2b8829d0afe) (w 0xb242ce85510036 0xbca091c417028e 0x48e09181c38386 0x96c05580390e81))) (q (q (w 0xbec1d3828f0bea 0x70c09186370cea 0x4dc20b80ad0102 0x15841418561091e) (w 0x19c201cc41500ae 0x1aac343811f009a 0x15c2b081370072 0x1ab407686ca8073)) (q (w 0x136346863b0db2 0xa0c02680390511 0xe620a8561026e 0x1a5433682b90b15) (w 0x1542026c62b0d16 0x189c18187cf1116 0xa7429b84bf0cea 0x20430840578592)))) (q (q (q (w 0x152402680570b16 0xb2429484bf028e 0x1362a1838d0712 0x91202bc1070d55) (w 0x15fc35f8057009a 0x158401c84fd0b3a 0xe620a8403091e 0x1a5433f8263074d)) (q (w 0x1a62026c6110dfa 0x124202bc68b01ce 0x193c341885101c2 0x1d241d040ad8dae) (w 0xfa405585490702 0xdbc1dc820109fa 0x8f41a440e181fa 0xa3c0fe81f90172))) (q (q (w 0x18dc33a83a705ba 0x70c056826301c2 0x38435c40ad80ae 0x13402b80ad0d56) (w 0x105401c8561048a 0x65c0ee81de809b 0x3dc17c821702ae 0x38602d8312815b)) (q (w 0x2b405481b707a5 0x1da407d823f01c2 0x142426a87490f36 0x154c2a4854d0a96) (w 0x1a5433683b907d2 0x1a3c31586990d0e 0x13f410c867c8153 0x98c1b783b9021a)))))) (q (q (q (q (q (w 0x1a0c338867f0156 0x11607e8137008a 0xe1419882a300d9 0x2ac0db86f90702) (w 0x1b607381370036 0x1b427e80bd051d 0x1ae4073864f0dda 0x2a402280e70dfa)) (q (w 0x18dc14740458902 0x1b634586d30d9a 0x19d403681b702d9 0x1aac36b868b0da6) (w 0x10540268481008a 0x6dc0a740458ac2 0x1b8c36f86770036 0x1584022868d0d96))) (q (q (w 0x11620a804d0902 0x27c0ed81cb0acd 0x158c3f580fb0846 0xa942a484bf0952) (w 0x1a4c0a382c90596 0x222026c6870f52 0x1f4c2b1879505e2 0x1acc2ce82a507e2)) (q (w 0x1b635886af0c5e 0xb82019c3f10065 0x3f41ba86830dda 0x19d409686d6813f) (w 0x27c27e40a98d9a 0x15c05480e70262 0x12fc1fd841d0e66 0x122404940a98592)))) (q (q (q (w 0x13f405580938702 0xae42c580570922 0x1a1c34a866d0e22 0x1524347862b0d16) (w 0xb2429484bf028e 0x1074049809e815b 0x4fa049c01b0156 0x1b4c07083450102)) (q (w 0x18dc36686ab0cea 0x20616484bf06b2 0x2d444681690ce1 0x2f442385430712) (w 0x5427e86bf066a 0x6c2a880fd0126 0x15fc05480ad0102 0x114164859d053a))) (q (q (w 0x16c2049c41d0ac2 0xbfc04fc0dd09ee 0x1f406340a98d0e 0x2a427e80bd0606) (w 0xa743f580fb01c2 0xb242a484bf0a6e 0x1a2c343866d028e 0x171203ec68f0c56)) (q (w 0x16da05ac0dd01ce 0x120427b80b501ba 0x120434140b585fe 0x292063c72f06de) (w 0xb2425f80c709ea 0x1ae2052c0b509fa 0x13f424080b586ea 0x47c338801b017a))))) (q (q (q (q (w 0x4dc03e80a50d56 0x1f60498561008a 0x1a2c07384810d31 0x1bb43278344814b) (w 0x39c00a86830dfa 0x120405a801b0aa2 0x120409840b581fa 0x13f41b782c9097e)) (q (w 0x2d605280b5018f 0x2ac27a83450725 0xb2414780b90a52 0x1b3435586750da6) (w 0x1f405280b50c6e 0x15a03ec5610126 0x118c345804d091e 0xffc11b8542809b))) (q (q (w 0x97c273847500ea 0x1efc059829b0142 0x17540a482110cb6 0xdd403681a901f6) (w 0x4d4055801509fa 0x12fc07e801b0aa2 0x16742bf82c9053a 0xa942b184cf0982)) (q (w 0x192a036c04d08c6 0x1b436786750422 0x1362ce857f009a 0x175412c81c30689) (w 0x2ac164829d0352 0x1b62a8801b002a 0x1acc11f80330f7d 0x1ac4357862f0ce2)))) (q (q (q (w 0x3f409a84fd00da 0x1304164829d097e 0x63c27a4033899e 0x84414783f10156) (w 0x1aac33a86d30102 0xcc36786370d9a 0x15fc2b1804d015a 0x1142ce82a50fa6)) (q (w 0x1fd2019c07d0ac2 0x120434c85ab067e 0xb8c1bc404d86d6 0x13427e82ab017a) (w 0x38400180cf0a5e 0x14dc01587eb01f6 0xb241658549097e 0x1a1c3368693028e))) (q (q (w 0xe347862b0d22 0x193c01e80fb0305 0x1be434186b90dda 0x6c1ba84bf053a) (w 0x3f409b84810592 0xae00180c70006 0x10641a481d5109d 0x9ec11f823d090a)) (q (w 0x18dc24086d704c6 0x1aac16484bf01c2 0xf6015868b0cea 0x1b4432c84810dad) (w 0xf4052802b0da6 0x1584022807d0066 0x154402c824c8057 0x33433b84cf0036))))))) (q (q (q (q (q (q (w 0x18ec36c86ad0d96 0xae2b0802b0d1a 0x73405d828100d5 0x191c37486fd051a) (w 0x126422f87cc8067 0x43c40740458916 0x1ae1718542809b 0xb24294833701c5)) (q (w 0xa04374806a80db 0x38c09f806d0176 0x1f616484bf05de 0x1ba408c812500e5) (w 0x14dc1558339026e 0xb9c03940818592 0x15c42a4808105e6 0x1aa039c2ab028e))) (q (q (w 0x1cc13181cd06ee 0x1f402d8059019e 0x16342a482ab0672 0x1ae1648537028e) (w 0x16742bf80e91151 0x8e4171802280e7 0x16c07a813b0502 0x454252402380b2)) (q (w 0x1a4434a82ab01ae 0x14a40a385490d1e 0x16743e982350592 0xc9441a882e80fb) (w 0x24e0a9832a8103 0x24c2df83f102c5 0xfec06e85af0b7a 0x6642ce857f0fa6)))) (q (q (q (w 0x33c17340818102 0x38419c80590202 0xaac05e835f0b16 0x18ac34886870cda) (w 0x12fc0a385490d1e 0x11d2049c2c90a6e 0x6ec03f80a187fe 0x2f42c5809d01ea)) (q (w 0x12ec16484bf0422 0x36a03fc59d0afe 0x13f404981990346 0xac2b084150102) (w 0x231c04f86868103 0x2b627b85ae813f 0xd740de823d08f5 0x16a42df849b07e2))) (q (q (w 0x2d62e285bd0b76 0x31e373812d0df1 0x114c05684f70169 0x3741fd84630542) (w 0x67a056c8c7013e 0x1ac433880b587e2 0xa8422980ad0d66 0x16742bf88c7013e)) (q (w 0xd2c067409f87f6 0xb8c19c80bb0502 0x150c15581cd051a 0x1fc33d86790d06) (w 0x12fc0a38549046a 0x16743e982c90a6e 0x1440d3827e815b 0xd7c04e849b0c0a))))) (q (q (q (q (w 0x2b433886b90422 0x20404f84fd0126 0xa9425f84bb0ac6 0xac20a82c90b3a) (w 0x9c36040818ac2 0x4ac093862d03e2 0x10d41ca879f023a 0x1f9c3b681d1044a)) (q (w 0xff428d845705b2 0x27e0a9851a804f 0xebc1a882db0c59 0xa6c26340bb875a) (w 0x3a409f849100b2 0x9c15f851b0176 0x8fc13981f503f2 0xb242d884bf003a))) (q (q (w 0x1a1c336869501ba 0x2042b0868f0c56 0x2fa013c1370056 0x90a02cc1ff01be) (w 0x83416884d70566 0x7f407780650e2a 0x2ee20b87b880cb 0x107410a85ed0aae)) (q (w 0x22206dc48b07fa 0x126412d82770ef6 0x19f4197851b08be 0x122c06d809f082e) (w 0x189c33f80bf03fa 0x11d206dc1470cf2 0x2fc37440dd87de 0x15ba06fc14705ba)))) (q (q (q (w 0x13602785fd009a 0x3841a28281027d 0x2232076c2c9097e 0x3b42968001067a) (w 0xd8c1e485410a8a 0x1340e184a507a2 0xe5c15f851b05da 0x51c2a4836b091e)) (q (w 0x15fc10880dd05f6 0x112000c01d0b3a 0x105c3e6851b04ee 0xbec00085f10916) (w 0x2042b0802701b6 0xbac01140018056 0x1c1c1b8836d0922 0xf44244835b058e))) (q (q (w 0x57c33f838900da 0x19c433c866d0c4e 0x14a40a385710a92 0x17ba011c4fd0592) (w 0x16c4075864110ee 0xf041e884170916 0x18ac343869502de 0x3a40a385490d1e)) (q (w 0x5c064402789fa 0x27407a81870376 0xd7c2c5802f004e 0x12fc25d8023017a) (w 0x427e82c90b3a 0x2042b0802b0806 0x8e1fd809e8003 0x1984013c899105d)))))) (q (q (q (q (q (w 0x8e2ce857f0046 0x15fc04f87a9004d 0xac00083fb0b3a 0x634203863e804f) (w 0x1162ce87d3030e 0xd1407683630279 0x15240e184a507a2 0x12fc07082fb028e)) (q (w 0x27c12c804d8592 0x1b61fd848f072e 0x1ac404f814b0d65 0x9c108804500da) (w 0x16742bf80810046 0x41fd85610056 0x19c4313806a8047 0x112423440278cf6))) (q (q (w 0xfc40a682e301a6 0x1cc35886af0d6a 0x5c11e80cf00fe 0xbc07a81870376) (w 0x9c1af858b013a 0x8c27e85430126 0x15c425f84bb0982 0x51c164859d099e)) (q (w 0x158401583970002 0x1bdc0ca40018102 0xd0c1c0850b0896 0x1f8c0df40238542) (w 0xebc0ca80e900ce 0x26403285ed0562 0xdfc0fa81f90156 0x103c2068265070a)))) (q (q (q (w 0x19e401182ed05b2 0x1a0c131867f0c4e 0x1642d783fd0cda 0xa9a013c6710cfe) (w 0x124a022c8330a6a 0x98c3b985730ed2 0xd4431440598876 0x11402c867c80cb)) (q (w 0x19fc00e8027057e 0x204015866d0d06 0x2212013c5610002 0x3a408484910156) (w 0x1a6425085ef043a 0x167202cc3fd072e 0x16602c83ef0342 0xafc02287010d25))) (q (q (w 0x16434c8695003a 0x9c01580810002 0x8741318102808b 0x13202cc5fd0dfa) (w 0x1640e1812d0c9e 0x16617d8397083a 0x8f40eb80f50621 0x18141d381b9047e)) (q (w 0x1ba437e80df04c6 0x38426784c10c8e 0x19e10882c9097e 0x1360268701018d) (w 0x63432187450c9d 0x19c026806b8312 0x9c1cb804500b2 0x11601580810002))))) (q (q (q (q (w 0x1ae435a87010259 0x9c02286af0d0e 0x28a013c0010102 0x1a0c0af828d039a) (w 0x19c433c866d0c4e 0xb2429481470a92 0x9cc3a182e2808b 0x18ac34c8695039a)) (q (w 0x1360a385490d1e 0x13404e818700fd 0x1662a1859d0976 0x98c2c0801700b9) (w 0x1ae435a809d01ea 0xbc02c86870c5e 0x12ec022835f0b16 0x13f4164859d097e))) (q (q (w 0x40408561004e 0x19e463848c804f 0x3d4131858100b9 0x1ae435a8017005e) (w 0x2741af858b0c5e 0x13f40498045015a 0x167425f84bb00ce 0x20400080270592)) (q (w 0x342013c5610056 0x1f141d68109012a 0x19e1a783970fca 0xac4036c7c50329) (w 0xd12027c04f0bfa 0x13c08b806b05e6 0xbec2b884bf01c2 0x12041a781470592)))) (q (q (q (w 0x1964359404f87ee 0x19c02786b90d6a 0x25c24083f7082a 0x9c2b0802b0252) (w 0x13f42408044809f 0xd140c482f6808b 0x16c026803305e6 0x152405e849101c6)) (q (w 0x1ba019c1470ae2 0x1ad424d81490e86 0x1abc343862f0d72 0x51c2a484810066) (w 0x105402280bd0642 0x1584015804f09fa 0x28c2a14033804e 0x19e42408683039a))) (q (q (w 0x152409484fd0c4e 0x35c1648529028e 0x19c4313812909fa 0x322022c3970cf6) (w 0x3d411981bb030e 0x64c23f404d8422 0xef4043404f803e 0xb1c3d1847880b7)) (q (w 0x19840f0853b0496 0x88a033c0e90cf6 0x2cc0c4803103b2 0x5600a83a70cb6) (w 0xa82039c18d02f1 0x1f41944087828a 0x1a1c25282b90d16 0x51c2a4862b0d1e)))))))) (q (q (q (q (q (q (q (w 0x1a541648529097e 0x1f84375407d81d2 0x25c001868a8127 0xfe433680bd09fa) (w 0x2ac00382fc8007 0x1a2c0998686800f 0x210204ac38b0d22 0x4dc24883b308da)) (q (w 0x18a04cc2c9097e 0x1fd2031c7ad1086 0x134c34a40a3866a 0x1d8a056c68b0d32) (w 0xe241e882ab05e6 0xd4414b40c9871a 0x3463c78474819f 0x15fc30586190422))) (q (q (w 0x34430c40db8b3a 0x3462ce857f0426 0x16341e382690929 0x25c27e40dd828e) (w 0x179c13c861281bf 0x3b60e7801c81d7 0x7207dc4330039 0xcec00e41018aaa)) (q (w 0x4263bc801c8207 0x7203bc0770039 0x1d7c00e410d9072 0x456008823a803b) (w 0x21a08bc1a709dd 0x3240e440878632 0xc9c0ae40c985ca 0x223c41741198f62)))) (q (q (q (w 0xfec16b851a823b 0x5c400c80e4823f 0x1a2c1c680f7066a 0x3a4017878d08de) (w 0x1a542c5835f017a 0x18ac347860b0d1a 0x133c26a81470a92 0x1fba072c2290392)) (q (w 0xd2430882e30892 0x17406686bf08de 0x61c00b878d0502 0x274074802f01ea) (w 0xc042c5835f017a 0x120207bc2290392 0x43464123823e 0x27c01541258c16))) (q (q (w 0x34c139412787f6 0x107409386170c3a 0x48c09282a50e9a 0xa406641238902) (w 0x1912014c1610082 0x107a092c7c70ff6 0x10407483ad02e6 0x4540a88125003e)) (q (w 0x11a200fc4590422 0x10bc0e284390236 0x183c2cd82c7086e 0xfec0148615003e) (w 0x12c295873b022a 0x15c4152874d0b4a 0x5641648529028e 0x156c24081230e2e))))) (q (q (q (q (w 0x182c2b582c0803f 0x84408e40298d0e 0x7c2ad84890052 0xb2429484cf09aa) (w 0x46e08f859d0afe 0x162c04a87ed02e1 0xaac26784d5017a 0x182a04ac6910d0e)) (q (w 0x47c04a81238ab6 0x256114811b0392 0x162c00b818706a9 0x1722092c35f013a) (w 0x4942f38127843e 0x34c1bd825f04c2 0x13cc26a8241047a 0x84405084cf0982))) (q (q (w 0x156c11f859d0afe 0x8a408d81c9012a 0x7c27d801f083a 0x1e3402b401f8902) (w 0x8bc04ac49101d2 0xe1415184088237 0x133c27982330156 0x252092c59d0fa6)) (q (w 0x39408d8125045a 0x7c346860b004e 0x124204ac55b0d22 0x12cc11781ab055a) (w 0x3dc1bd825f024a 0x9c11f823d01a6 0x188432786e30de6 0x13042bf80a1025a)))) (q (q (q (w 0x16742b884d509e6 0x7c20e8147099e 0x2562ad80950422 0x39608a81c10af1) (w 0x10c40f581ed0b59 0x18141d381c501d2 0x12c108811304c6 0x156c04a83fb003e)) (q (w 0x5f4120802c812b 0x46e10f83d881ef 0x17440ff81810b61 0xf6c137824106f6) (w 0x4a634a812587da 0x4d604a812b803e 0x20ac42880150921 0x15fc050812d0c42))) (q (q (w 0x844267859d09aa 0x7c20e81af002b 0x92209dc13507f6 0xbec16e860103fe) (w 0x188432786fd0d72 0x16742bf80a1025a 0x107409a82110276 0x4d62ad8095003e)) (q (w 0x25609a84fb0129 0x1a6403b86ff0291 0x6140e4413585be 0x12fc11481350277) (w 0x1a5400f86990d86 0x1a64361854f015a 0x72209ac695003e 0x1f4052858b05ca)))))) (q (q (q (q (q (w 0x182c36184bf026a 0x7c34686990d2a 0x194203ec0950452 0x4ec002810b00ee) (w 0x8a431082fb0c02 0x9ea052c4cf09aa 0x674031410b869a 0x8ac085861901b2)) (q (w 0xddc0de823d092e 0xfbc05282630936 0x1634282841d035e 0x1f4c26784c1028e) (w 0xd9c2e240638b3a 0x12441b081c90156 0x1bb441588510262 0x8a400f86210c9e))) (q (q (w 0x4d626784d5012a 0x17409dc0190811 0xbc30887130b02 0x16743e980e304f6) (w 0x8b4107855d04c6 0x8f424b818b0456 0x98c24d8377037a 0x10741808063026a)) (q (w 0x51c2c6807d003e 0x1292031c4cf0982 0x1bcc37e86b90192 0x15c42a4841d0dc6) (w 0xe5c1648529028e 0x17409d86b08193 0x16743e98293051e 0x3e4071858d06ee)))) (q (q (q (w 0x4ee131814704f6 0x1ad40708073080d 0x9ec07c813b0de2 0x62c2ce87d309aa) (w 0x125c107822d0456 0x6f426784c1047a 0x51c2c683770936 0x1bc0e4413b84c6)) (q (w 0x1854168814905ca 0x125c0c5813b0c3a 0x126c1bb81bd047a 0x107411480c904c6) (w 0x13040a3858d0a92 0xac2ae406f899e 0x7c031806f0193 0x4ac031c07d012a))) (q (q (w 0x294131810a80df 0x1ae203ec06f003e 0x193c37686fd051e 0x8a403e80070276) (w 0x1bc04a801f083a 0x1f62da85c8800f 0x1884131824101b2 0x1414031801f000e)) (q (w 0x1f42003c06f028e 0x90413d80fd035a 0x42e031813504c6 0x20ac35c80e10689) (w 0x4ec32786ed0dfa 0x25400f841d0216 0x1c03784cf09aa 0x36435485c88217))))) (q (q (q (q (w 0x188407582630482 0x141403780070216 0x156c031801f028e 0x156c043873a800f) (w 0x64060840a80c7 0x83c018805d0356 0x3342d1814304e2 0x130431d8615017a)) (q (w 0x98c2ce87d3099e 0x15e403d8263079a 0x1c5c02581130e76 0x18c1808115003e) (w 0x662ad8095000e 0xe34283844503d1 0x9541e7829507c6 0xa82018c1150556))) (q (q (w 0x5c41988483107a 0xddc0188615017a 0x152420e839704c6 0x14dc29481470b1a) (w 0x1c5c15581130592 0x16743e983dd046a 0x29c2024031822a 0x185405e85a302e2)) (q (w 0xaac0188579007e 0x1c5c025811307ba 0x1c08a8095003e 0x16743e984cf0982) (w 0x1a00cc55b0032 0x56c003c01909f6 0x6429c80568033 0x29200cc0070d1a)))) (q (q (q (w 0x5409683010332 0x2840038539083a 0x642ce857f0422 0x1c9400340198ab6) (w 0x1c8c1c040198032 0x1dc1a184370322 0x168a00fc00505be 0x130a018c3e50e9e)) (q (w 0x10dc21882c70872 0x18e2ad873a80bb 0x394025406f863e 0x1a64051868a80ef) (w 0x1bc00c407b8d1a 0x66003831b000e 0x1be34680810c15 0x1b8a040c8c70541))) (q (q (w 0x1ae4310864f00fe 0x220404081c9025a 0x8a42ce857f0142 0x8441fd8453083a) (w 0x1fe003801900de 0x18140e28305086d 0x68c16481130a52 0x1cec1ee82ab0422)) (q (w 0x1fc08a87170096 0x1fe1fd8019000e 0x1ccc20e801500dd 0x6400383fb00fe) (w 0x1be2ad807f00ee 0x16742bf80a1044d 0xdf40e440778422 0x1a44343860b0152))))))) (q (q (w 0x1caa03fc55b0c56 0xc1c24880e90fce 0x1b2040c0190c1e 0x2e04b800b010a) (w 0x35a036c4530e55 0x8d431086f3017a 0x13aa042c59d0fa6 0xba424b86190222)) (q (w 0x126c1bb823f047a 0x1b41f7808504c6 0x107400581c9046a 0x133c26081470b1a) (w 0x2041cb859d0fa6 0x8a4240801900fe 0x1b603780070ab6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,626465367325197129460195000351),(1,318542514921514165190253972799999411740695),(2,14698537099),(3,1080993118621745207),(4,98967590600871),(5,581898015085690351441864237170),(6,98967590600843),(7,626452067739111748440538898577),(8,1761313),(10,5111707018198229673814347408138272),(12,1058472370162319415),(13,409860003831472150),(14,1008903634921177121),(15,8670987648570228383951),(16,127008761372807),(17,124809268355276),(18,118211393142935),(19,67707446794710361238143007),(20,55501070150304887335047934744591810592),(21,8265123243002826063903),(22,123709487775768),(24,309512516093740512981907931167),(25,69823731151933641047932959),(27,86442144147048117584379915),(28,5132021625729912069624814656290847),(29,65892287042749350055206967),(30,328071086296155400531530899895094874472479),(31,68725987041339),(32,517946396431884314),(33,13892722831),(34,38219747236607049013124357463889674271),(35,1058472921126355058),(36,442401),(37,1008908581716049953),(38,51509917566327511716459643920892116998),(39,8338860649461973041266),(43,9298140900129472200736),(44,41875550106078181207907259492021305375),(45,4612095891077415190557),(46,581900129045392941349270601788),(47,128657893703713),(48,7932514332890752081946),(49,15033565217),(50,66196621674212228617781302),(51,33801262116700579211424399011826835516306072453147),(52,139104395567159),(53,138554169499683),(54,4766935776984140234631226056957984),(55,8671005665715569975351),(56,1058472920723611850),(57,4206335084793312657414),(58,1342130966025822218),(59,623984043722770373350267478048),(60,4746653355892999837050313785360439),(61,623989487689348226678755246138),(62,1013396787307986968),(63,40047760308796063174571970658145091616),(64,4766935775471765348881843439984672),(65,409845160357314579),(66,41875347212660223201518671245464756256),(67,1058466322848030834),(68,19109822904841900322993826641530314778),(69,1085493969134739570),(70,156546838286492651155526655015544204419082),(72,234984163611756619906168451888676577853507117722624026),(73,579425459553123513527223926822),(75,8338914727845095194738),(76,62266542601589531305304086),(77,71032915284526946693070962),(78,93695994163116321102151711),(79,139103993348315),(80,203417369485362),(86,871585958838962477527432904736),(87,284754017687187867269845041178),(90,13651108587333000585271),(91,16174973135),(93,127008828194988),(95,27649777712),(97,123707273224246),(98,1441220604195110944),(99,76170960229920369300398112),(100,76170591758964640833585184),(101,111833681932502095211716663),(102,8265123232001669980187),(103,120410952900755),(104,70730093479739493829722142),(105,94904920068321883453841457),(106,7718322226),(107,2312449737668424247267662166745110),(108,96722920717973624549802014),(109,70730646787486112941531166),(110,68725986779165),(111,8338914711901907599446),(112,10551893424771143294983),(113,17594266599438),(114,67707889390467338151059489),(115,68725987041312),(117,8043492070648785100830),(118,15772000427),(120,981886983817388059),(121,2292159897098957734867316498489359),(123,1013428124464160823),(125,1058470171139219629),(128,129207784562827),(129,53199119357155449502834823),(130,1666395090622799911),(131,304929226564942226107159912208006857883679),(132,810745250310135838),(134,127008761307271),(136,8486430102296889712670),(137,1135030262003892257),(138,704545),(139,50474866843942231130456086),(140,132506251935777),(141,1013412181276311607),(142,13651626560670688763954),(143,1139539913777733747),(144,15101231311),(145,12482723870),(146,76170628508286464295362592),(147,1013396788113293336),(148,76171182086289193223774240),(150,37783175091530654948974624),(151,1837523629186318408),(152,5801393134317497750423480742182943),(153,103367400792108542871592982),(156,16980238481),(160,1288047087694561294),(163,413),(164,6510313504),(165,1666395091227172914),(170,120410079911963),(173,132506923524303),(178,12214255646),(179,63228831612983),(181,9298240005718076555323),(185,63228026216498),(186,8855491099960185692214),(189,2575892619096566228036005491077322667041480721),(194,708172734943746073946409402399),(200,94018043199622),(203,14905419600110310195234),(204,16980516942),(205,95117554827398),(207,1666395090622832695),(210,8523328109434951163927),(215,9298240006267967594703),(216,118211392749703),(217,981896882577531018),(218,129207784546474),(219,71032915135853724371771415),(220,1414163272303001611),(228,14362787926),(233,1058472919582457970),(241,8264852994036614610977),(242,1058470170803470504),(247,124258505605234),(251,47525012556337707095597343068064579615),(253,450647957179610338971116322833),(256,37782510941167465194053654),(257,7890565455356656166736593024065546),(258,517973337956999210),(259,2028377149487147582856308617043978),(261,52174227224088951577941800193437548550),(265,15503909071),(267,14942272545964605792262),(268,1058472920454709362),(269,19109721485375612037220243545558081558),(271,15100780697),(274,16980476085),(282,1612415116274950179),(291,1035951616198672408),(296,63229100089399),(297,4442129984661722833895716150304795),(298,1080950779504500769),(299,23575640055607891937320966),(302,2150183023828508639873210566041629),(307,8296446400106270008984686484062242),(309,309515236545922659105659748386),(311,138550948626493),(317,2213875031461878554650),(318,579393721486876025016562384936),(322,2332739577934330941044204855623711),(323,1080984320984899696),(327,2292159897098957734867316498489366),(329,563012079787958289),(332,8855491060922825105507),(338,416),(343,8634058124474199187526),(344,120410952933515),(346,129208120205519),(347,15100797081),(350,127007486197895),(353,8486466158039661658246),(356,428),(358,136122750940485778154724214206602305159174),(359,12175256455500821782538),(360,15089945614031377539106),(361,100957481266341228218777670),(362,120410617798861),(366,247611886318976968973818789919),(368,2332739577934773662901973750636570),(369,15052993577442018517068),(381,265742616732360733),(390,2535566149851590424933870709522464),(391,32438411845661),(394,68727060914236),(401,145657469609199642369751622630723811491863),(409,1040418382992457758),(416,85216178167850),(427,7718322258),(430,13356005718149585920045),(431,10551929453568162258958),(432,2028387053913787259697558878035983),(434,569507427959635561119763128346),(436,9298140877039728304144),(441,986405980031524979),(443,208915598712892),(445,4026925088),(458,14698496147),(460,68727060914268),(467,517946946456313882),(469,138548666662967),(482,7718191154),(485,199018785882147),(489,3579082699059637731350),(490,562999986703556637),(492,102264782405687),(495,1053965468711075873),(498,86441553801713007995387935),(507,129208120270962),(508,15705358563),(509,15436898419),(510,15705333875),(542,30225285546889652440727562),(553,1085496717980950733),(556,139103993348269),(566,10551893412126692392977),(573,277328793864097631546246447120),(576,2072690),(577,1745010),(584,17594266632214),(585,208915598770236),(587,6368939089060312379133258705018920),(589,68723436552224),(591,175925887369248),(592,68725986557981),(596,58830449360938),(601,14315123789751604543522),(608,3547451),(610,1612345298024587315),(611,14315123791400871985186),(612,3318043),(615,432),(616,1080987066475348001),(618,3547423),(625,3186987),(626,13209463093723405279270),(632,68727060914224),(633,3547447),(636,32989308665882),(637,1843233),(638,14362820694),(639,7505070978810781734718419558088734),(640,129207784136843),(644,3547457),(648,120410752016587),(653,2072780),(654,12212194965348715659298),(658,1085493969134739662),(659,10551893412126692425745),(660,3514703),(661,123155906756641),(666,14698602643),(667,3514711),(668,16980517071),(673,6510280736),(685,159),(688,183),(689,3416427),(695,1080944184179867760),(700,1008926173902356513),(701,1053921485226065969),(703,3449203),(704,62126433763345),(708,1053922586415644778),(709,10551929453568162258970),(715,32438814507037),(718,420),(722,123155906789409),(730,15100747921),(737,8634112177563386011744),(741,202317723697249),(753,111230473644551597720346654),(754,1013393482733314071),(770,68723436568618),(776,8855419042361449373723),(783,8634112141279501893662),(785,963870379506655255),(788,819735405792378934),(790,837749804301860922),(802,810742502202261534),(808,1134987379708313724),(812,68727060914235),(813,517946396431958042),(814,187),(815,24696987665),(816,8634112154473641828406),(819,1139543208419901470),(821,37781108803955435071840278),(836,9298167939323516395550),(852,123705595469969),(862,9334831712004035788945),(864,98967590625448),(874,1585329197751664672),(893,32040223802813787805122570),(896,8389533803),(898,8338910223694772371570),(902,10551947470165694996502),(905,8486484160886587252763),(907,1035951070201561121),(908,8389492795),(914,16174932082),(915,517972787932479526),(917,1671282),(918,14228775057),(920,1080949679992578107),(921,9335137998015014060238),(923,10551974509357457203214),(925,123155906691105),(938,1008886590141939808),(947,108207347069405839422177310),(949,1058470170803372146),(952,120410818691186),(953,1657393389933256801),(954,16175079636),(955,16980517089),(958,8043618185727237677083),(967,8633787858466026315806),(970,196819494387753),(972,8486340030308973068315),(974,981902930495455347),(975,139103993151661),(976,138554573168812),(978,96768433111182),(980,8634112156672665083962),(986,1666395090623094871),(993,13355960682153647882282),(1001,3449191),(1003,1058466323318284403),(1005,1736907),(1015,202317723697169),(1017,1008905284121591904),(1025,131956429406411),(1039,8855491110951476633678),(1045,708177872841491411418101317646),(1057,129207314800787),(1064,9298140900131283918875),(1078,120410080534685),(1082,129207314841803),(1088,1139543212648317147),(1092,94904698711896048877920306),(1094,203417369329699),(1107,1666450069694341218),(1125,16980385999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x131204ac49b0755 0x125c07c80f500e6 0x8fc11e827b01c2 0x98c2ee85db0b92) (w 0x1b404a83ab0482 0x133c26084d5083a 0x1fc040859d0fa6 0x156c11484810032)) (q (w 0x35a036c06f000e 0x2c24b81c9045a 0x98c2ec823f047a 0x185437182dd0482) (w 0x1b431d86d90db6 0xe5c240807f0102 0x156c1148019083a 0x133c260800700de))) (q (q (w 0x1a401586668017 0x156c00c800b0192 0xc94395400b800e 0x156c005806d8e76) (w 0x1cca005c00700de 0x16d41ec406f9102 0x2f4039c46d0b62 0xf6203fc4cf09aa)) (q (w 0xfb403f860b02ee 0x8a434385250392 0x1fe0058019000e 0x15fc10880a10509) (w 0x5dc1d540958b3a 0x193c04a862107da 0x284037812d00ee 0x16742bf807f0422)))) (q (q (q (w 0xfec0058019083a 0x2f4335406f800e 0x25622981ee80ef 0x8d417d80d7048d) (w 0x1d9a051c59d0fa6 0x2541f780a30222 0x125c104822b045a 0x126c1bb81bd047a)) (q (w 0x204042824104c6 0x1634240841d072e 0x1f4c26784c1028e 0x1fc04581c90b3a) (w 0x2c037855b0452 0x1882040c0070032 0x28c35540958262 0x28e26784d507ca))) (q (q (w 0x8b4051812701d5 0xddc0de823d092e 0x25412082630936 0x130404581c90102) (w 0x51c267858d09aa 0x12041148019083a 0x1c2ad807f0016 0x13ec005400780de)) (q (w 0x15fc0654007800e 0x6cc209400b8b3a 0x122c006800903ca 0x105c3604009882e) (w 0x2422b81b5044a 0x122c05d8459013e 0x2c0e44009800e 0x146c17a879e801b))))) (q (q (q (q (w 0x16434340098012 0x66004860b0d1a 0x10ba02cc2d105c5 0x240d784611006) (w 0x642037c007082a 0xebc1ca85010042 0x1bc16c81b50fae 0x55423c406f800e)) (q (w 0x16742bf82110cb6 0x1a34013860a80ff 0x182c02581848103 0x10d40e2807f0ab6) (w 0x22e26784d505be 0x1fa00cc04b0031 0x1fe1f781c5085a 0x22c2ad819f0031))) (q (q (w 0x8c0e4846107de 0x15fc114800900de 0x12c04040198b3a 0x1c20a80188047) (w 0x6416c80708033 0x21b42f74071800e 0x1a3434c80810942 0x1f5c008800900fe)) (q (w 0xb64037843500e2 0x156c04040198032 0x243d0801880df 0x5200cc007082a) (w 0x1fe0048071883a 0x156c072408b8ab6 0x2a045c08b012b 0x1ec163842f07de)))) (q (q (q (w 0x2423080190116 0x8a400382130392 0x12e2ad804a8017 0x2403880570d19) (w 0x1c600c80578ab6 0x25203dc55b0045 0x2c038807b0032 0x50402a82168017)) (q (w 0x65c30581a507a6 0x135424f826d0ab6 0x154c11e823f0a12 0x16c41dc80ad03fe) (w 0x1a5434686990d16 0x1fc003862b0d1e 0x2400c800b0632 0x2c18c80630ab6))) (q (q (w 0x34c05f86fc8017 0x13042bf80a1025a 0x8440a384cf0b3a 0x15c04a807a80ab) (w 0x1c20a80190016 0x6615a80068017 0x156c10981070c15 0x1c20182290d16)) (q (w 0x1fa02bc0190602 0x662ad80570032 0x147c09782c505a5 0x1bc20e805480af) (w 0x1c20a80090032 0xaf4421819a8033 0x2c00382df000a 0x8f411f86fa80ab)))))) (q (q (q (q (q (w 0x98c30284f9006a 0x10742ad81130c2e 0x131a031c21102c2 0x1854271809d0376) (w 0x45420e855b00ea 0xd427986d90c76 0x98c30284cf09f2 0x1ec10880630dc6)) (q (w 0x6400581d50012 0x17202ac055006b 0x10c13187a5081e 0x44c00e8689066a) (w 0x3b408a85790e76 0x1e92031c55b02c2 0x10c05e80cd022e 0x45439d801d0c2a))) (q (q (w 0x98c2ad804b01da 0x12c10880630dc6 0x640058009000e 0x17ba005c03500aa) (w 0x9042e8821f07aa 0x1a2c19a80090d32 0x2c10981c9056a 0x660918229000e)) (q (w 0x18840bd831d0b89 0x193c37686fd0dae 0x2c15a8009083a 0x17d200ec019000e) (w 0xc403b85d7043e 0x87c02d85e68063 0xc430985c9066a 0x84c0e4801d0482)))) (q (q (q (w 0x8a4003800b056a 0x13ec2ad80190422 0x66005831b0016 0xcb200ec0f707d9) (w 0xfb40bf801d0fae 0x15fc05080d2803b 0x133c2ce837b0982 0x4a400e826f0422)) (q (w 0x640058009083a 0x2c00481288033 0x64004841d002a 0x2600384150ab6) (w 0x2600484fb0015 0x120c38280fb0541 0x434080804f0432 0x12041fb81af082e))) (q (q (w 0x5600380090017 0x1ab200cc0330d19 0x18ec36c86df01e6 0x640db803301c6) (w 0x2420e8333002a 0x1daa00ac55b000e 0x11c04d841710ea 0x8a400383f7002a)) (q (w 0x7141a040158012 0x26c43a81d3075e 0x6611480070012 0x642bc80cd0121) (w 0x58413184cf0982 0x120420e83330226 0x24008800b07ee 0x156c00a804b000e))))) (q (q (q (q (w 0x105400a815107da 0x2606d8007800e 0x460d882bb0049 0x18b200ac2d50a35) (w 0x6600880050a6a 0x1c198835100f1 0x15bc3b98588803b 0x51c2b886510eaa)) (q (w 0x9042e585d8804b 0x15c406383ab0876 0x9414380cf028e 0x4400c801d002a) (w 0x10f200cc005000e 0x12a4211843f047a 0x3a401783af058e 0x182c11f835f0b16))) (q (q (w 0x1a3c3d486930d2a 0xa942b184cf09aa 0x8a400c81c9000e 0xc61b9851a803b) (w 0x71c3e140358032 0xb0c166804d058e 0x27402880f9002e 0x135405e835f0b16)) (q (w 0xa942b184cf09e6 0x84405082290392 0x8fc30f859d0afe 0x94143806b018e) (w 0x132012c211000a 0x2f42c580f90296 0x84426784f309aa 0x84430f859d0afe)))) (q (q (q (w 0x4c0124043818e 0x72400e80350086 0x4e00382290032 0x2401385c308e9) (w 0x8c108859d0afe 0x178c30a4019800e 0x4e0098018803b 0x1e7415181050e4d)) (q (w 0x16742bf851b053e 0x1c34987a90d22 0x1c3d48229001a 0x51c2a4868d015a) (w 0x3f4170400d8026 0x15fc10880a10da2 0x15fc05a40198b3a 0x2e412b40238b3a))) (q (q (w 0x1cdc32d83610166 0x8c36787130e1a 0x84405084cf09aa 0x1c00c859d0afe) (w 0x18dc1ce865a804b 0x940c4888d0796 0x158c2ce857f0032 0x1b7200cc007054a)) (q (w 0xc0400c86db0046 0x3440e44019800e 0x4c114801909fe 0x16742bf800d0422) (w 0xac004400d800e 0x13c2004c013001a 0x2d4025400d8522 0x15fc00483df0e2e))))))) (q (q (q (q (q (q (w 0x262ad80070b3a 0x4e1d6833106ad 0x72405582310125 0x1354114858b0922) (w 0x48c00cc007099e 0x1ea423a801301d2 0x4e003859d0afe 0x22012c4890051)) (q (w 0x1aa42f240299196 0xb7414785fb0af6 0xd630d86b305f6 0x1e64120817d0bb9) (w 0xd41f8861906ca 0x84405083e10452 0x1c0c6859d0afe 0x11e14c86f08087))) (q (q (w 0x1772027c2410bbd 0x5dc02783f10482 0x11d401480470086 0x1c2ce857f07da) (w 0x10e00982110012 0x186412082fb048d 0x15fc10880090296 0x10c027c0c70b3a)) (q (w 0x4e2ad8013000e 0x1ac4147811d0c45 0x63402383f10c32 0x15fc10880a10452) (w 0x98c06c40438b3a 0x10c23a40478c42 0x6408d80f08087 0x1ea42ce857f08ea)))) (q (q (q (w 0x240098123000e 0x1c014804e8033 0x1bd2014c55b0032 0x2840218643006a) (w 0xa42ce857f0422 0xd600380090032 0x4cc05882b70bbd 0x1bbc368811d0392)) (q (w 0xb2429b82290d66 0x1c2ce857f0422 0x90415b85dc8087 0x6401480430046) (w 0x4e01a80090026 0x2600984fb0011 0x4e07c80170099 0x27405e835f0b16))) (q (q (w 0x241098080802f 0x1a2a011c55b0033 0xc0410d80298062 0x100c3058081017a) (w 0x724346862b0012 0x8e011855b0452 0x1354109855b0049 0x241648529099e)) (q (w 0x20c04640258046 0x100c1808029066a 0x1cc34340298c56 0xd7c2c5802f0052) (w 0x133c26a8009017a 0x9409182290392 0x66c3f940238046 0x17dc24580cf0562))))) (q (q (q (q (w 0xe401382fb0bb2 0xa2c44440258482 0x18742b885cb017e 0x9430d861508ea) (w 0x13040a380210426 0x8442ce857f099e 0x8c00383fd082e 0x16405f40218012)) (q (w 0x187428d82ed0daa 0x72400b86030c2a 0x51c2a482290042 0x28426784f309aa) (w 0x8f42ce857f0422 0x156c00480230806 0xa8c15787308043 0xcc41d4837f0076))) (q (q (w 0x16d40be82f5078a 0x84401682a107da 0x197c2d340258912 0x5c30e85c90b6a) (w 0x8a409080250392 0x13cc26a81470ae2 0x12241208007099e 0x2420180230042)) (q (w 0xfb402540218ab6 0x3a435e402382a2 0x5440b087f30082 0x40c08781e2804b) (w 0x9432281090d7a 0x5442bc848b001e 0x5cc29585a50e76 0x84408a8009082e)))) (q (q (q (w 0x8427d80210046 0x9ac18a400f8ab6 0x7242a1838d0732 0x18ac114868d0032) (w 0x3c34c86930d1e 0x4940038695047e 0x81a00cc00f0d2a 0x98c14781f90372)) (q (w 0x1b7c37186ad09e2 0x130400480330c76 0x15fc10880a1099e 0x51c2b8801d0b3a) (w 0x7611f823d000e 0x1874131843b0925 0x84c0e480170c42 0x51c2c68229003a))) (q (q (w 0x31c26784f309aa 0x64201800f000e 0x4c248401d8012 0x13cc108823301c6) (w 0x196430e4013899e 0xe0405580130c42 0x4e10883c50662 0x72400b807d008d)) (q (w 0x31c120801d0026 0x2420182290032 0x13540a38505001e 0x156c00384cf09e6) (w 0x134400681128013 0x24007800700be 0x262ad800909f6 0x1c0434c400f8902)))))) (q (q (q (q (q (w 0x3c00386930d2a 0x5e2ad861c8027 0x1cb200cc55b0c41 0x1cb41b4401d8906) (w 0x7dc1b08061053e 0x25c42886d71056 0x13541fc80090452 0x4dc376864f099e)) (q (w 0x86003800f0026 0x3a43b88511075d 0x840e4858b0262 0x133c26a80090452) (w 0x2140e44021801e 0x8e35c8397012e 0x2411480210056 0x4dc00383f9001e))) (q (q (w 0x6ac15484088043 0x1bec105827d0dde 0x7e438c8659077e 0x1f4c26784c10292) (w 0x98c1bb849b0b3a 0x51c11f823d0b1a 0x184418680de804b 0x3e401286470dea)) (q (w 0x84131837704f6 0xfe400980090452 0x8600381470b1a 0xa6010800f0031) (w 0x1564377822b09c9 0x9416886590372 0x1f4c26784c100d6 0x98c1bb849b0b3a)))) (q (q (q (w 0x5c0a3823d0b1a 0x24009800f0052 0xb8a010c021000e 0x960e4854304ce) (w 0xcc00e865f0b89 0x51c2b880210012 0x3c00c800f0dfa 0x7402b881e8033)) (q (w 0xee41e185bf0a86 0x1c641688659077e 0x126c03581490b02 0x16341bb82c90a52) (w 0xc3200ec263028e 0x98c0a3858d06ee 0x1c37a86470026 0x7411482130392))) (q (q (w 0x640048021047a 0xa6003800f0026 0x740148033002d 0x1c0078009047a) (w 0x5ac00980190042 0x26003800f0026 0x95200bc55b0225 0x17c00b800d0ab6)) (q (w 0x1c007800902d6 0x19642fe40098026 0xbec10f86010bf6 0x1c00780090026) (w 0x187432c861a801b 0x19642f040178c42 0x341d582410bbe 0x1c009800f002e))))) (q (q (q (q (w 0x2600484fb0ab6 0x2006c08f01fd 0x199c36e80018a72 0x3e003800900d2) (w 0x1a433380010db5 0x156c00782510012 0x600484150902 0x600087770011)) (q (w 0x17c2ad82510e2d 0x5441f68001000e 0x2420a84810002 0x135402980368003) (w 0x1ea40b3400f899e 0x1bca009c691000e 0x3423c401784a2 0x18643c7803f01ba))) (q (q (w 0x11ec26482030c2a 0x6240eb81970966 0x126c30283a70372 0x8f411f801704c6) (w 0x130426a8463018e 0x15fc10880a1099e 0x24009855b0b3a 0x12c006c0070002)) (q (w 0x156c0a587168027 0x16742bf800d00be 0x360098211000e 0x352009c0090636) (w 0x4c2da8099045a 0x182c12085d1043e 0x156c00387a9001a 0x11ec101861e8027)))) (q (q (q (w 0x6e40c481d70966 0x5c13186050936 0x1354231823d047e 0x31c00484cf0982) (w 0x15fc00982110142 0x156c00380010b3a 0x1c94006c00d09f6 0x94c0e440138012)) (q (w 0xf43438491012e 0x2411480130006 0x18ac006800707f2 0xe091868d0d22) (w 0x3400bc4830ee9 0xf2001c0030012 0x8a437180130046 0x3400383f90002))) (q (q (w 0x1f6c1d740138012 0x24392802b0ee2 0x98c13d80e9001a 0x92009c0130006) (w 0x184c395809705da 0x186c01f823d047e 0x188430186150c2e 0x341fc82290026)) (q (w 0x1c00081470b1a 0x2400680170006 0x156c03640018ab6 0xe000800d0012) (w 0x2400181190001 0x105400440018ab6 0x158430440018002 0x39c33a40038002)))))))) (q (q (q (q (q (w 0x1e00086770d06 0x10e43f781390b5d 0x19fc0d782df085e 0x2408f80068013) (w 0xfec00081470ae2 0x19400a40098ac2 0xa82002c0050022 0x4244800506e6)) (q (w 0x16742bf87b4800b 0x3445381c8801b 0x1433a801b0156 0x16742bf86610cda) (w 0x1600086090012 0x98c03387950111 0x18240028683000e 0x19f433f86790c4e))) (q (q (w 0x4336867b0cc2 0x158c2ce857f0fa6 0x15842ad8009054a 0x16ba004c481000b) (w 0x140038293010e 0x1a0c304867f0cda 0x1a0c0ba80010012 0x156c2b080010012)) (q (w 0xc43808682800b 0x84c33f82b50cfa 0x1c0838674800f 0xc0400086090426) (w 0x156c2b080050806 0x1a0a004c481000f 0x2c004800d82ea 0x15840008005000e)))) (q (q (q (w 0x1e0008048800b 0x1600080490009 0x75c0fe822104b9 0x984187837b09f2) (w 0x19b420e800981de 0x30c2f6867f0cf2 0x40b28001000a 0xdec0fe80888017)) (q (w 0x433c86270cda 0x44240800c8023 0x98433f860901de 0x19b400280c30bda) (w 0x156c000800b0cfa 0x1600080490ac2 0x6c41c083470c51 0x7c33a82010156))) (q (q (w 0x2bc0e2805c8017 0x19d43be83350772 0x98c00584fd02b6 0xfec080866d0d06) (w 0x418081990542 0x19dc3048005062e 0x1418b872b0002 0x2c18d80048017)) (q (w 0x1054002400b8ab6 0x1472005c00b001b 0x93c22082cf041a 0x461ae82050852) (w 0x3f4008824b08e9 0x31413181fb037a 0x1a0c260857f0ac6 0x1674152800f0a0a))))) (q (q (q (q (w 0x19840a38199099e 0x19f433c86270cda 0x2da007c0010cf6 0x7ec074877d0ee2) (w 0x16bc00784810d06 0x19b40028301063e 0x59400580010cfa 0x1242b0800d0002)) (q (w 0x9c33b40058002 0x158400280010c12 0xac01980448017 0x1400086090cee) (w 0x2e2ad800b0ac2 0x124427c81fd0645 0x2407782610b2e 0x19fc06186090bda))) (q (q (w 0x433686270cf2 0x1c2ad85610016 0x19dc01380448013 0x1400085610056) (w 0x884293847a8017 0x13e426a81d7037a 0x984267830f06f6 0x19e433885ed01de)) (q (w 0x14000866d0c4e 0x4061800908c6 0x600185610016 0x1c00084150011) (w 0x65d0ab6 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h28 h32 h55 h59 h61 h95 h96 h97 h104 h108 h110 h124
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u122 := (R (R u124 (R (R (R Z3120 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3122 u92 92) u108 108) u123 123) 124) u128 128)
  have u100 := (R u116 (R u104 (R u98 Z1837 98) 104) 116)
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1205 u23 23),(R u34 (R u18 Z2560 18) 34),Z3960⟩,⟨(R u104 Z398 104),(R u127 (R u95 Z1595 95) 127),(R u124 (R u122 Z2992 122) 124),Z4047⟩,⟨Z643,Z1958,Z3596,Z643⟩,⟨Z821,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3839,Z821⟩⟩,⟨⟨(R u65 Z128 65),(R u28 (R u18 Z1290 18) 28),Z2707,Z3980⟩,⟨Z455,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R u63 Z3267 63),Z4093⟩,⟨Z668,(R u104 Z2051 104),Z3680,Z668⟩,⟨(R u82 Z907 82),(R Z2299 u61 61),Z3886,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 (R u28 Z1400 28) 32),Z2761,Z4006⟩,⟨Z542,(R (R Z1795 u97 97) u100 100),Z3339,Z4118⟩,⟨(R Z749 u31 31),Z2089,Z3742,(R Z749 u31 31)⟩,⟨(R u116 (R u82 Z1009 82) 116),Z2342,Z3914,(R u116 (R u82 Z1009 82) 116)⟩⟩,⟨⟨Z329,(R u32 Z1503 32),(R Z2805 u114 114),(R Z4026 u23 23)⟩,⟨(R (R Z614 u92 92) u108 108),Z1893,Z3505,Z4138⟩,⟨(R u32 Z787 32),(R u34 Z2119 34),Z3801,(R u32 Z787 32)⟩,⟨(R u18 Z1094 18),Z2435,Z3936,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1235,(R (R (R Z2619 u52 52) u55 55) u59 59),Z3964⟩,⟨(R u1 Z420 1),(R (R u95 Z1600 95) u96 96),(R u124 (R u122 Z3003 122) 124),Z4054⟩,⟨Z650,(R (R Z1982 u40 40) u55 55),Z3619,Z650⟩,⟨(R u18 (R u1 Z836 1) 18),Z2224,Z3866,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z184,Z1341,(R (R Z2726 u55 55) u61 61),Z3984⟩,⟨(R Z510 u66 66),Z1756,(R u63 (R u32 Z3274 32) 63),Z4103⟩,⟨Z702,(R u104 (R Z2058 u100 100) 104),Z3686,Z702⟩,⟨Z926,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3898,Z926⟩⟩,⟨⟨Z275,Z1453,Z2769,Z4010⟩,⟨Z547,Z1854,Z3447,Z4123⟩,⟨(R u95 Z756 95),Z2096,Z3758,(R u95 Z756 95)⟩,⟨Z1043,Z2354,Z3919,Z1043⟩⟩,⟨⟨Z333,Z1510,(R (R Z2883 u40 40) u55 55),(R Z4031 u23 23)⟩,⟨Z618,(R Z1901 u97 97),Z3546,Z4145⟩,⟨(R u32 Z794 32),(R u122 (R u98 Z2163 98) 122),Z3813,(R u32 Z794 32)⟩,⟨(R u82 Z1119 82),(R Z2459 u40 40),Z3942,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1248,(R u116 Z2630 116),Z3970⟩,⟨(R u65 Z437 65),(R u32 (R u28 Z1623 28) 32),(R (R Z3198 u58 58) u61 61),Z4059⟩,⟨Z654,Z1997,Z3639,Z654⟩,⟨(R u82 (R u65 Z862 65) 82),Z2236,Z3875,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1355,(R (R Z2748 u119 119) u125 125),Z3994⟩,⟨Z522,Z1766,Z3321,Z4108⟩,⟨(R Z721 u110 110),Z2064,Z3706,(R Z721 u110 110)⟩,⟨Z963,(R (R Z2327 u110 110) u125 125),Z3902,Z963⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),Z2781,Z4016⟩,⟨Z556,Z1875,Z3464,Z4128⟩,⟨Z777,Z2103,Z3763,Z777⟩,⟨Z1065,(R u63 Z2390 63),Z3924,Z1065⟩⟩,⟨⟨Z341,Z1535,Z2932,Z4038⟩,⟨Z622,(R u34 Z1911 34),Z3575,Z4154⟩,⟨Z805,Z2179,Z3826,Z805⟩,⟨(R u95 Z1169 95),Z2499,Z3949,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1277,(R u124 (R u116 Z2691 116) 124),Z3975⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4064⟩,⟨Z663,(R u104 Z2041 104),Z3651,Z663⟩,⟨(R u82 Z901 82),Z2281,Z3882,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u95 Z1384 95),Z2753,Z3998⟩,⟨Z529,Z1789,Z3328,Z4113⟩,⟨Z729,Z2080,Z3725,Z729⟩,⟨Z970,Z2332,Z3909,Z970⟩⟩,⟨⟨Z315,(R u95 Z1487 95),Z2788,(R Z4022 u23 23)⟩,⟨Z564,Z1886,Z3489,Z4133⟩,⟨(R u32 Z783 32),(R Z2112 u97 97),Z3774,(R u32 Z783 32)⟩,⟨(R u18 Z1081 18),(R u63 Z2398 63),Z3931,(R u18 Z1081 18)⟩⟩,⟨⟨Z346,(R Z1547 u96 96),(R (R Z2938 u59 59) u61 61),Z4042⟩,⟨Z632,(R u98 Z1938 98),Z3591,Z4161⟩,⟨Z812,(R Z2195 u59 59),Z3832,Z812⟩,⟨(R u32 Z1197 32),(R (R Z2537 u97 97) u114 114),Z3955,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1211,Z2594,Z3961⟩,⟨Z400,(R u127 (R u95 Z1597 95) 127),(R u124 (R u122 Z2994 122) 124),Z4049⟩,⟨Z645,Z1971,Z3613,Z645⟩,⟨(R Z824 u96 96),(R (R Z2220 u108 108) u123 123),Z3841,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u122 (R u82 Z1323 82) 122),(R (R Z2721 u55 55) u61 61),(R Z3981 u23 23)⟩,⟨Z486,Z1746,(R u63 (R u32 Z3268 32) 63),Z4095⟩,⟨Z670,(R u104 Z2052 104),Z3682,Z670⟩,⟨(R u82 Z910 82),(R Z2300 u61 61),Z3895,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u28 Z1418 28) u60 60),Z2762,Z4007⟩,⟨Z543,(R (R Z1796 u97 97) u100 100),Z3341,Z4119⟩,⟨(R Z750 u31 31),Z2091,Z3745,(R Z750 u31 31)⟩,⟨(R u116 (R u82 Z1012 82) 116),Z2343,Z3915,(R u116 (R u82 Z1012 82) 116)⟩⟩,⟨⟨Z330,(R u32 Z1504 32),Z2859,(R Z4028 u23 23)⟩,⟨(R (R Z615 u92 92) u108 108),Z1894,Z3517,Z4140⟩,⟨(R u32 Z789 32),(R u34 Z2128 34),Z3803,(R u32 Z789 32)⟩,⟨(R u82 Z1107 82),Z2448,Z3937,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,(R (R Z2620 u55 55) u59 59),Z3965⟩,⟨(R u1 Z421 1),(R u32 (R u28 Z1617 28) 32),(R u124 (R u122 Z3004 122) 124),Z4055⟩,⟨Z651,(R (R Z1983 u40 40) u55 55),Z3620,Z651⟩,⟨(R u18 (R u1 Z838 1) 18),Z2227,Z3868,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u28 Z1343 28),Z2736,Z3985⟩,⟨Z512,Z1763,Z3317,Z4104⟩,⟨Z705,(R u104 (R Z2059 u100 100) 104),Z3688,Z705⟩,⟨Z937,(R (R Z2324 u110 110) u111 111),Z3899,Z937⟩⟩,⟨⟨Z287,Z1464,Z2776,Z4011⟩,⟨Z548,Z1866,Z3460,Z4124⟩,⟨(R u95 Z758 95),Z2097,Z3759,(R u95 Z758 95)⟩,⟨(R Z1044 u23 23),Z2355,Z3921,(R Z1044 u23 23)⟩⟩,⟨⟨Z334,(R u32 Z1513 32),(R (R (R Z2884 u40 40) u52 52) u55 55),(R Z4033 u23 23)⟩,⟨Z619,(R Z1903 u97 97),Z3547,Z4147⟩,⟨(R u32 Z796 32),Z2170,Z3816,(R u32 Z796 32)⟩,⟨(R u82 Z1120 82),(R Z2460 u40 40),(R Z3943 u23 23),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z88,Z1251,(R (R Z2646 u119 119) u123 123),Z3971⟩,⟨(R u65 Z441 65),(R u32 (R Z1630 u31 31) 32),(R (R Z3199 u58 58) u61 61),Z4060⟩,⟨Z657,(R (R Z2010 u111 111) u119 119),Z3641,Z657⟩,⟨(R u82 (R u65 Z864 65) 82),Z2241,Z3877,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1367 u31 31) u59 59),(R Z2749 u119 119),Z3995⟩,⟨Z524,Z1768,Z3323,Z4109⟩,⟨(R Z722 u110 110),Z2065,Z3716,(R Z722 u110 110)⟩,⟨Z964,(R (R Z2328 u111 111) u125 125),Z3906,Z964⟩⟩,⟨⟨Z302,(R (R Z1471 u31 31) u61 61),Z2782,(R Z4017 u23 23)⟩,⟨Z557,Z1877,Z3465,Z4129⟩,⟨Z778,Z2106,Z3764,Z778⟩,⟨Z1070,(R u63 Z2392 63),Z3928,Z1070⟩⟩,⟨⟨Z342,Z1536,(R (R (R Z2933 u58 58) u59 59) u61 61),Z4039⟩,⟨Z628,(R u34 Z1922 34),Z3579,Z4157⟩,⟨Z807,(R Z2191 u59 59),Z3827,Z807⟩,⟨(R Z1178 u119 119),Z2511,Z3950,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1280,(R u116 (R (R Z2696 u100 100) u114 114) 116),Z3976⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z3235 63),Z4081⟩,⟨Z664,(R u104 Z2045 104),Z3661,Z664⟩,⟨(R u82 Z902 82),Z2285,Z3883,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1391 u92 92) u123 123),Z2755,Z3999⟩,⟨Z530,Z1790,Z3333,Z4114⟩,⟨Z735,Z2083,Z3733,Z735⟩,⟨(R u28 (R u18 Z972 18) 28),Z2333,Z3910,(R u28 (R u18 Z972 18) 28)⟩⟩,⟨⟨Z318,Z1500,Z2789,(R Z4023 u23 23)⟩,⟨Z593,Z1887,Z3491,Z4135⟩,⟨Z784,(R Z2114 u97 97),Z3784,Z784⟩,⟨(R u18 Z1083 18),(R u63 Z2399 63),Z3932,(R u18 Z1083 18)⟩⟩,⟨⟨Z353,(R Z1548 u96 96),(R u122 Z2946 122),Z4044⟩,⟨Z633,(R u104 (R u98 Z1943 98) 104),Z3593,Z4162⟩,⟨Z814,(R Z2196 u59 59),Z3833,Z814⟩,⟨(R u32 Z1199 32),(R (R Z2538 u97 97) u114 114),Z3956,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,(R (R (R Z2615 u52 52) u55 55) u59 59),Z3962⟩,⟨Z406,(R u127 (R u95 Z1598 95) 127),(R u124 (R u122 Z2995 122) 124),Z4051⟩,⟨Z646,(R (R Z1979 u40 40) u55 55),Z3614,Z646⟩,⟨(R Z827 u96 96),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3854,(R Z827 u96 96)⟩⟩,⟨⟨Z172,(R u122 (R u82 Z1332 82) 122),(R (R Z2722 u55 55) u61 61),(R Z3982 u23 23)⟩,⟨Z497,Z1751,(R u63 Z3272 63),Z4097⟩,⟨Z671,(R u104 Z2053 104),Z3683,Z671⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2302 u61 61),Z3896,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z238 65),Z1447,Z2767,Z4008⟩,⟨Z544,(R u34 Z1801 34),Z3385,Z4120⟩,⟨Z751,Z2093,Z3749,Z751⟩,⟨Z1023,Z2344,Z3917,Z1023⟩⟩,⟨⟨Z331,Z1507,(R (R (R Z2880 u40 40) u52 52) u55 55),(R Z4029 u23 23)⟩,⟨(R (R Z616 u92 92) u108 108),Z1898,Z3521,Z4141⟩,⟨(R u32 Z791 32),(R u122 (R u98 Z2151 98) 122),Z3806,(R u32 Z791 32)⟩,⟨(R u82 Z1109 82),(R Z2456 u40 40),Z3939,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1242,(R u116 Z2623 116),Z3967⟩,⟨(R u1 Z423 1),(R u32 (R u28 Z1618 28) 32),(R u122 (R Z3016 u114 114) 122),Z4056⟩,⟨Z652,(R u104 Z1985 104),Z3632,Z652⟩,⟨(R u18 (R u1 Z840 1) 18),Z2228,Z3873,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z194,(R u28 Z1344 28),Z2745,Z3986⟩,⟨Z518,Z1764,Z3318,Z4105⟩,⟨(R Z719 u110 110),(R u104 (R Z2060 u100 100) 104),Z3697,(R Z719 u110 110)⟩,⟨(R Z940 u23 23),(R (R (R Z2325 u110 110) u111 111) u125 125),(R Z3900 u23 23),(R Z940 u23 23)⟩⟩,⟨⟨Z288,(R Z1468 u31 31),Z2778,Z4012⟩,⟨Z551,Z1867,Z3462,Z4125⟩,⟨(R u95 Z767 95),Z2100,Z3761,(R u95 Z767 95)⟩,⟨(R Z1046 u23 23),(R u63 Z2385 63),(R Z3922 u23 23),(R Z1046 u23 23)⟩⟩,⟨⟨Z335,(R u32 Z1515 32),(R u116 (R u104 Z2897 104) 116),Z4034⟩,⟨Z620,Z1905,Z3561,Z4151⟩,⟨(R u32 Z797 32),Z2172,Z3817,(R u32 Z797 32)⟩,⟨(R u82 Z1121 82),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3944,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1254,(R u124 (R u116 Z2678 116) 124),Z3972⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3200 u58 58) u61 61),Z4061⟩,⟨Z659,(R u104 Z2039 104),Z3642,Z659⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2247 u60 60),Z3880,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1378 95),(R (R Z2750 u119 119) u125 125),Z3996⟩,⟨Z525,Z1769,Z3325,Z4110⟩,⟨(R Z723 u110 110),Z2076,Z3719,(R Z723 u110 110)⟩,⟨Z966,Z2330,Z3907,Z966⟩⟩,⟨⟨Z305,(R (R Z1473 u31 31) u61 61),Z2783,(R Z4018 u23 23)⟩,⟨Z558,Z1880,Z3467,Z4130⟩,⟨(R u32 Z780 32),Z2109,Z3765,(R u32 Z780 32)⟩,⟨Z1076,(R u63 Z2394 63),Z3929,Z1076⟩⟩,⟨⟨Z344,Z1545,(R (R (R Z2934 u58 58) u59 59) u61 61),Z4040⟩,⟨Z630,(R u104 (R u98 Z1932 98) 104),Z3582,Z4158⟩,⟨Z808,Z2192,Z3829,Z808⟩,⟨Z1182,Z2513,Z3951,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1282,Z2700,Z3977⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4083⟩,⟨Z665,(R u104 Z2046 104),Z3665,Z665⟩,⟨(R u82 Z903 82),Z2294,Z3884,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 (R u28 Z1395 28) 32),Z2756,Z4000⟩,⟨Z531,Z1791,Z3335,Z4115⟩,⟨(R Z747 u31 31),Z2086,Z3735,(R Z747 u31 31)⟩,⟨(R u28 (R u18 Z981 18) 28),Z2339,Z3912,(R u28 (R u18 Z981 18) 28)⟩⟩,⟨⟨(R Z323 u23 23),(R u32 Z1501 32),Z2794,(R Z4024 u23 23)⟩,⟨(R Z612 u92 92),Z1888,Z3495,Z4136⟩,⟨(R u32 Z785 32),(R Z2115 u97 97),Z3787,(R u32 Z785 32)⟩,⟨(R u18 Z1087 18),(R u63 Z2401 63),Z3934,(R u18 Z1087 18)⟩⟩,⟨⟨(R u104 Z383 104),(R u127 (R u95 Z1592 95) 127),(R u122 Z2948 122),Z4045⟩,⟨Z634,(R u104 (R u98 Z1944 98) 104),Z3594,Z4164⟩,⟨Z816,Z2211,Z3835,Z816⟩,⟨(R u32 Z1200 32),(R (R Z2539 u97 97) u114 114),Z3957,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1230 u96 96),(R (R (R Z2616 u52 52) u55 55) u59 59),(R Z3963 u23 23)⟩,⟨(R u1 Z417 1),(R u127 (R u95 Z1599 95) 127),(R u122 Z2997 122),Z4053⟩,⟨Z648,(R Z1980 u40 40),Z3617,Z648⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2222 u111 111) u123 123),Z3861,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z173,(R u122 (R u82 Z1334 82) 122),(R (R Z2724 u55 55) u61 61),Z3983⟩,⟨Z498,Z1752,(R u63 (R u32 Z3273 32) 63),Z4101⟩,⟨Z700,(R u104 Z2057 104),Z3684,Z700⟩,⟨Z917,Z2320,Z3897,Z917⟩⟩,⟨⟨(R u65 Z239 65),Z1452,Z2768,Z4009⟩,⟨Z545,Z1852,Z3445,Z4121⟩,⟨(R u95 Z753 95),Z2094,Z3756,(R u95 Z753 95)⟩,⟨Z1032,Z2345,Z3918,Z1032⟩⟩,⟨⟨Z332,Z1509,(R (R Z2881 u52 52) u55 55),(R Z4030 u23 23)⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1900 u97 97),Z3524,Z4143⟩,⟨(R u32 Z793 32),(R u98 Z2152 98),Z3810,(R u32 Z793 32)⟩,⟨(R u82 Z1113 82),Z2458,Z3940,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1247,(R u116 Z2624 116),Z3969⟩,⟨(R u1 Z424 1),(R u32 Z1620 32),Z3177,Z4057⟩,⟨Z653,(R u104 Z1988 104),Z3635,Z653⟩,⟨(R u82 (R u65 Z859 65) 82),Z2230,Z3874,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u28 Z1349 28),(R (R Z2747 u119 119) u125 125),Z3993⟩,⟨Z519,Z1765,Z3319,Z4106⟩,⟨(R Z720 u110 110),(R u104 (R Z2063 u100 100) 104),Z3703,(R Z720 u110 110)⟩,⟨Z962,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3901,Z962⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1469 u31 31) u61 61),Z2779,Z4015⟩,⟨Z554,Z1874,Z3463,Z4127⟩,⟨(R Z772 u111 111),Z2102,Z3762,(R Z772 u111 111)⟩,⟨Z1053,(R u63 Z2388 63),Z3923,Z1053⟩⟩,⟨⟨Z336,(R u32 Z1516 32),Z2912,Z4036⟩,⟨Z621,(R u34 Z1910 34),Z3574,Z4153⟩,⟨Z804,Z2174,Z3823,Z804⟩,⟨(R u95 Z1166 95),Z2488,Z3945,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1259,(R u124 (R u116 Z2682 116) 124),Z3973⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),(R Z3201 u61 61),Z4062⟩,⟨Z660,(R u104 Z2040 104),Z3644,Z660⟩,⟨(R u18 (R Z900 u2 2) 18),Z2276,Z3881,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1379 95),(R (R Z2752 u119 119) u125 125),Z3997⟩,⟨Z528,Z1770,Z3327,Z4111⟩,⟨Z724,Z2077,Z3722,Z724⟩,⟨Z967,Z2331,Z3908,Z967⟩⟩,⟨⟨Z309,(R u95 Z1476 95),Z2787,(R Z4020 u23 23)⟩,⟨Z559,Z1881,Z3488,Z4132⟩,⟨Z781,(R Z2111 u97 97),Z3773,Z781⟩,⟨(R u18 Z1077 18),(R u63 Z2396 63),Z3930,(R u18 Z1077 18)⟩⟩,⟨⟨Z345,Z1546,(R (R (R Z2935 u58 58) u59 59) u61 61),Z4041⟩,⟨Z631,(R u98 Z1937 98),Z3589,Z4159⟩,⟨Z810,(R Z2193 u59 59),Z3830,Z810⟩,⟨(R u32 Z1196 32),Z2525,Z3952,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1283,Z2706,Z3978⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),(R u63 Z3266 63),Z4091⟩,⟨Z667,(R u104 Z2047 104),Z3670,Z667⟩,⟨(R u82 Z906 82),(R Z2297 u61 61),Z3885,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 (R u28 Z1399 28) 32),Z2757,Z4005⟩,⟨Z539,Z1792,Z3337,Z4116⟩,⟨(R Z748 u31 31),Z2088,Z3739,(R Z748 u31 31)⟩,⟨(R u116 (R u82 Z1000 82) 116),Z2341,Z3913,(R u116 (R u82 Z1000 82) 116)⟩⟩,⟨⟨Z328,(R u32 Z1502 32),Z2799,(R Z4025 u23 23)⟩,⟨(R Z613 u108 108),Z1892,Z3496,Z4137⟩,⟨Z786,Z2117,Z3789,Z786⟩,⟨(R u18 Z1089 18),(R u63 Z2402 63),Z3935,(R u18 Z1089 18)⟩⟩,⟨⟨(R u104 Z392 104),(R u127 (R u95 Z1594 95) 127),(R (R Z2964 u123 123) u125 125),Z4046⟩,⟨Z640,(R u98 Z1950 98),Z3595,Z4166⟩,⟨Z818,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3837,Z818⟩,⟨(R u32 Z1202 32),(R u34 (R u18 Z2551 18) 34),Z3958,(R u32 Z1202 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
