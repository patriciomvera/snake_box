import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2260842 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (lf 53328528793629) (lf 1679555) (lf 66527500754985)) (node (node (lf 112710479093899) (lf 10469851164) (lf 112710479093899) (lf 112710479093899)) (lf 12416524425) (lf 15906611405) (lf 136905641074869)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 7852433491) (lf 3522845)) (node (node (lf 119307280507029) (lf 16108003440) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 53332555767837) (lf 3457359))) (node (node (node (lf 4764852231) (lf 10939924496) (lf 4764852231) (lf 4764852231)) (lf 1859747) (lf 13490512007) (lf 8855486620552901755048)) (node (node (lf 25840603750407) (lf 126454441230366) (lf 25840603750407) (lf 25840603750407)) (lf 95669055742114) (lf 114363102478534) (lf 1121530463204868280)) (node (node (lf 1220629) (lf 1876026) (lf 1220629) (lf 1220629)) (lf 63225610018867) (lf 14564352199) (lf 3162411)) (node (node (lf 32437539397651) (lf 16107061360) (lf 32437539397651) (lf 32437539397651)) (lf 12416524441) (lf 6510338079) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 85772107743256) (lf 92919001325703) (lf 92919001325703)) (lf 30239724199943) (lf 13490512009) (lf 110016824881924623227781164)) (node (node (lf 113810124955787) (lf 15033172003) (lf 113810124955787) (lf 113810124955787)) (lf 15906250925) (lf 62128917192721) (lf 8658067569)) (node (node (lf 30238247673863) (lf 868419) (lf 30238247673863) (lf 30238247673863)) (lf 7852171315) (lf 66526963769369) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 15101264080) (lf 3539307))) (node (node (node (lf 11476770955) (lf 10201481240) (lf 11476770955) (lf 11476770955)) (lf 8486322024707295297670) (lf 13893197963) (lf 132506990543024)) (node (node (lf 82209907429036952849055752) (lf 100067235512366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524477583) (lf 132506252353681) (lf 3482023)) (node (node (lf 12282159251) (lf 13825359950) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 123709622395033) (lf 3350935)) (node (lf 18144022454295) (lf 12617973936) (lf 57731273482311) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 18143888220177) (lf 1745101) (lf 108807751456828358694338600)) (node (node (lf 774704907479523466) (lf 10469998620) (lf 774704907479523466) (lf 774704907479523466)) (lf 1400875) (lf 44535523139655) (lf 2039929)) (node (node (lf 5570256915) (lf 15369420854) (lf 5570256915) (lf 5570256915)) (lf 11879702673) (lf 7852433429) (lf 3473695)) (node (node (lf 119309428007061) (lf 16644874360) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136281) (lf 68725718556701) (lf 3277139))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (lf 1482915) (lf 15503777927) (lf 1630362445917470794)) (node (node (lf 81605370651179753903570950) (lf 136350046027806) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3288703019) (lf 113813011087502) (lf 68727329366109)) (node (node (lf 99516339626131) (lf 933946) (lf 99516339626131) (lf 99516339626131)) (lf 63225878470707) (lf 14497235142) (lf 3359023)) (node (node (lf 10404098780955983101962) (lf 1015922) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 33539064487979) (lf 53332555800657) (lf 3359079))) (node (node (node (lf 900812294115631238) (lf 95667712540696) (lf 900812294115631238) (lf 900812294115631238)) (lf 88859811084653856798556166) (lf 15638143177) (lf 1974385)) (node (node (lf 113811198697607) (lf 1876131) (lf 113811198697607) (lf 113811198697607)) (lf 8707709976289488486540) (lf 123709085573321) (lf 8657969249)) (node (node (lf 10256632912558071889926) (lf 933955) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 93091568025198314593337364) (lf 16711885013) (lf 3506487)) (node (lf 121506572230805) (lf 11658900734476825231388) (lf 106994141352965631956762658) (lf 3285391))) (node (node (node (lf 13624270987) (lf 10469269532) (lf 13624270987) (lf 13624270987)) (lf 7046766631) (lf 6241755211) (lf 1666395641519816754)) (node (node (lf 114910844559503) (lf 113261375242286) (lf 114910844559503) (lf 114910844559503)) (lf 792729753094504590) (lf 8855446076609906966672) (lf 3211535)) (node (node (lf 12282159239) (lf 15369764960) (lf 12282159239) (lf 12282159239)) (lf 11437260579666835947542) (lf 14832787659) (lf 3227973)) (node (lf 86440483642843358226989070) (lf 12617973936) (lf 1612345848116068390) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (lf 1335331) (lf 1630279) (lf 132506789404841)) (node (node (lf 17043571204103) (lf 100066161770526) (lf 17043571204103) (lf 17043571204103)) (lf 32438747488267) (lf 43435743043599) (lf 13872528070710125199416)) (node (node (lf 12013707411) (lf 12214747190) (lf 12013707411) (lf 12013707411)) (lf 16174686381) (lf 14295916693) (lf 3195173)) (node (node (lf 972878684850667668) (lf 131956831289446) (lf 972878684850667668) (lf 972878684850667668)) (lf 12416639157) (lf 15101305045) (lf 3342685))) (node (node (node (lf 11208351879) (lf 9664503824) (lf 11208351879) (lf 11208351879)) (lf 1482925) (lf 5973286983) (lf 1941613)) (node (node (lf 113809185431691) (lf 12214255651) (lf 113809185431691) (lf 113809185431691)) (lf 7315267629) (lf 53331750412361) (lf 14020102025498824900668)) (node (node (lf 810733705035423890) (lf 13826023502) (lf 810733705035423890) (lf 810733705035423890)) (lf 92487031319405306755432466) (lf 14497136790) (lf 3506479)) (node (lf 10671595675) (lf 11584834534455804051482) (lf 106390194929471084095537184) (lf 3539303))) (node (node (node (lf 1812062219) (lf 13087473688) (lf 1812062219) (lf 1812062219)) (lf 127005875314855) (lf 1663051) (lf 13577380161132188991536)) (node (node (lf 7600842271574581174410) (lf 16107044899) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 34637770743847) (lf 123709085573265) (lf 3219847)) (node (node (lf 87421443301511) (lf 1015875) (lf 87421443301511) (lf 87421443301511)) (lf 16443154611) (lf 15101272217) (lf 3359035)) (node (lf 121508719730829) (lf 4228341815) (lf 860261) (lf 3457393))) (node (node (node (lf 7453250302387237781643) (lf 10469457948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 89464347826477860678582280) (lf 7315628109) (lf 68727597867123)) (node (node (lf 792713258540826760) (lf 126455514972206) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450033) (lf 63227623530515) (lf 3522833)) (node (node (lf 48930482233367) (lf 15033319520) (lf 48930482233367) (lf 48930482233367)) (lf 101717107859607) (lf 1810587) (lf 3211591)) (node (lf 86441664369572064459407374) (lf 680003) (lf 127558852821158) (lf 3449251)))) (node (node (node (node (lf 873787397950750854) (lf 83572547584016) (lf 873787397950750854) (lf 873787397950750854)) (lf 811043) (lf 12027736542807803314182) (lf 136905372803273)) (node (node (lf 43433863553039) (lf 113260301500446) (lf 43433863553039) (lf 43433863553039)) (lf 90067113590792198824411146) (lf 12322848423038629232654) (lf 136904835801273)) (node (node (lf 12013756563) (lf 1597498) (lf 12013756563) (lf 12013756563)) (lf 16174686353) (lf 16443482325) (lf 3211559)) (node (node (lf 1269787) (lf 16107044970) (lf 1269787) (lf 1269787)) (lf 16711622839) (lf 14832738461) (lf 3440993))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 7047159881) (lf 68726792478797)) (node (node (lf 96217938927759) (lf 1597475) (lf 96217938927759) (lf 96217938927759)) (lf 11611234445) (lf 62128917192781) (lf 1056831)) (node (node (lf 17044108140563) (lf 1597541) (lf 17044108140563) (lf 17044108140563)) (lf 100067571941522) (lf 53332287332377) (lf 3244337)) (node (lf 10671579275) (lf 33539064504349) (lf 123709890961617) (lf 3359083))) (node (node (node (lf 5033385995) (lf 15369175064) (lf 5033385995) (lf 5033385995)) (lf 127005875298439) (lf 12175328511995280900106) (lf 132507057660081)) (node (node (lf 44532435656719) (lf 16643981347) (lf 44532435656719) (lf 44532435656719)) (lf 11142112670088899641358) (lf 132505178579089) (lf 3326211)) (node (node (lf 10268893319) (lf 15369617486) (lf 10268893319) (lf 10268893319)) (lf 12685058197) (lf 136904298930389) (lf 3506491)) (node (lf 990895282651873420) (lf 4228309023) (lf 1908965) (lf 3359091))) (node (node (node (lf 86321394720907) (lf 123155772080156) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 13758980237) (lf 68727329415221)) (node (node (lf 936845489248256136) (lf 136351119769646) (lf 936845489248256136) (lf 936845489248256136)) (lf 62125695688745) (lf 1728659) (lf 3522841)) (node (node (lf 84628054144109948558278664) (lf 15436914790) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101167352135830) (lf 1663131) (lf 3244363)) (node (lf 10671538318) (lf 1728707) (lf 66528037642343) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (lf 18144022437905) (lf 1679561) (lf 66528037642313)) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 15637881001) (lf 14832738445) (lf 136355885383892)) (node (node (lf 3422740499) (lf 113261912113206) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 6241853525) (lf 3359007)) (node (node (lf 101715094462601) (lf 933989) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136309) (lf 68725987057741) (lf 3490127))) (node (node (node (lf 2617434119) (lf 95667175669776) (lf 2617434119) (lf 2617434119)) (lf 10773348927599370633250) (lf 15503843527) (lf 9150634525732254580904)) (node (node (lf 43432789794823) (lf 10604068894) (lf 43432789794823) (lf 43432789794823)) (lf 94569476931722) (lf 936862535504150670) (lf 136904768684216)) (node (node (lf 29139004497941) (lf 15435874362) (lf 29139004497941) (lf 29139004497941)) (lf 63225878454323) (lf 14564352151) (lf 3244331)) (node (node (lf 32437539397643) (lf 136355548954736) (lf 32437539397643) (lf 32437539397643)) (lf 16711622825) (lf 6375989279) (lf 3162467))) (node (node (node (lf 110511187370119) (lf 86871619387416) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 14564335817) (lf 132507057627309)) (node (node (lf 113811198697611) (lf 15033720928) (lf 113811198697611) (lf 113811198697611)) (lf 12684992653) (lf 123709085573325) (lf 8658067553)) (node (node (lf 30238650327059) (lf 1597546) (lf 30238650327059) (lf 30238650327059)) (lf 4094107701) (lf 66526426767385) (lf 3408183)) (node (lf 85837127663781805736280076) (lf 68723570810909) (lf 1859683) (lf 3178861))) (node (node (node (lf 13624254603) (lf 136349643374616) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 927853687049044106) (lf 132506722107568)) (node (node (lf 97316511015053) (lf 11677417518) (lf 97316511015053) (lf 97316511015053)) (lf 96218744414351) (lf 8855446076609906966728) (lf 3514795)) (node (node (lf 100615985488007) (lf 136353267253326) (lf 100615985488007) (lf 100615985488007)) (lf 31339772698647) (lf 136904298930329) (lf 3547567)) (node (lf 18144022454287) (lf 1540280) (lf 57731273252903) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 53328528777241) (lf 1876173) (lf 108807751488355205353373736)) (node (node (lf 918828891648401546) (lf 10603487262) (lf 918828891648401546) (lf 918828891648401546)) (lf 32438747504683) (lf 44535523139599) (lf 66528306077785)) (node (node (lf 5570453523) (lf 126456051843126) (lf 5570453523) (lf 5570453523)) (lf 16174686383) (lf 14564368595) (lf 3490079)) (node (node (lf 119309428007049) (lf 1015909) (lf 119309428007049) (lf 119309428007049)) (lf 66524279119897) (lf 68725718491165) (lf 3342675))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (lf 1417385) (lf 8486430125394151096454) (lf 1630362445917470762)) (node (node (lf 81605370723237347941498886) (lf 10604216350) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094009387) (lf 1712209) (lf 68727329366077)) (node (node (lf 117108525670547) (lf 16643981370) (lf 117108525670547) (lf 117108525670547)) (lf 63225610002451) (lf 118761350283414) (lf 3408175)) (node (node (lf 10404224881745549475850) (lf 16644014200) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 33539064422427) (lf 53332555800609) (lf 3408231))) (node (node (node (lf 900812294652502150) (lf 100065759117336) (lf 900812294652502150) (lf 900812294652502150)) (lf 100617059377319) (lf 14564270217) (lf 62129722695761)) (node (node (lf 113811198828687) (lf 15436374118) (lf 113811198828687) (lf 113811198828687)) (lf 1433647) (lf 132505178595529) (lf 3162371)) (node (node (lf 87421443301523) (lf 1597554) (lf 87421443301523) (lf 87421443301523)) (lf 12416622771) (lf 14564368537) (lf 3522871)) (node (lf 103914386186381) (lf 12685058205) (lf 125359560868002) (lf 3375473))) (node (node (node (lf 11476885643) (lf 10940022812) (lf 11476885643) (lf 11476885643)) (lf 3825606697) (lf 7315497035) (lf 1666395641519685682)) (node (node (lf 97316510998665) (lf 123156980039726) (lf 97316510998665) (lf 97316510998665)) (lf 96768768688270) (lf 8855446076609906933904) (lf 3244303)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579666835849238) (lf 1810643) (lf 3260741)) (node (lf 86441664369572614550798358) (lf 1597507) (lf 1612345298024710182) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (lf 319523) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 25839664226311) (lf 10603675678) (lf 25839664226311) (lf 25839664226311)) (lf 58827831894059) (lf 12322848423588720623686) (lf 13872528070710125068344)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 14832836821) (lf 3227941)) (node (node (lf 7969822186296669536392) (lf 15435972710) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 15101305037) (lf 3318163))) (node (node (node (lf 13355835527) (lf 15369109520) (lf 13355835527) (lf 13355835527)) (lf 1876141) (lf 7047028807) (lf 68727060930667)) (node (node (lf 87420906365063) (lf 12215148598) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 62128917192783) (lf 14020102025498824769596)) (node (node (lf 954862087250813074) (lf 15033172035) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617462112403) (lf 14094483606) (lf 3522863)) (node (lf 10537361555) (lf 11584834534455803985946) (lf 106390194929471084095471648) (lf 3211625))) (node (node (node (lf 2885804043) (lf 113259898847256) (lf 2885804043) (lf 2885804043)) (lf 100617059360903) (lf 58829174317131) (lf 13577380161132188794928)) (node (node (lf 7600842271574581174406) (lf 16107462768) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 25841409253391) (lf 132505178595473) (lf 3227907)) (node (node (lf 100615985504407) (lf 1597564) (lf 100615985504407) (lf 100615985504407)) (lf 12685090997) (lf 16711885001) (lf 3391803)) (node (lf 846763051944411276) (lf 4228341807) (lf 893029) (lf 3482023))) (node (node (node (lf 1155085) (lf 10469531676) (lf 1155085) (lf 1155085)) (lf 11879653543) (lf 14027432139) (lf 66528306159701)) (node (node (lf 936828446616682632) (lf 11677810734) (lf 936828446616682632) (lf 936828446616682632)) (lf 26941189365777) (lf 1522262859110170642) (lf 3211543)) (node (node (lf 31337759301641) (lf 136354475212896) (lf 31337759301641) (lf 31337759301641)) (lf 100617327796375) (lf 1728715) (lf 3342663)) (node (lf 87421577519247) (lf 811075) (lf 127558852591782) (lf 3473785)))) (node (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 1368227) (lf 13893181639) (lf 136905372803241)) (node (node (lf 25840603750411) (lf 123155906297886) (lf 25840603750411) (lf 25840603750411)) (lf 90068884478223274941366282) (lf 114912858300615) (lf 136905574121688)) (node (node (lf 14161240211) (lf 13825065018) (lf 14161240211) (lf 14161240211)) (lf 8855234388183685070992) (lf 14832803989) (lf 3309863)) (node (node (lf 17044376608787) (lf 933994) (lf 17044376608787) (lf 17044376608787)) (lf 12416622745) (lf 123709890928797) (lf 3473761))) (node (node (node (lf 13745036271623) (lf 9664610320) (lf 13745036271623) (lf 13745036271623)) (lf 30239724216359) (lf 14027399367) (lf 68726792478765)) (node (node (lf 113810124972175) (lf 1597603) (lf 113810124972175) (lf 113810124972175)) (lf 15906218155) (lf 62127843418129) (lf 778303)) (node (node (lf 30238247673875) (lf 1876163) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 66526426865689) (lf 3309875)) (node (lf 1286173) (lf 68723570860085) (lf 123709823844560) (lf 3391851))) (node (node (node (lf 5033517067) (lf 126454038577176) (lf 5033517067) (lf 5033517067)) (lf 6715398561535624495238) (lf 13893214411) (lf 132506789224625)) (node (node (lf 44533509529617) (lf 16644333688) (lf 44533509529617) (lf 44533509529617)) (lf 11142112669538808283150) (lf 132506252353737) (lf 3350935)) (node (node (lf 12282175639) (lf 126457662455886) (lf 12282175639) (lf 12282175639)) (lf 16443220149) (lf 123709622493337) (lf 3522875)) (node (lf 8117414155484147122316) (lf 4228243487) (lf 1941733) (lf 3391859))) (node (node (node (lf 95117487743115) (lf 10469810204) (lf 95117487743115) (lf 95117487743115)) (lf 12416589993) (lf 14832771277) (lf 68727597867093)) (node (node (lf 936845489248239752) (lf 11677958190) (lf 936845489248239752) (lf 936845489248239752)) (lf 62125695688721) (lf 1744981) (lf 3244315)) (node (node (lf 84628054252200188107210772) (lf 868453) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352037526) (lf 120960373571738) (lf 3342667)) (node (lf 87421510402190) (lf 1859779) (lf 62129454243913) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3473789) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528793625) (lf 1745097) (lf 66528037642281)) (node (node (lf 112710479126669) (lf 10469916700) (lf 112710479126669) (lf 112710479126669)) (lf 15637749897) (lf 8707854109071898132620) (lf 136355885383860)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 11879702697) (lf 7852466261) (lf 3408159)) (node (node (lf 119309428007063) (lf 1876082) (lf 119309428007063) (lf 119309428007063)) (lf 31339772715033) (lf 53332555702301) (lf 3539279))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (lf 1384611) (lf 13893165191) (lf 9150666052578913616040)) (node (node (lf 43433863536647) (lf 131951999451166) (lf 43433863536647) (lf 43433863536647)) (lf 95668988559498) (lf 114363102478478) (lf 1121530463204868280)) (node (node (lf 46732801187861) (lf 868410) (lf 46732801187861) (lf 46732801187861)) (lf 63225475784723) (lf 14564253847) (lf 3309867)) (node (node (lf 32437673615379) (lf 16107143280) (lf 32437673615379) (lf 32437673615379)) (lf 16711622809) (lf 1843297) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 10200834072) (lf 92919001391241) (lf 92919001391241)) (lf 56628003266567) (lf 15638077641) (lf 131957302001836)) (node (node (lf 96217938911367) (lf 1876003) (lf 96217938911367) (lf 96217938911367)) (lf 15906349229) (lf 132505178595533) (lf 8658034801)) (node (node (lf 30238650327047) (lf 16107044931) (lf 30238650327047) (lf 30238650327047)) (lf 7852204085) (lf 12691900403601361141784) (lf 3424567)) (node (lf 86322065875085) (lf 68723570745373) (lf 63229100089443) (lf 3244397))) (node (node (node (lf 10403045515) (lf 10201563160) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 97316511015049) (lf 11677491246) (lf 97316511015049) (lf 97316511015049)) (lf 792729753094504590) (lf 8265082710607389065360) (lf 3547567)) (node (node (lf 10671546503) (lf 13825441870) (lf 10671546503) (lf 10671546503)) (lf 30239992635415) (lf 136903761928345) (lf 3178821)) (node (lf 18144022421519) (lf 1540272) (lf 1612345848116297798) (lf 3277173)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 53328528777233) (lf 1876181) (lf 136905372803303)) (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (lf 58827026571307) (lf 44535523106831) (lf 66528306077753)) (node (node (lf 10134659219) (lf 12214681654) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 14832804051) (lf 3522847)) (node (node (lf 828746454143238280) (lf 1876092) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279021593) (lf 12839366271999003951132) (lf 3211609))) (node (node (node (lf 13355786375) (lf 113259361976336) (lf 13355786375) (lf 13355786375)) (lf 1482921) (lf 1646665) (lf 1630362445917274154)) (node (node (lf 87420906365067) (lf 11677319203) (lf 87420906365067) (lf 87420906365067)) (lf 7315234859) (lf 53331750412365) (lf 68726792364093)) (node (node (lf 99516339658901) (lf 1015866) (lf 99516339658901) (lf 99516339658901)) (lf 63225878437907) (lf 14497235094) (lf 3440943)) (node (lf 87421711769747) (lf 32439015923739) (lf 53332555735073) (lf 3424615))) (node (node (node (lf 1138699) (lf 10201022488) (lf 1138699) (lf 1138699)) (lf 127005338443943) (lf 15638012041) (lf 62129722695729)) (node (node (lf 6420178585566483398790) (lf 868387) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 26941189349415) (lf 114912858284177) (lf 3187075)) (node (node (lf 100615582834835) (lf 16643981379) (lf 100615582834835) (lf 100615582834835)) (lf 12685058227) (lf 15101272265) (lf 3211577)) (node (lf 103914386137229) (lf 12684992669) (lf 1876069) (lf 3408241))) (node (node (node (lf 13624369291) (lf 95667980976156) (lf 13624369291) (lf 13624369291)) (lf 7046832169) (lf 6241787981) (lf 1666395090623021106)) (node (node (lf 114910844559501) (lf 11677769774) (lf 114910844559501) (lf 114910844559501)) (lf 96768768655502) (lf 8855446076609772716176) (lf 3375377)) (node (node (lf 1253401) (lf 15033253984) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 14832787611) (lf 3293509)) (node (lf 86441664369572614550798350) (lf 581699) (lf 128108608413863) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 352291) (lf 56630151012359) (lf 136904835915945)) (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (lf 58827026554891) (lf 12322848423588720623630) (lf 13872528070709319761976)) (node (node (lf 12013723795) (lf 12214829110) (lf 12013723795) (lf 12013723795)) (lf 11879653521) (lf 16443449557) (lf 3309861)) (node (node (lf 972878684850667656) (lf 136354877866086) (lf 972878684850667656) (lf 972878684850667656)) (lf 12416639145) (lf 15101304989) (lf 3375457))) (node (node (node (lf 11208417415) (lf 126453501706256) (lf 11208417415) (lf 11208417415)) (lf 1876149) (lf 5973352521) (lf 62129722712141)) (node (node (lf 96216999387271) (lf 475171) (lf 96216999387271) (lf 96216999387271)) (lf 11879686315) (lf 53331750412305) (lf 14020102025498287898684)) (node (node (lf 954862087519248530) (lf 15033983072) (lf 954862087519248530) (lf 954862087519248530)) (lf 100067639189666) (lf 1777753) (lf 3178801)) (node (lf 10537361547) (lf 11584834533905444192282) (lf 106390194929471083827036192) (lf 3309929))) (node (node (node (lf 5033287691) (lf 123155503644696) (lf 5033287691) (lf 5033287691)) (lf 127005875364007) (lf 58829174300683) (lf 13577380161131920359472)) (node (node (lf 7600842271574514024582) (lf 933923) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11142112670088899674150) (lf 132506252353741) (lf 3260675)) (node (node (lf 10671562903) (lf 123159127523406) (lf 10671562903) (lf 10671562903)) (lf 12416622741) (lf 14564270233) (lf 3440955)) (node (lf 990878240020267148) (lf 4228341791) (lf 958565) (lf 3506545))) (node (node (node (lf 15944059559947) (lf 13087506460) (lf 15944059559947) (lf 15944059559947)) (lf 12416524455) (lf 14832738507) (lf 66528306159669)) (node (node (lf 7674638247921714299016) (lf 131953073193006) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688749) (lf 1745107) (lf 3293463)) (node (node (lf 48929945346057) (lf 15033401440) (lf 48929945346057) (lf 48929945346057)) (lf 828762948696850582) (lf 14161633435) (lf 3162443)) (node (lf 10671571094) (lf 1630403) (lf 127008761233574) (lf 3506553)))) (node (node (node (node (lf 1543626759) (lf 86871082516496) (lf 1543626759) (lf 1543626759)) (lf 1400995) (lf 127007486189767) (lf 132506789159081)) (node (node (lf 43432789794827) (lf 10604027934) (lf 43432789794827) (lf 43432789794827)) (lf 96218878664843) (lf 114912858267791) (lf 136905574121656)) (node (node (lf 14161436819) (lf 15033172026) (lf 14161436819) (lf 14161436819)) (lf 1466419) (lf 16443416725) (lf 3326247)) (node (node (lf 17044376608779) (lf 16643981418) (lf 17044376608779) (lf 17044376608779)) (lf 16711622837) (lf 123709890863261) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 136349106503696) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 14564270279) (lf 68727060930637)) (node (node (lf 113811198713999) (lf 13825064995) (lf 113811198713999) (lf 113811198713999)) (lf 12685025453) (lf 62128917192777) (lf 210015311609918)) (node (node (lf 17044108140551) (lf 15435874371) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 66526963769417) (lf 3391797)) (node (lf 51131384569883) (lf 33539064438813) (lf 15101296856) (lf 3441003))) (node (node (node (lf 9597722763) (lf 10201415704) (lf 9597722763) (lf 9597722763)) (lf 8486285992611741450374) (lf 113813212455051) (lf 132506990739664)) (node (node (lf 82209907429036952849072140) (lf 1015843) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524510375) (lf 123709085524113) (lf 3416479)) (node (node (lf 100615985488019) (lf 13825294414) (lf 100615985488019) (lf 100615985488019)) (lf 16443154581) (lf 136903762026649) (lf 3244349)) (node (lf 990895282651824268) (lf 12685090993) (lf 2007269) (lf 3424627))) (node (node (node (lf 112709673787531) (lf 15369207836) (lf 112709673787531) (lf 112709673787531)) (lf 11879653513) (lf 15906513101) (lf 68727597867061)) (node (node (lf 1204243) (lf 12214288438) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 5973385299) (lf 3293467)) (node (node (lf 84122774184073) (lf 1876074) (lf 84122774184073) (lf 84122774184073)) (lf 100617260679318) (lf 1810525) (lf 3359055)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 62129454243881) (lf 3375485))))) (node (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (lf 53328528793617) (lf 1876169) (lf 108807456308923179341512744)) (node (node (lf 112711552966797) (lf 136349911810076) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 1695823) (lf 134705476960436)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 132503030849705) (lf 7852499029) (lf 3440927)) (node (node (lf 101715094446217) (lf 16643981413) (lf 101715094446217) (lf 101715094446217)) (lf 66524279136297) (lf 68725987057693) (lf 3162451))) (node (node (node (lf 9597689991) (lf 9664151568) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 127007486173319) (lf 59930565173323)) (node (node (lf 43433863667727) (lf 10604134430) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 114363102445710) (lf 70926889558125)) (node (node (lf 86321931657363) (lf 16107044922) (lf 86321931657363) (lf 86321931657363)) (lf 32439284424723) (lf 14161600663) (lf 3326251)) (node (node (lf 32437673615371) (lf 16643981426) (lf 32437673615371) (lf 32437673615371)) (lf 9150418326558640242840) (lf 53332690018385) (lf 3342691))) (node (node (node (lf 110511187435657) (lf 10939990040) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137479) (lf 14027399305) (lf 130307430383788)) (node (node (lf 113810124955783) (lf 1335397) (lf 113810124955783) (lf 113810124955783)) (lf 15906218125) (lf 114912858316945) (lf 8658034785)) (node (node (lf 10256524826167014998022) (lf 16107724912) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7852236853) (lf 15101272277) (lf 3473719)) (node (lf 103914386186389) (lf 11658617006051033448476) (lf 106993846205060452603936802) (lf 3342701))) (node (node (node (lf 11476787339) (lf 86871887822876) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 5436448843) (lf 1666395641519816786)) (node (node (lf 114908697059465) (lf 13087653934) (lf 114908697059465) (lf 114908697059465)) (lf 96768768688294) (lf 8855378520966094717072) (lf 3383707)) (node (node (lf 12282224791) (lf 15033213024) (lf 12282224791) (lf 12282224791)) (lf 11437260579666835947558) (lf 9150593986187708924056) (lf 3195205)) (node (lf 17044242358287) (lf 1507504) (lf 1612345848116297766) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 53328528744465) (lf 1026937276964864194) (lf 132506789404873)) (node (node (lf 25839664226315) (lf 95668115193886) (lf 25839664226315) (lf 25839664226315)) (lf 58827831877675) (lf 52232104534087) (lf 13872528070710125199448)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 11879686289) (lf 16443416787) (lf 3178789)) (node (node (lf 972861642219094152) (lf 15435907174) (lf 972861642219094152) (lf 972861642219094152)) (lf 11511025036863824265240) (lf 12839492372788570325020) (lf 3244381))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (lf 1876137) (lf 5436416071) (lf 1630361895557480490)) (node (node (lf 96216999387275) (lf 11678277678) (lf 96216999387275) (lf 96216999387275)) (lf 4094042157) (lf 62127843434573) (lf 14020102025498824900700)) (node (node (lf 117108525703317) (lf 13825065027) (lf 117108525703317) (lf 117108525703317)) (lf 92487031301390908245950482) (lf 118761350283414) (lf 3457327)) (node (lf 87421711769739) (lf 11584834534455804051498) (lf 106390194929471084095537232) (lf 3457383))) (node (node (node (lf 1006739467) (lf 10201096216) (lf 1006739467) (lf 1006739467)) (lf 100616656707719) (lf 8560262142083443769480) (lf 13577380161132188991568)) (node (node (lf 7600842263877932630150) (lf 1335402) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189349391) (lf 132506252353743) (lf 3195139)) (node (node (lf 10268893331) (lf 16644595832) (lf 10268893331) (lf 10268893331)) (lf 12148170901) (lf 16711950553) (lf 3309881)) (node (lf 121508719730837) (lf 103915929829532) (lf 827491) (lf 3441009))) (node (node (node (lf 13624500363) (lf 100066027552796) (lf 13624500363) (lf 13624500363)) (lf 7046897705) (lf 5436448781) (lf 2007157)) (node (node (lf 114910844559497) (lf 15369355310) (lf 114910844559497) (lf 114910844559497)) (lf 96218677297294) (lf 1728595) (lf 3457297)) (node (node (lf 31338296188951) (lf 131956428636256) (lf 31338296188951) (lf 31338296188951)) (lf 101717107957911) (lf 1810635) (lf 3342661)) (node (lf 86441664369572614550765582) (lf 614467) (lf 127558852821190) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 417827) (lf 12027628456416746422278) (lf 128108608430249)) (node (node (lf 43432789811215) (lf 13087522846) (lf 43432789811215) (lf 43432789811215)) (lf 58827831861259) (lf 12322848423588720590862) (lf 136905641238713)) (node (node (lf 14161207443) (lf 548922) (lf 14161207443) (lf 14161207443)) (lf 16174686377) (lf 14564368533) (lf 3326245)) (node (node (lf 972878684850651272) (lf 15436054630) (lf 972878684850651272) (lf 972878684850651272)) (lf 12416639129) (lf 14832803997) (lf 3408225))) (node (node (node (lf 13355901063) (lf 9664544784) (lf 13355901063) (lf 13355901063)) (lf 1026919682631073954) (lf 7047094345) (lf 62129722712109)) (node (node (lf 113809185431687) (lf 1335354) (lf 113809185431687) (lf 113809185431687)) (lf 12684992683) (lf 62127843434513) (lf 1056863)) (node (node (lf 1237015) (lf 1876035) (lf 1237015) (lf 1237015)) (lf 98968060313746) (lf 66526963769429) (lf 3211569)) (node (lf 10671579283) (lf 1548349) (lf 106390194929469984315408416) (lf 3342697))) (node (node (node (lf 2885902347) (lf 10201374744) (lf 2885902347) (lf 2885902347)) (lf 127005338427527) (lf 12175202411205714526218) (lf 132507057856689)) (node (node (lf 1187857) (lf 1335410) (lf 1187857) (lf 1187857)) (lf 11142112670088899674126) (lf 123709085556881) (lf 3293443)) (node (node (lf 100615582834823) (lf 13825253454) (lf 100615582834823) (lf 100615582834823)) (lf 16443187381) (lf 16711884953) (lf 3473723)) (node (lf 990895282651873428) (lf 4228309039) (lf 1876195) (lf 3539313))) (node (node (node (lf 24740957921293) (lf 113260167282716) (lf 24740957921293) (lf 24740957921293)) (lf 11342766217) (lf 15906480331) (lf 68727329415253)) (node (node (lf 936845489248256140) (lf 11677876270) (lf 936845489248256140) (lf 936845489248256140)) (lf 26941189333009) (lf 14295916691) (lf 3424537)) (node (node (lf 48932092846103) (lf 15435874405) (lf 48932092846103) (lf 48932092846103)) (lf 101167352135846) (lf 1728667) (lf 3195211)) (node (lf 10671571086) (lf 1663171) (lf 1908841) (lf 3539321)))) (node (node (node (node (lf 2617368583) (lf 9663963152) (lf 2617368583) (lf 2617368583)) (lf 1466531) (lf 15503794375) (lf 9150666052579048063144)) (node (node (lf 43433863536651) (lf 15369224222) (lf 43433863536651) (lf 43433863536651)) (lf 783720904639398026) (lf 113813078204559) (lf 136905573990584)) (node (node (lf 7748434236364146507923) (lf 827450) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32439284441139) (lf 9003002018649834406036) (lf 3522857)) (node (node (lf 32437673631771) (lf 1015914) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 6510338127) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 9664692240) (lf 84122371432583) (lf 84122371432583)) (lf 56628540153895) (lf 15638012103) (lf 68727060930605)) (node (node (lf 96217938911371) (lf 13825761358) (lf 96217938911371) (lf 96217938911371)) (lf 11879686285) (lf 53331750363153) (lf 8658067577)) (node (node (lf 30238650343447) (lf 15436636262) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 53332287234073) (lf 3424565)) (node (lf 33537050976269) (lf 68723570860077) (lf 15101296848) (lf 3457387))) (node (node (node (lf 10403029131) (lf 131951596797976) (lf 10403029131) (lf 10403029131)) (lf 8486322021408760414342) (lf 13758980235) (lf 132506990739632)) (node (node (lf 82209907429036952849072136) (lf 1335420) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524510351) (lf 132505178546321) (lf 3449251)) (node (node (lf 10671546515) (lf 131955220676686) (lf 10671546515) (lf 10671546515)) (lf 9002857885867424759956) (lf 136904298930377) (lf 3309885)) (node (lf 1302559) (lf 12617973936) (lf 1892455) (lf 3473779))) (node (node (node (lf 95118293049483) (lf 126454307012636) (lf 95118293049483) (lf 95118293049483)) (lf 15637815465) (lf 14027432077) (lf 112434676557187076642734132)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 11216124826914660876304) (lf 6241820755) (lf 3490077)) (node (node (lf 101715094462613) (lf 16107044965) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 68725987057749) (lf 3440975)) (node (lf 18144022470673) (lf 1646787) (lf 66527500755017) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b641782fb11d5 0x26be1f683f30bc9 0x26c610982190bcd 0x12924d9c443081d) (w 0xb5a4dac4a90876 0x20343d449b7812a 0x26ee40687029373 0x1eb44dec7f10e59)) (q (w 0x25ac2fc8972937f 0x270e2a0885a9383 0x268c4b7854110bd 0x2f426384a4938b) (w 0x26544e1896a938f 0x27263f887ee9387 0x272e3f787f10f9d 0x1ca24e6c555081d))) (q (q (w 0x1fc43cc4729901a 0x17e434749cf8fde 0x274e4dd879493a3 0x202c35e49d583de) (w 0x20343f549d78dce 0x1b7c3f7869293b3 0x2776406879493b7 0x1e544efc80d1015)) (q (w 0x278e2da89e18d7a 0x17944f2c9b90fd5 0x1d424f3c5f913a2 0x130441a4751901a) (w 0x130440e49e99322 0x1e4c38a49eb914a 0x27b61fe82230eda 0x17ac4f7c6e10f5d)))) (q (q (q (w 0xde24f9c7f313e3 0x277c3f549f584ea 0x1d024fbc6bd13bf 0xdfc1bc49d993b2) (w 0x27ee13c862493f3 0x26ca4fec02f094d 0x280625389ff88e6 0x202c501c80d0f95)) (q (w 0x131c266840e940b 0x1c36372870c940f 0x1f2a504c24305a9 0x205435e4a0b8e52) (w 0x283e38586e3141b 0x284639787d30e11 0x284e260820f0b69 0x12a250ac1590a61))) (q (q (w 0xa4c16b4a019402 0x28664478893142f 0x7ea50dc4231069 0x17b43114a1d82ce) (w 0x11742504a1f887e 0xeec3584a21898a 0x197a511c6bf0cfa 0x1942512c66308fa)) (q (w 0x12a513c2f90c0a 0x110c2984a298056 0x107c12e4a2b8876 0x280c3d44a2d8072) (w 0x1a544e586508f53 0x28be35f86330bf2 0x10ac518c4c5081d 0x28440f64a338876))))) (q (q (q (q (w 0x81409f81ee946b 0x133c32e4a3787b2 0x1e3c3f487689473 0x17c22c6c58d07fa) (w 0x155c351478f84aa 0x28f61cd82369477 0x1e5a51fc5610b81 0x1702520c7ff1002)) (q (w 0x1e342a24a43899e 0x5540fa45458da2 0x1e360aa81f88da3 0x7da522c6d1111d) (w 0x32c4814a478196 0x2fc00c4a4991c2 0x292e47089011166 0x1e72373c6e70ff9))) (q (q (w 0x1f4c3c04a4d8f3e 0xe942b186a48f03 0x293e2ec85dd1312 0x1702528c31707cd) (w 0x1e7c3c14a5389b6 0x295636f87448f07 0x224a52bc9d30b65 0x20043a94a5987a2)) (q (w 0x6252ec70514b7 0x6252fc8df12a6 0x62530c8c3126a 0x6bc45bc919116e) (w 0xaf41e74a63835a 0x299e1f183e714cb 0x1282534c4c9081d 0x164c5344a6b8846)))) (q (q (q (w 0x29b62a885bc94d3 0x1b7c408c8110d79 0x28f61d08a3c94df 0xb9a4e6c54b1399) (w 0x1b843974a7184aa 0x29d61bf836a94e7 0x6253bc4c3081d 0x29e620788c99192)) (q (w 0x1d223a0c80d0e81 0x29ee385836b0dc6 0x1f5a381ca030e05 0x62501c6550dca) (w 0x204a53ec9011166 0x1af43978a7f8fa6 0x632540c2d90e5f 0x1cca541c39702a6))) (q (q (w 0x2a1e16c8a858dca 0xf92544c29d05d5 0x20043ff4a8b8602 0x2a3e371870a951b) (w 0x7da548c5570d3d 0xc0411b4a938182 0x263446f88fb152b 0x2a6606582ea952f)) (q (w 0x1c2c16c86e30e61 0x2a5c18288fa8dc7 0x2a5e3b283fc8e63 0x237e4c688df046d) (w 0x1b6e11186db0e2d 0x7d238bc0bf03ed 0xc1454a4a9b8296 0xb643948794952b)))))) (q (q (q (q (q (w 0x2a7e27c852c953b 0x2a8610d821f06f9 0x2a8e1fa83f90a65 0xf82552c0cb03f5) (w 0x296c3a14aa78616 0x2aae1b683b11553 0x7d2556ca410b6d 0x20343be4aaf836e)) (q (w 0x2ac624b87950efb 0x25ca559c423094d 0x17ca55ac6c30d7e 0x1d1255bc24d0c22) (w 0x9fc11b49bd937a 0xaf434f86a306b6 0x2aee18883e49573 0x15161fe85450ecd))) (q (q (w 0x2af610d821f06ed 0x1a242b18a4f1572 0x2ae61cb83e307ce 0xd6428d81cf0269) (w 0x128403480cc957f 0x11d42074ac1894e 0x2b0e2df84a107ee 0x2afa562c34d06ed)) (q (w 0x6542de8abf821a 0xf544714ac7832e 0xf4c4494ac9911e 0x2b265648acb87b6) (w 0x2af412a8ac51529 0x43c0e38134957b 0x7d428b8359159b 0xf8c0a98a83158e)))) (q (q (q (w 0x168c4474ac7872e 0x9541774acf91d2 0xfd41fd85f495a3 0x198415d82e695a7) (w 0x17a256ac4cf0606 0x22844528ad78bf2 0x22a42d1896295b3 0x2b763d4865495b7)) (q (w 0x228445285f915b2 0x22bc473801895b3 0x2a8c550801895bf 0x146c0e481349543) (w 0x22fc00c4ae1821e 0x168445048bf9262 0x17144514ae392d6 0x25b2573c8a715cb))) (q (q (w 0x16844b88ae98b8a 0xd3c09a4aeb95ce 0x227c2d0896895db 0x230c2d0888c95df) (w 0x2bc62cc81d49187 0x7ba56ccad91151 0x2bce1ed82d91422 0x13de2a584f70a59)) (q (w 0x188a12ec21b04b9 0x2bd6330865f088a 0xbb257bc351066d 0x21fa57cc24b060a) (w 0x2bee49188a1033e 0x1c2e385879f1029 0x1a7240aca0f03dd 0x198a57ec5d90bba))))) (q (q (q (q (w 0x1f4257fc4430892 0x20343dc47d18dc2 0x1a52580c7eb0f73 0x2c163278b039396) (w 0xeca583c427094d 0xe9a584c3c10526 0x1942585c22b0462 0x1fc43ee4b0d9416)) (q (w 0x18403380f08fbb 0x203640687d880c3 0x191a587c6310cbd 0xa0c331865f08fa) (w 0xfe42954b11845e 0x31c00c4b1387ea 0x2c5e3dc87fc962b 0x20343e54b198c52))) (q (q (w 0x1f6c40087429637 0x1acc37387d88e87 0x1adc19483c10cd2 0x1f661a983ce8dcf) (w 0x200a58ec7eb0d29 0x1fbe3f786b30dbe 0x2c7e0b2815f0031 0x191a590c4ab094d)) (q (w 0x17e45824b238bb6 0x1fb2582c6b70c66 0x26f41b34b25951a 0x1aec194829305b6) (w 0x2ca63fc86ca964f 0x2cae11180050e1e 0x209a14ac28d052a 0x2cb648d88930176)))) (q (q (q (w 0x22a2597c5410d25 0x20043ed4b318ce2 0x2cd640687ea9667 0x1d0c1b44b378cd2) (w 0x1a4a59cc6bb0cd2 0x198259dc36913b2 0xa4c16d4b3d85e2 0x2d0611c85ea967f)) (q (w 0x2d0e3ed88010f55 0x1225a2c0e50319 0x2cc44554b478896 0x2d2622886289663) (w 0x1b2e36686cb0009 0x16da366c9db1005 0x2a343e649db8a82 0x2d2e338866a8f9b))) (q (q (w 0x1a525a6c1b714c1 0xa8a4ecc36b13b2 0x20043954b4f856a 0xf823a9c75316a3) (w 0x2d5618b8b53879e 0x23e25abc22b045a 0x25825acc92b0526 0x240a5adc9710b3e)) (q (w 0x25d25aec9050b3e 0x103a5afc9650b3e 0xca41da4b618996 0x90c16d4b638d76) (w 0x1b96372875a96cb 0x1adc2c383c10d65 0x2cbe1c48b2e8eb7 0x1ff25b3c2430bd5))))))) (q (q (q (q (q (q (w 0x31c0fc4b698ea2 0x1b86370874696d7 0x29825b6c6310d61 0x6dc0dc8b6f82ca) (w 0x198422284e496e3 0x273c34a4b738cbe 0x130417d865496eb 0x1a525bcc6b716ef)) (q (w 0x19bc3344b7b8bf2 0x167c2d0889896fb 0x25542d1889a96ff 0x130432a4b7f96fe) (w 0x2c0e58186549703 0x21525c1caa906cd 0xb5a5c2c8430b42 0x16844484b87811a))) (q (q (w 0x19c0fb4b89920a 0x167c4984b8b80d6 0x2c3416b4b8d926a 0x1aec35b88eb135a) (w 0x2d9635d8b64961b 0x6453085a1112d 0x53c29548c39186 0x22925c7c017139a)) (q (w 0x1fe43874b918616 0x1f6a5c9c2230f0e 0x168444747db96a2 0x16844514b9591d6) (w 0x1f4c3df4b9792da 0xbaa5ccc7570f7f 0xbaa5cdc2b7057a 0x1b843d74b9d84e6)))) (q (q (q (w 0x2e7e19483b08dc3 0x22fa5d0c8010f75 0x18aa5d1ca610b3e 0x3c25ccc3b31732) (w 0x1b941d74ba5862a 0x282e50582d6974f 0x18bc16b8b510f75 0x30458a4b518d76)) (q (w 0x22ce48088b316ba 0x2c564b5859f12b5 0x1d943c3c7f90f0d 0x2eae1fe84f31753) (w 0x1d943bac7f90ee9 0x25925d6c3fd08ae 0x16445344baf8ce2 0x16f45d8c5c114d3))) (q (q (w 0x2ed626785ba9767 0x2ede06380cb15bd 0x2dea225c44b01f5 0x18cc35a4b7b8d6e) (w 0x106c2a3840e9773 0x14c25ddc5330a5a 0x14c25dec54d0836 0x142c28685bb0936)) (q (w 0x2efe5de8bbb081e 0x1eb4317848f0bd5 0x1cb436e86df0f76 0x171414982db0e56) (w 0x18cc32946dd8d76 0x1cb63f887ac8dbf 0x12a23d6c9f504b9 0x164c20747bb8846))))) (q (q (q (q (w 0xd401c853293eb 0x2f0e289840e9783 0x2f1623d8a2b0a5a 0x12825e3c0cb0949) (w 0xe42984bc98836 0x188a5e6c0351797 0x2f3e32e866104fe 0x2f462a3854d081d)) (q (w 0xb525e9c4250a65 0x157c2074bd5937a 0x2f6659a869297af 0xdf259ec6311679) (w 0x15dc0fd4bdb863a 0x1a8c1ab868697bb 0x16444fa4bdf8d36 0x2a1e54387f697c3))) (q (q (w 0xda25ccc6bb1731 0x14a2554c3af1552 0x17dc3514be38936 0x1a7c141862097cb) (w 0x9fc3514be78d36 0x1adc58c86b497d3 0x29de2648a769633 0x2fae26880bb0945)) (q (w 0x12825f6c0cb0951 0x2a1c5bd4bef899e 0x96a543c6bb0486 0x24fc56985ef04f2) (w 0x21444a78389150e 0x55429a854f1202 0x22ec551852902ce 0x5c56f83fb07ea)))) (q (q (q (w 0x1cca543c00d0026 0x23454347339406 0x2fbc4a382fb0952 0x2fac4158bed15be) (w 0x34009801707ea 0x1eb63d6837c9407 0x211e42888470031 0x280a543c2f107cd)) (q (w 0xf92501c3f707f2 0xc6c5f8c3e706a6 0x1d925f9c22d0462 0x2ca61fe80051652) (w 0x2caa5fac34d07c5 0x179a5fbc31f064e 0x2b762fc824315ba 0x2fe603f83cd03a5))) (q (q (w 0x16f256ec6b715b9 0x625fdc52d0a1a 0x9ec1d34225844a 0x103a5fec3e507c6) (w 0x17745ef4bff89b6 0x2b40fb4c018d36 0x30161498b989807 0x301e2e0847b0b79)) (q (w 0x179c1bf85f70d39 0x1d4c5b14c0986d6 0x302e08981f896c7 0xaf41f14c0d83ee) (w 0x16f2608c3e7181f 0xdb2609c5bf0886 0x2f5612186bb17aa 0x30564ae859f12d9)))))) (q (q (q (q (q (w 0x1f5260bc4c10b69 0x25441247d58f3e 0x120c07a4c1991c2 0xe4454a4c1b88f6) (w 0x307e1998378983b 0x16fa54aca95183a 0x277c3494c1d89ae 0x308633889df8d7a)) (q (w 0x14b2611c9e10b61 0x12043234c258a9e 0x18bc1d6866c8c8f 0x149c292851e984f) (w 0x30ae31986289853 0x30b601684410095 0x18343314c2f8502 0x15842ad840e9863))) (q (q (w 0xbc42fb86629867 0x2f5e2ac8bd6986b 0x191a5ffc4d517fd 0x30de331865d0582) (w 0x197c61cc643081d 0x274c2da4c3b95fe 0xf540cf81ea93a7 0x20640ff8840987b)) (q (w 0x3dc013804a987f 0x108c2994c4181f6 0x2e765ce82ee9887 0x311625380311581) (w 0x311e03680650949 0x1c2e35e870b03d9 0x1e72140c2810091 0x12f4327479d8faa)))) (q (q (q (w 0x6c40fb47d58bf6 0xda453787449893 0x29be50781ea8e8b 0x193a4e9c9d303d5) (w 0x6bc4364c4b8966 0x3136102820b111e 0x16c2627c4b10b69 0xc541f34c518a82)) (q (w 0x3156139825c98a7 0x1af262bc2051091 0x161c6114c59901e 0x1ffc400880e98b7) (w 0x1abc407c6bd0fff 0x1dbe3b783fc98bb 0x1ac262fc03f0319 0xf644704c618ffa))) (q (q (w 0x1af453f87ae98c7 0x1ebe47a85f90bca 0x17e42f289e50d29 0x319604681ee94ff) (w 0x16ba633c4ab0b65 0x1792405c80b13ba 0x1ad23d4c64f0f52 0x205a4eec6bd0ffe)) (q (w 0x1af41da8c698dca 0x28f651e83e698d7 0x31b64e889cb0c9d 0x1d8c3a54c6f8bf2) (w 0x14a401b852c8e97 0x129401984a098e3 0x109401784a898e7 0x1ffc3584c7597a6))))) (q (q (q (q (w 0xf041d847ff8d7a 0x31e61bf83e698ef 0x31ca63dc28307cd 0x1d2c1b64c7d899e) (w 0x31c4215852898ff 0x320e29a85289903 0x16ea642c54f17cd 0x27dc4e84c878a9e)) (q (w 0xde401a825c9913 0x81c4474c8b86ee 0x281650286bc991b 0xff43d187f90ec9) (w 0x323e2fc85e48ecb 0x208c42483191479 0x23bc4578207040a 0x324608b8378947b))) (q (q (w 0x18542f882750d45 0x325612885f09927 0x17d23b4c76907f9 0x1a6a4fdc5ef13f6) (w 0xcc0fc4c978c1a 0x315c4474c998a66 0x6458f814f18af 0x238a457c8e7115e)) (q (w 0x9e43104b1f87a2 0x327625585be9937 0x182a3b6c76d07f9 0x182e2f285eb04d2) (w 0x212264fc54f1901 0x14d42a0852d029e 0x202e40586bc9943 0x16d25d4cba907f9)))) (q (q (q (w 0xc644114ab19562 0x1af2652c2071947 0x17dc2f24c6998d2 0x32a664488f4994f) (w 0x23c23d7c7af11e1 0x2ec2764ca99952 0x32b663483b09957 0x16ca631cc63111d)) (q (w 0xedc1f04caf93c2 0x16fc28985c09963 0x32d62fb868e9967 0x179a65bc4230a51) (w 0x1940fc4cb98472 0x205265ec1f51977 0xe644704cbf812e 0x25c0f64cc1963e))) (q (q (w 0x331620884969987 0x28a2663c3990d3d 0x4445764a2984ee 0xcde10f83368223) (w 0x98212dc21b04b5 0x177434142618436 0x1a1e2ee86868d07 0xa7a2e5c2210b95)) (q (w 0x874150429f843a 0xa8e10e82a28543 0xce212fc21b04bd 0x176450f4339843e) (w 0x10ae1fa842a943f 0xcd2342c5dd0d09 0x8741524335843e 0x118e1fb8462854b)))))))) (q (q (q (q (q (q (q (w 0x187a4ffc3f713fd 0x1764310461f8bb2 0x18962ec86248c43 0x188a322c5db0c89) (w 0x87c57b46238bb2 0x2bde0608bb695db 0xa6a5a7c21d169d 0x86c516429b842a)) (q (w 0x274636289d0945b 0x1062303c5d10c0d 0xfbc22c441987da 0x115e1f7845688b3) (w 0x19fa304c5d10c11 0x85c198467f8baa 0xcbe10b832e8663 0x13ca320c5d30c81))) (q (q (w 0x85414c44f387e2 0x92610982488533 0x172220bc3ed082d 0x8642e345c98432) (w 0x2ede1cb88fc8b8f 0x13da51bc5a1146d 0x1b1c59744f7829e 0x22ce4598b88965f)) (q (w 0x289a509c6c91425 0xfd45194a278d8a 0x279e36289e69467 0x2af260bc6c9182d) (w 0x2a8c5e24abd87ba 0x2a5600a8a94978b 0x2aaa50ccac91431 0x2a8c5dd4aab87a2)))) (q (q (q (w 0xa5610a82949777 0x2efa4e9c5a113a5 0x1b5c0024bbf9546 0x1b6636c80048daf) (w 0x12367c6cf0009 0x1b5400246d38da6 0x1b563878222800b 0x88a387c7110445)) (q (w 0x1c5411147118e26 0x9c638f82708447 0xd22389c73d0691 0x1d9c1fe43498e7e) (w 0xff63b583fc8e2b 0x1af238fc8170d79 0x200438946bd9026 0x1bde3f886f68e27))) (q (q (w 0x1bba1a4c7f10691 0x1e7c37f46ef8fa6 0x1bc63b186f08dff 0x1c0237cc7630df1) (w 0x1d8c13847018ec6 0x1cf63fc87a284e3 0x1dda390c7f90e41 0x1fec367473f8ff6)) (q (w 0x1c3e3fd870e8d9f 0x1b4a38ac7fb0e29 0x1fa438846d38fd2 0x1d8e3f487688e23) (w 0xff2002c7c90009 0x1e4c37a43fd8f92 0x1bf63c986fc8deb 0x1db236bc7930dad))))) (q (q (q (q (w 0x1d8438e47678f26 0x1c9e3b087268e3b 0x6236cc7610db1 0x8a400c421b8436) (w 0x88611080188453 0x62108c2110031 0x87c00c421d843a 0x89e1138018843f)) (q (w 0x623b0c8c70031 0x232c00c4769911a 0x1db646b80188ed7 0x623bbc8d30031) (w 0x236c00c479390d6 0x1e8e46780188f3f 0x8da00cc8210031 0x4411b400b8016))) (q (q (w 0x5600a82368023 0x172211bc8bb046d 0xfcc2e345c987e6 0x17262e785c88b8f) (w 0x23222e3c5cf0b8d 0x175c2e547c99276 0x1f4e13c8a1e8b97 0x842110c3fb0441)) (q (w 0x24e43b042119172 0x8de49d82368ec3 0x1daa3b4c8970ed1 0x252c3b6476b927e) (w 0x1dde4a387768edb 0x1e7a3c9c8750f25 0x250c3d1479f929e 0x6641580188f47)))) (q (q (q (w 0x12823f4c3d31611 0x188c33147f18822 0x1fe659182c10456 0x59c47047fb979e) (w 0x14642de480187a2 0x44005821e9027 0x17fc30089ec902f 0x2408b87ac9043)) (q (w 0x2236502865290d7 0x1cea45cc1370a59 0x6640fb48bb8dae 0x198c1608b22918f) (w 0x1efc35e42c18cba 0x232647988f51856 0x6bc0fb805d03a9 0x233e1e683e49197))) (q (q (w 0x4ca469c5470b79 0x7540ec810d06b2 0x167460e48d783ea 0x24e63e686b091b7) (w 0x2b7a50fc6d90f15 0x44584c0150016 0xe841cd83111993 0x332e47783e307ca)) (q (w 0x23cc47a863313b9 0x33363068c3693bb 0x2232667c63311e9 0x164c2df488d8c66) (w 0x334e02d845699a3 0x23e266ac27306ed 0xf9266bc6bf0a9e 0x336e1788cd9876e)))))) (q (q (q (q (q (w 0x1eaa66ec3971091 0xdfc1f14cdf951a 0x338e1788c7899c3 0x200647188011591) (w 0x239c4778591081d 0x4dc2984ce58b7a 0x181415789ec99cf 0x194c3588a230c06)) (q (w 0x33a63e587fd0c9e 0x1a4a675c0310435 0x151c67247ef8fde 0x339647388ef081e) (w 0x1ed2676c66f0ccd 0x1a456f4cef8ece 0x33ce05981f899e3 0x17144e88b011855))) (q (q (w 0x13d46404b018ce2 0xf9c17880de99eb 0x2b7a0b9c37f02e6 0xf2c5844cf78226) (w 0xf9c1f18311062e 0x4dc0fc4b0991de 0x18fc31e89ec99f3 0xf9c178865499f7)) (q (w 0xc6a67ec37f0d1a 0x33fe1f383e3057a 0x1f2c3f58cfd0d29 0xf8a67ec7eb0d1e) (w 0x6dc56f4d01876e 0x28143274d038372 0x341e319864e9a0b 0x1a7a684c4ef0a59)))) (q (q (q (w 0xdc42964d0b8cde 0x343e2ac85bc9a1b 0x21aa688c3990d45 0x77c564486b823a) (w 0x345617883e49a27 0x197268bc0330a65 0x1dc420c4d198bee 0x33264778cc89a37)) (q (w 0x17c268ec0210831 0x202a68fc5f70472 0x9bc303480b8966 0x34864ef868f0c0f) (w 0x12ac25a8ca30cc1 0x348e0aa852c9947 0x1f1a692c2850329 0xc6433047c78db6))) (q (q (w 0x34a61898cc89a4f 0x125424987711a39 0x34ae29e85a90e2a 0x181432a826b0d21) (w 0x34be31986ae9a5b 0x17ba698c3b71995 0x96a699c41f0c1e 0x34de01a8d3582b6)) (q (w 0x17ba69cc31907c9 0x111432f4d3b883e 0x34742494d3d8cc2 0x10a450a4d1d892a) (w 0x34fe18c8662942b 0x1ecc40889c91a41 0x181c3494d218e2a 0x1c543d986078d1e))))) (q (q (q (q (w 0x194c15786b08f67 0x19a419e82230c7e 0x180c3b387a50b8e 0x19c46108d2d0d1e) (w 0x2a3440889c90fba 0x350635e87d118b2 0x33a41a182af078d 0xf1e3388c210d62)) (q (w 0x13ca6a1ca230531 0x351633486670216 0x426a3c1b515bd 0xc5c1888d498796) (w 0xdfc1f38b0907c6 0x23e447b88ef1842 0xf9a6a5c58710da 0x12d44118d4d8632))) (q (q (w 0x15422c4d4f86fe 0x1714249c4970926 0x1e1c6a78d450bc2 0x17fc3b18a970ef2) (w 0x23b461086710d1e 0x20444e487dd11ca 0x15fc2c18a0d0f06 0x12c42598d2111ea)) (q (w 0x15fc2c188e511da 0xf1c32945e18ce2 0x35043b186330eba 0x352c47a89d10c06) (w 0x23dc338868f0bc2 0x23b42c385830afe 0x275c47c88ad11ca 0x316454688111392)))) (q (q (q (w 0x315a1e3c6bd0fa2 0x1786457816502b2 0x2b7a1e3c3c711f5 0x34c4358475d89f2) (w 0x23cc2e28d2b0c4e 0x160c29b88e511da 0x22be2a088490ce2 0x171c3138ce911c5)) (q (w 0x1e942d488ad1a56 0x239447685830ece 0x23ca62bc53d0a6e 0x22bc47a8c570b8a) (w 0x1f7454687831a8a 0x204462c8a0d13ae 0x160c3388a970f0e 0x14dc29e88e511da))) (q (q (w 0xf1e47c83c711f6 0x18a2457c4110a61 0x23da62bc47108d2 0xc641f443c7878e) (w 0x277c359837f076e 0x23da674cc59151a 0x23ec6748d218ce2 0x29342d784b51046)) (q (w 0x23e440588f5141a 0x29042d84ce9878e 0x328c68e4d2b8d66 0x1dc43c38d450c4e) (w 0x18c431c8715152e 0x1f7454687830d5e 0x23cc4088c59141a 0x14f447288ed0bbe))))))) (q (q (q (q (q (q (w 0x189e47b86710a6e 0x171431c8ba91a89 0x1f7454686af11e6 0x189c478881118b2) (w 0x239447688f70ce2 0x33a41e385370a7a 0x42c50f462791f2 0x91c33386691a8a)) (q (w 0x17942f5804d0d16 0x56c2088adf11c2 0x3284296852918e2 0x14dc29a88ad11ca) (w 0x1b2a085c5411092 0x189c47d4a1f809a 0x2ea63388d2e8c4f 0x2a3447b88f311f6))) (q (q (w 0xf1c31388f518b2 0x4440c943c791f2 0x17d421f85f08327 0x328668c85e48c4f) (w 0x103a651c4290a61 0x295c0f54ce98842 0x5640a78ade94af 0x347608c83789a33)) (q (w 0xb02697cbff0b7d 0x18c43324d318892 0x65455f81969a83 0x234c6974abf87c6) (w 0x352e2a68a5291a7 0x353e201860f0581 0x19aa684c1371a11 0x239c4694d5189de)))) (q (q (q (w 0x164c1e388eb11de 0x352c1e388eb19ca 0x23ca6a5c3c711d6 0xf8c1db86b10c66) (w 0x16f429a8c2106fe 0x316454688f50ce2 0x23dc47c83c711d6 0x164c6a9cd4b11f6)) (q (w 0x35561e388eb19ca 0x13f43d385c70ccd 0x308467d86db0bf2 0xbc41bf8d2d0caa) (w 0x17041f283e30956 0x20444e487dd0ce2 0xf0c31f86bd0fa2 0x2394476859510da))) (q (q (w 0x35542a6842d115a 0x2ea435783c711d6 0x354c2be86b3076e 0x352c47a8c59151a) (w 0x23ec47b88f90ce2 0x16642cb840e8787 0x21241d28d4c878f 0x13f6106820b1046)) (q (w 0xa6a6a5c66f0d39 0x328a6a9c7110e46 0x83c4114d5582ca 0x7dc2f08849015a) (w 0x355e44781f5148a 0x15fc2c18cef0c11 0x16cc2da826d0872 0x1f44526864f0ca6))))) (q (q (q (q (w 0x7d2677c6bd141a 0xe641f04d598362 0x357635486289ab7 0x2f7c6afc5210af5) (w 0x1974160840908ee 0x35862e5860d0bde 0xf042d98a410d69 0x57c56f4d638b0e)) (q (w 0x7d40fb802f015a 0x359e25a88231acb 0xf0435a86311a4d 0x359c0d8886d0b0e) (w 0x12cc25a88f51046 0x316454688fb0956 0x15ec28888d69a4f 0x114402e88cb148a))) (q (q (w 0x2340178495019e 0x121c0fa81f71aca 0x161c436888f0362 0x1e045268d270b66) (w 0x23ac47186bd141a 0x355a522c8fb111e 0x35964368d278362 0x35a625988f509fa)) (q (w 0x2772693cd27111d 0x21b42c384fd0782 0x23ec52288e31a4e 0x96a27ec8eb0786) (w 0x27762f885ef0072 0xdf41bd834b066d 0x349e0b18259148b 0x23840b18bcb06f9)))) (q (q (q (w 0x23d25e5c31d0652 0x23bc25584b3199a 0x21b45e58c76999b 0x66468181b111c6) (w 0x308c6b385351797 0x316452d88fb0b66 0x223a63bca0d149a 0x2f2c6ab4d679ad2)) (q (w 0x31dc6b385af0a6a 0x31645068a5b149a 0x15f444783c311f6 0x13f647588f709fa) (w 0x7ec298808d1989 0x31de28589fe9797 0x197413d8d2909c9 0x155c4244cc58cbe))) (q (q (w 0x18642074d29840a 0x154c2a4840e9acf 0x35ae30985ee9ad3 0x328a69dc6131a75) (w 0x15742074d6d82d2 0xe941f3455d8aca 0x35c628c8bde9adf 0x26ce289847b1365)) (q (w 0x35ce202861917bd 0x1a8a6bac3a507c5 0x13d46864d77874a 0x2f7c35185f113ba) (w 0x35da649c60d1926 0x193c4248d0d8bee 0x275c67787cb040a 0x177c34488e511da)))))) (q (q (q (q (q (w 0x1d763ae85289af3 0x1a8c29885ed06f5 0x12cc6bc4d7b82b6 0x23ec4778c9311ea) (w 0x324c47a86330786 0x35f61e188fb11de 0x12ac6b081b31a8d 0x1e542c385b510da)) (q (w 0x23ec47789d71846 0x172c30685ef0852 0x212410283c311ce 0x35f429a83c30aae) (w 0x351e47988e70b96 0x1a2447288ed19dd 0x12cc1e185df11f6 0x33bc69483c299df))) (q (q (w 0x35f46a388f50c66 0x23ec47988e70b96 0x41c04e86ca99df 0x1ac26a3c81514de) (w 0x19a4318862b0752 0x1024340866f198a 0x23dc5ef869b0d46 0xea64778d7311f6)) (q (w 0x20545378491184d 0x2e8440887dd0b8a 0x287c54b449198b2 0xcb423284910bc2) (w 0x199c336840f0cee 0x14c427784f5026e 0x104420a84130a52 0x238c1d485f70bca)))) (q (q (q (w 0x23b447788e71ae6 0xf0c24388ad11ca 0x275c3fe85c511f6 0x2e8440887dd0e5a) (w 0x23ac67788f118b2 0x19a21d4c8f311ee 0x1b6c14c86790646 0x104e45688ed0e4e)) (q (w 0x1dbc2bf86770d5d 0x194c15485fd0826 0x114c3ea862b0c9e 0x2324259863308aa) (w 0x171447288ed11ea 0x1f744eb87fd0f96 0x23cc62c8ba11022 0x12246ae8d448827))) (q (q (w 0x1ed43c384538c16 0x12b42bf8767152e 0x17142da8c230962 0x1f7439689d70f2a) (w 0x34a462c8ba11022 0x104c32483a90a6a 0x23b447d8cef11e2 0x23dc1e1868911ca)) (q (w 0xea647984fd11d6 0x324c47a86331af1 0x172c1e188ef199a 0x124647d88f311ce) (w 0x105429881371a8d 0x12c42f28a970822 0x16cc33b85f708ca 0x199c3368bdf081e))))) (q (q (q (q (w 0x21b4277850d0402 0x1f746b983c71902 0x275c40887950e5a 0x124447885c50826) (w 0x239447688ef11ce 0x23dc1e18487115a 0x104e47d857d11e6 0x104c29a8d291845)) (q (w 0x23ac1d4857d0786 0x11145ef43a989fa 0x16f41d44413880a 0x23bc20985c0882b) (w 0xea420a859319ca 0x1c8414c44158786 0x1f7433342998daa 0x153c20a44919022))) (q (q (w 0x17a21d4c3c30752 0xd6c34343c38bee 0x13f61d186a2882b 0x182e202840919c9) (w 0x1c9e310822d0d0d 0x7aa50fc7dd1021 0xafc0ee4c27827e 0x33162598d069927)) (q (w 0xfa2666c4ef1901 0x281432a43e985e2 0x341e2be85bc99df 0x7da694c4510fe1) (w 0x35764478d478176 0x8141058d65111d 0x359621185ee9ac3 0x313405d85e103f1)))) (q (q (q (w 0x83c4478d571046 0x6c46a34c4d840a 0x2eb602d8bac9af3 0x308a6bec20f1091) (w 0x23a42ab8849189a 0x35fe29a88eb0752 0x104447885c50bc9 0x7d26c0c4a114d6)) (q (w 0x1a7a6c1c15f035a 0x27f42984d858d02 0x34dc2fa49fd884a 0x108c6b286150a62) (w 0x186c306825c9a6f 0x19b41a0867e9b0f 0x319c6c04d898cce 0x1e543968d6108b6))) (q (q (w 0x2044424840f0bee 0x34dc69d8d6513ae 0x32dc27a88f30b96 0x23a447b88ef11ce) (w 0x319e6bf88eb0752 0x102435782c1199d 0x23bc34d8bdf0cde 0x1d72667c8fb11e6)) (q (w 0x36042f284610822 0x333a3aec9fd0b8a 0x23dc479875d0bee 0x13419586d8999f) (w 0x17843b9866d11c2 0x14c420b84ef02b6 0x104421880250a52 0x22b447285e50bce))))))))) (q (q (q (q (q (q (q (q (w 0x35844248d0d1a6f 0x333a686c5b30b5e 0x1cb43ee8d0d0956 0x275c40887950ffa) (w 0xea447488f30b8a 0x23ac63388f111ee 0x33c42534c679afe 0x333e2118a6b13fa)) (q (w 0x14c2678c79d0ca5 0x32dc2118ccf022e 0x33861db8ce0999f 0x21222f0c5e10a61) (w 0x14d42a085311a32 0x21240038d349a1b 0x14d42a08d0d0a62 0x13d40b08c429a1b))) (q (q (w 0xc42078adf04b6 0x129c224845b08c2 0x23bc4738ccf14d6 0x23ea667c2790846) (w 0x1e644e4868f0ce2 0x343466784ab0b5e 0x35942fa85f704f2 0x319c47c88eb0846)) (q (w 0x23a447385cb11ee 0x19c43594d198752 0x273e4e785b09a6b 0x1c540128771082d) (w 0x12f425c86730bce 0x23d43d78ca90bf2 0x23c41d488e511da 0x14ca25cc8110e5a)))) (q (q (q (w 0x27342f047af89de 0x239c250845b08c2 0x17866b0884911de 0x32944478d031aad) (w 0x10942f285f70cc6 0x16bc25c85e10822 0x17141d488e91846 0x204439689d70f2a)) (q (w 0x1d7225cc8f911e2 0x42c27786670d16 0xea447484b90a6a 0x20443ee872d0b8a) (w 0x42e47b88f911e2 0x13bc4118d231919 0x1a2c47a866709a6 0x15044248d370bf2))) (q (q (w 0x12ac2d785b30a6a 0x17141d488e90216 0x1f7439689d70f2a 0x23dc47c88f11022) (w 0x1c543b8410b91e6 0x23ac68c810a8973 0x8fc2f3410b98ce 0xe641f1475d8c02)) (q (w 0x323623a8bc298cf 0x14b2652c08d0949 0x11dc32e4ca982c2 0x13143068a6b1a07) (w 0x2d862628b609a33 0x103c26586190581 0x355e2658bc89a6f 0xf923fcc4770ff1))))) (q (q (q (q (w 0x340c1604d61858a 0x1fe63fc8bce9a07 0x16d26bfc4510951 0x333c255864f0f3a) (w 0x108c6b285f50bee 0x18ac3ea8bac8f3b 0x1af44648ba10fa2 0x239447685c518b2)) (q (w 0x23cc47a86330752 0x12a43868c649193 0x193c2b981370fae 0x14d42d485290a62) (w 0x108c6b2879d0bee 0xea4474810b11d6 0x18b402a81ec8f3b 0x23c25d6c297034e))) (q (q (w 0x23d431988c90f3a 0x42c47985830afe 0x18346b2479d91d6 0x333e2fb82c098cb) (w 0x1294208845b0bca 0x127c2bd4d8b894e 0xeb43154d8d8a66 0x13bc333866d0d52)) (q (w 0x7b409b81991b1a 0x17146c5808d102a 0x16d42558c6511e2 0x2ccc396870d0f2a) (w 0x204438f89d71742 0x23cc471857d18b2 0x42c47d85cb0f3a 0x23a447b88e711d6)))) (q (q (q (w 0x115c3144d8f8752 0x18c43ba85c5175a 0x12ac32e8a970f66 0x1a3c2da85f7086e) (w 0x2e844e4870d0f2a 0x3164408871f13ae 0x363c47c86710c92 0x160c2bf88e511da)) (q (w 0x172c3ce88f311c6 0x239c475810b11f6 0x15ea3d9c3a911ee 0x131469b84f517c6) (w 0x29bc04681991b16 0x2eb6408872d102a 0x2f7c51985f71b01 0x14c427a8573084a))) (q (q (w 0x17145d681370a5a 0x319440888f10e5a 0x239c2e588f311de 0x2eb61d488e911ee) (w 0x35942fa86111a19 0x287c6a24be38846 0x1e1c5f188f10b8a 0x23e4338853d152e)) (q (w 0x23b43d98535175a 0x160c2bf857d11ca 0x1e7447983a911d2 0x239c475810b0b96) (w 0x1223cec8fb11ee 0x13e46c647b381ca 0x6c40fb8af702be 0x2c260608b08943f)))))) (q (q (q (q (q (w 0x287a5d6c2970c5d 0x223c1d488e90afa 0x23ec2c3886d0f3a 0x32da3cec8eb0216) (w 0x287e2118531022e 0x2f8e08d81131885 0x34362f7844913f5 0x35aa69bc7eb0d1d)) (q (w 0x9cc12d441d883a 0x360623e840e9ad7 0x35926c7c7871a89 0x275c3e5864f0bee) (w 0x23cc2d688f50c66 0x23ec3ce88e70b96 0xea447488eb0216 0x178621185e09b23))) (q (q (w 0xb0c51e8d5d0115 0x103c09781d503ae 0x239c2bd846108b6 0x3576626884911de) (w 0x23a447585e10f39 0x45c57b45e18752 0x6c40fb81f51aba 0x132c4118207111e)) (q (w 0x15f46c885e109a6 0x23ec2c3886d0f3a 0xea447488eb0216 0x223c1d08b088997) (w 0xf2c1e68a3d1992 0x312444745e19996 0x362c2698823040e 0x1714408872d0bc2)))) (q (q (q (w 0x23cc26588f11192 0x161c43685830afe 0x42c3ce8c4d1092 0x23dc1d488e911d6) (w 0x53c0c7410b91f6 0x178653b85be8997 0x74a3cec15d03e9 0x2f442e048c98796)) (q (w 0x29dc6688bd0947b 0xea4474810b0c16 0x14a2584c8e711de 0x29dc20d84a10ad2) (w 0x23bc1d488e90c16 0x42c2c98ce511ce 0x182c53b8b090b76 0xea447488e711de))) (q (q (w 0xc741bb410b8216 0x2c2636188fa8753 0x335c0854c4d91d6 0x42c6268ccb8b82) (w 0x335e2868c8099a3 0x16f2668ccd111f5 0x15643068cd799ae 0x23e447788e717fe)) (q (w 0x313466884db0d7e 0x42c47d86c111ea 0x1564409869a9abb 0x357408586bf11f2) (w 0x1b0447a8cd117fe 0x313447788e711f6 0x1b941d948138216 0x33463a5836a989b))))) (q (q (q (q (w 0x357620784810cb9 0x1b861b486e10bc9 0x332a584cb090215 0x23ec36088f5099e) (w 0x2c24475810b1026 0x108c62285f48217 0x2c2630685ee9027 0xf44470880106f1)) (q (w 0xaf4664834d11c6 0x1a641f383e304fe 0x9fc63d4ccb8216 0x31ee66584490c4a) (w 0x1a74665c5150d0d 0x13046788c169b23 0x364e1ad869c99e3 0xddc1bd815d066d))) (q (q (w 0x238c56483d111c2 0xf9c15e8cc904e6 0x34aa6cac10b1b26 0x36541f14d2b8b0e) (w 0x31ee0858cc118f6 0x3656470815303f1 0x208c0a98d7d19e1 0x9cc18a88e106f6)) (q (w 0x238c5648cc907a2 0xbc408586b90796 0x311c67b4d7d857a 0x129c0fb81f9084e) (w 0x23a4411888f0176 0x12cc260820111e2 0x194c2d885f90956 0x201c3e88a4d0ca2)))) (q (q (q (w 0x21b42c386b5100a 0xbc447986331afa 0x14d408586b907ce 0x23e447583e3076e) (w 0x344c085442791ea 0x23c46bc888e91e3 0x130443688e91046 0x2ea432985870966)) (q (w 0x1fb454682f10c66 0x19c434987f30fa2 0x23cc1bf810b0d72 0x23ce47b83e50a6a) (w 0x33241e8839511c1 0x33de1a983cd11c6 0x1fbe35c86710fdd 0x23da689c0bb03f1))) (q (q (w 0x33dc43685870fde 0x14d408588f3076e 0x31ec47c842706fe 0x109e47588fb11ea) (w 0x1fbe33e867b19f5 0x2ec479cd951091 0x23a4411838d070e 0x12cc25e84c119f6)) (q (w 0x23b432a86510d2a 0x9ac35c88ad11ca 0x9ae35c86050d2a 0x1ae4302838d0d29) (w 0x81466e88e098f7 0x2b240854cdd87b2 0x12f430186549af3 0x9ac3f74d7d8d72))))))) (q (q (q (q (q (q (w 0x23e433e867b1afa 0x1ad43378d790d3e 0x1f4454689c90d66 0x23b43cd87970f32) (w 0xbc435c88ad11ca 0x42c1f183b707ce 0x2ec10588f284d7 0x238c564886d07a2)) (q (w 0x208c18a8cc90796 0x16bc25984c111d2 0xaf435c826b0b62 0x9ae08583e307ce) (w 0x1a409985110af5 0x54c0178adf1196 0x6c447081f50f3a 0x238c56483d11892))) (q (q (w 0x15f42c3886d0796 0xd6c5f48cc8915b 0xf8c1f382bd0d3e 0x9f40728cfe91db) (w 0x21240aa819503f2 0x35e447688f90a82 0xf9c1f188ad04d6 0x23ac47d88f50216)) (q (w 0x330408540e5884e 0x2724690869284d7 0x109e08586b90f32 0xe44476cb1f11c1) (w 0x1304411830f1992 0x9ac47c84270b5e 0x42c35c83e504f6 0xb0c07b48f386fe)))) (q (q (q (w 0x23a41d080bb1992 0x12cc44788231092 0x3374106820b0956 0x23e421385b10b5e) (w 0xd4c67b886d1982 0x42c35c88f307ba 0x38c18d442786fe 0x6c462481d9057e)) (q (w 0xf9413d88f1111e 0x15f42c388ad10da 0x109e47a810b084e 0x1504424839711d9) (w 0x42c213826b11f2 0x39647588fb01ca 0x9ae01a81170435 0x29f2213c15f14f9))) (q (q (w 0x21b60328823835a 0x212a447c5510a61 0x1ac10e48ad82aa 0x244c2a088ac91db) (w 0x23c618482ec915b 0x2802479c3c10d69 0x2f4c21285310a16 0x180c3028cfa91eb)) (q (w 0x33de0b281f899bb 0x1b62411c1af1045 0x103a690c1a5034e 0x29f26bcc59d0b36) (w 0x35f648480150022 0x35ae01882e11ad5 0xbaa6bec00b1af9 0x151c53b4d95861a))))) (q (q (q (q (w 0x14cc0b284269b2f 0x366606184a8884f 0x2e765ce825f05dd 0x27d26cdc03905dd) (w 0x2d3c17749f58a26 0x9342f84d9d85da 0x368606584a69b3f 0x16fa6bec9091af9)) (q (w 0xe841f34da389a2 0xf8a6d3c3151b4b 0xc3c4674da98736 0x36b61e583e29b57) (w 0x3cc07b827d1859 0xf341e58d7c9b5f 0x1a544f285e89b63 0x76408781dc93cb))) (q (q (w 0xa142268c409b67 0x9e412f4db581f6 0x36e612682e69b6f 0x22a6ddc481179d) (w 0x36f60ea81d70586 0x1b326dfc2f10dbd 0xe846be46cd86fe 0xc2c3304dc18736)) (q (w 0x2a3c65281e89b87 0x2dfc35d83b10eb2 0x2e5411c82ee994b 0x371e5a782ec9b8b) (w 0x31d26e4c2ef1729 0x12a403288c30aee 0x372e5bf8be30846 0xf9a5edcbdb1711)))) (q (q (q (w 0x8344334dcd84fa 0x37461be8b889b9f 0xb64336824317b5 0x1f5c3e58a85101a) (w 0x2c045714dd38d76 0x14d46b488a913f6 0x2dfc228849b0a52 0x2bbc20784f5114a)) (q (w 0x172c4538b971156 0x31bc5714dd5912e 0x15ec4548b311b96 0x1adc29a89b31ad2) (w 0x31be255889715de 0x161c37383991711 0x44c46181b510ce 0x1a8c33785190af6))) (q (q (w 0x17dc2fc88a917ce 0x10445718aeb0f52 0x31bc294852d196e 0x229c3198dd518ea) (w 0x13d44558893172e 0x1334269840f114a 0x2bbc35b84ab098e 0x31be44d889716fe)) (q (w 0x37562bd81131185 0x2f9c25285190162 0x31c45bf8a6b15de 0x169c3d44dd78a5a) (w 0x1adc2e28b3113ce 0x229c2d3c8a90bf2 0x226c5cb8dd98c66 0x31bc5bf8a6b15c6)))))) (q (q (q (q (q (w 0x14a46eb8411114a 0x2bbc20788ab18de 0x1fc46ec4dd7912e 0x226c6eb8d69172e) (w 0x31bc5bf8a6b15c6 0x2bbc44b88ab114a 0x6cc1e088669baf 0x18cc14988c31732)) (q (w 0x31cc623889315d6 0x2b8c2bd8b970332 0x18aa6eccb7f14d6 0x18cc1498bb9162e) (w 0x224c5cb8aeb0782 0xf046024b178d6e 0x1fa45b48bb8980b 0x2c5c4334ddb8782))) (q (q (w 0x2e546ec857d078e 0x2bbc4558dd7138e 0x22945358ae3112e 0x2dfc5e48b7f18de) (w 0x2c42524bc998de 0x128a6ebcc6f16fe 0x18aa6ecc425016e 0x2a145d082d7167a)) (q (w 0xa4c2f287b10f56 0x224c5cb8aeb0bee 0x2b8c35d857b186e 0x1294046841114d6) (w 0x2cf65778b7f0942 0x1d5c31889ef1941 0x2e5c57587e9180a 0x6cc44988671943)))) (q (q (q (w 0x2e544558b3d0332 0x12842528411017a 0x29ac57184f91792 0x230a5e4cc6f16fe) (w 0x2dfc6ec8bc91bae 0x2dc2534bc998de 0xa4c6e44dd7884a 0x5843178db70512)) (q (w 0x15243d5852d1742 0x1fe41608d8b1126 0x106c571840f15d6 0x225c57784a70846) (w 0x13e45cb845b08a2 0x11846378dd71186 0x17d26e4cb7f1792 0x224c3fc8b270472))) (q (q (w 0x34c444b88a70b96 0x2f45ca808d172e 0x14a46b488a90712 0x116c5c78b85112e) (w 0x14cc0b08b8915de 0x230c27c8dc9093e 0x2f242308c6f1bae 0x8e416c4b2796fe)) (q (w 0x5840b488c29a63 0x2e546e38b9c9b93 0x17ac5c482390486 0x1ef4296872d1b92) (w 0x2bac2d38c2b0a92 0x230c20784f9114e 0x109420d849f15c6 0x225c57784110846))))) (q (q (q (q (w 0x118422d84511136 0x2294455863316fe 0x169e5e48b97164e 0x35a44548b01114d) (w 0x225c27c85290a6a 0x371c6eb88c29b8f 0x116c2288c6f15de 0x2f245cb8b7f08c2)) (q (w 0x169c4558b27114a 0x35a42e58d0c9b8f 0x2bbc6eb88c3143e 0x371c5714dd796fe) (w 0x118459385a71bae 0x2dfc6378bc908b6 0x31d46ea45a7912e 0xca459c4b2796fe))) (q (q (w 0x229c57588931662 0x4dc6e48b890712 0x2e146b488a90a66 0x225c5778529139a) (w 0x26cc032857a9793 0x31be23084a10952 0x225c5bf8aef1792 0x26cc5934bc98a52)) (q (w 0x116c2508c6f18eb 0x2bbc29485331792 0x2ee25e4c89716fe 0x16dc4528797151a) (w 0x2ee26e3c4ab098a 0x1212556c4c1155a 0x70c35a80730c62 0x1e843cb8701151a)))) (q (q (q (w 0xafc04440738d6e 0x1c42044c661090a 0x17943b1812504d2 0x26e43bc81c10bd6) (w 0x20243fe84570e02 0x2e6435a8297051e 0x12fc04486311632 0x11946e380730b6e)) (q (w 0x227444a888b090e 0x8342c38aad114a 0x1adc40e88670782 0xdf44dc8b4080e7) (w 0x1b9c3ad8b890ffa 0x161c0398d691662 0x224c4538aeb10ce 0x15ec0cc81190366))) (q (q (w 0x169c44d889715de 0x230c2088b971156 0x149429a8b7f084a 0x370c45240739792) (w 0x83444983c1155a 0x103c43380cd0902 0x2f1428983c7094a 0x14d429280730afa)) (q (w 0x226c44b8aef0d6e 0x2e5c45585a7103a 0x2dfc5e484250836 0x17dc1bf86e080e7) (w 0x19bc598869b0d3e 0x2bac44983290dce 0x15f41e38867114e 0x4dc6e48b271712)))))))) (q (q (q (q (q (q (q (w 0x2bbc35d80730a5a 0x106c20888ab112e 0x5aa039cb7f1792 0x2cc434f8399074a) (w 0x1eac546875b0cde 0x35c434d40899156 0x12ac4ed8b84824b 0x201c61b815b149a)) (q (w 0x1b9c3ad88a51712 0x4944548b310bf2 0x149404485e50bee 0x109420888ab0d6e) (w 0xf1c433820d0afa 0x225c5778b7f0836 0x229c2d3881d1136 0x2cf45ca46e195d6))) (q (q (w 0x129455680c3114a 0x1b842968bc50a6a 0x22ac35b88930782 0x15f4039800f172e) (w 0x106c1e38867041a 0x225c5778b7f1792 0x15c42d3881d1136 0x1b9e3378c288dc3)) (q (w 0x1ff40e0875b0242 0x1d643a88a330dfe 0x2e5458b87e9114a 0x2242f5823905de) (w 0x10442ef8aef0a4a 0xf044538b7f084a 0x169c40e820d1126 0x22644d88ab0b0e)))) (q (q (q (w 0x35a45468b310eb5 0x14d42db8dc70f2e 0x8342c380890a5a 0x2bac43384ab0782) (w 0x1ac0328893114e 0x15ec0cc81b5188e 0x1adc039800f0dc2 0x226c44b8b7f15de)) (q (w 0x2e5c45585a7103a 0x1b9c3ad40739792 0x1eac2968a8d021a 0x22943fc8d8b1ad2) (w 0x161c1e08b190c66 0x126c22888ab0bbe 0x106c22d840f093e 0xca43344089912e))) (q (q (w 0x219c0958dbc8b6f 0x15bc4498aeb0112 0x118420788c30af2 0x109420d807308b6) (w 0x225c5bf8aef1792 0x1ce5cb85a71136 0x2265ef872717cd 0x17e43338b1b0c9d)) (q (w 0x4ae35b88a91662 0x8e418e83291ba1 0x26e440685e70cda 0x1b8635b864f0f96) (w 0x1b9e33c867713d9 0x20343158667051e 0x32446147018f72 0xbec5ca87278186))))) (q (q (q (q (w 0x17ec38087cb0dbe 0x148c50086e10bfa 0x103c23280890a42 0x225c5bf8aef0d6e) (w 0x177c44e88951116 0x4ac44984f509f2 0x13045cb88ab0c66 0x229444d85a7103a)) (q (w 0x1cc27788a715d6 0x154c20984a08e03 0x18cc09587010836 0x2dfc57788a50982) (w 0x22ac2d3881d1136 0x2bac45384ef172e 0x1792095c0730ae6 0x2a143968a19186a))) (q (q (w 0x18aa380c7c10f7a 0x121414987010c62 0x230c061805d172a 0x12946398411011a) (w 0x355c20784c50942 0x15ac2b988930256 0x2e5c44b8b7f15de 0x1cc57584f509f2)) (q (w 0x4ae33786a080e7 0x1de2380ca851a61 0x18dc22b83410e22 0x199c336823d0c6a) (w 0x203416a862b0c5e 0x1f5c3e58a850f72 0x1d0c1b543418d76 0x1a8c337837f0cce)))) (q (q (q (w 0x34cc68647438d36 0x116c2e58d69081e 0x2284211889715de 0x1d6e27a8b7f00e6) (w 0x1f5e294826b0a61 0x2e243fb838919a1 0x2e1409b8dc90d1e 0x273462188a91662)) (q (w 0x1f5c29a875b1ad2 0x17bc2fa85f70472 0x1aec35b88a70b96 0x2284211889715de) (w 0x2dfc230845b00e6 0x230c27c857a8eb7 0x2bbc3eb80311366 0x108c2548a6b112e))) (q (q (w 0x22843ad8dcb16fe 0x172c2fa480780e6 0x108c44b880713b7 0x201e03988a116fe) (w 0x2284211889713b5 0x22924edcb7f00e6 0x103c3e58a2116f2 0xb6c2fb84450e52)) (q (w 0x2e5c2e582930bde 0x225c57786bb1126 0x23453585a7103a 0x201c0618b951136) (w 0x2284211875b0952 0x276c11c8b7f00e6 0x13d46378cb68b4f 0x228421188070b4e)))))) (q (q (q (q (q (w 0x2dfc577889700e6 0x17dc11c89d880e7 0x172c2d3c5ef0bea 0x15245c289730712) (w 0x4dc35d86b70a96 0x31bc6e48b890a6a 0x168449a8423196e 0x2dfc6218aef00e6)) (q (w 0x116c63a8a6a8e53 0x172c2f78449081e 0x310c65b8c6f0e52 0x24d45bf8aef0846) (w 0x1282394c0730b42 0x14a4637853318ea 0x2dfc03985a1126a 0xca448e475b95de))) (q (q (w 0x4dc35d8369100f 0x2e246b489730712 0x2e142998c6f1b92 0x2dfc3ad845b139a) (w 0x1cc2d0893515de 0x19c44ba49d98a52 0x1adc3a087eb0d26 0x276429a80730b42)) (q (w 0x2e246b489730712 0x2e142998c6f1b92 0x14a43ad845b139a 0x1cc2d0893512e2) (w 0x7a23a0caef16fe 0x272404a869302e6 0x1d5441786ef151e 0x12ac26987570eb2)))) (q (q (q (w 0x21e465081fd0fd2 0x1aec35b81990366 0x24744ba8b8516fe 0x1fe2377c0730b42) (w 0xaec175475b8936 0x2bd232ccb230cb2 0xbaa181c22b0606 0xc0c1518b9d152a)) (q (w 0x2e543fd849d0cb2 0x25bc3ad857b0dde 0x144c4b9867113ce 0x2bbc29685351ad2) (w 0x25c420d8411126a 0x2b8c5758b970812 0x109446184f70e52 0x16844ba8b7f0e82))) (q (q (w 0xe2459c465980e6 0x27bc65346ef8ce2 0xda433787470d36 0x19a23a3c6bb1672) (w 0x17dc33785e51686 0x1d1c1bf86a30d3e 0x2e2419486ef12e6 0x196409b85251b92)) (q (w 0x13dc5c28975123a 0x1d0421284111186 0x1cc2d0897116fe 0x13de3948ae315d6) (w 0x165c35983c110f1 0x196c17546598afa 0x9e464d825d0ddf 0x1940358c4706ee))))) (q (q (q (q (w 0xca45c486590af6 0x109435b8669063a 0x13dc230897512e2 0x16845778b7f0836) (w 0x1eac5468b3300e6 0x104457585f70bca 0x342c3948ae30e82 0x2e523a3c5490d46)) (q (w 0x1d6e144829305d6 0x67c2bd859710f1 0x1aac1d949d98332 0x1ec437286bb0c56) (w 0x1d6a4edc7ab1742 0x2e5406184a50cb6 0x17945f389db0526 0x11845718aef0bee))) (q (q (w 0xbaa3adc66f16fe 0x20145ca87d11b7e 0x1adc31986b1180a 0x37142f548058782) (w 0x1ff437289b90fd2 0xc4400849db9012 0x1ac4318865f04f6 0xf04402896f13b6)) (q (w 0x6d462388790956 0x1a042bd806500d6 0x1adc34d81250cde 0x1ca45718aeb0822) (w 0x1d1c4ec854912ea 0x16845bf874108c2 0x2e5c27b8aef00e6 0xd540bf8130824b)))) (q (q (q (w 0x19642bd851f036a 0x1d6c2f287ab151a 0x276409285f70d2e 0x2e5c20886b70e8e) (w 0x3c3948ae315d6 0x106c27b846112ea 0x1cc2d08b7f0e82 0x2e4a092c5490a5a)) (q (w 0x351414783230c02 0x20341d983b10bca 0x1ff41e086e51372 0x165c32c88791012) (w 0x23044b386bb0d6e 0x19c427d80730b42 0xa4c04a8b508263 0xbc43ba8b9508ae))) (q (q (w 0x8e432f8a9705de 0x17942f585f70bfe 0x259c4998b7f090e 0xbaa28fc0730b42) (w 0x1b943f48b950616 0x11c4318851f0f62 0x20bc4ed86b30d62 0xf04402896f09a6)) (q (w 0x6d462388790956 0x4c42bd806500d6 0x276409289730ce2 0x1342308975123a) (w 0x1adc5cb8aeb09ee 0x1d04208872915c6 0x1cc2d0897116fe 0xe644b9412589f6))))))) (q (q (q (q (q (w 0x17ac4dc87eb16f6 0xdf41bc823906fe 0x2ee2098c0730b42 0x15ec3a8857d0ffa) (w 0x1adc18e81190762 0x27042f244718d76 0x1d5c42a89ef0aae 0xca465283b1027e)) (q (w 0x230c23881311712 0x104435d84a50186 0x2bac5cb8971084a 0x14b429a872915c6) (w 0x7fc4ba891d0782 0x103c22d89c7105e 0x2bbc3a0841b024a 0x1cc2d08b7f126a))) (q (q (w 0x17f42fd86e68263 0x12ac24e87a9100a 0x2e64144828f0262 0x259c49986b70782) (w 0x11944b884111182 0x18cc48e8ae315d6 0x4942078b9712ea 0x24d457787410836)) (q (w 0x2dfc39480730b42 0x6d40d988c28263 0x116c21283c70af6 0x1d0420d8125081e) (w 0x1cc2d0893515de 0x337c358447196fe 0x25cc4e086710bca 0x2e5409885250112)))) (q (q (q (w 0x1adc4b78633180a 0x2bac5cb89710822 0xf040cf872915c6 0x25d448e847110f2) (w 0x2dfc3a0841b024a 0x4c603985a115de 0x37245c483291949 0x25ca27bc073026e)) (q (w 0x1f742ab86690ce2 0xec409f875510aa 0x168435d8329194a 0x4642bd451f80e6) (w 0x17dc11c8c3706fa 0x188a2ffc5e50bd6 0x92c1708a250d32 0xec418e837d06f2))) (q (q (w 0x2e242ff87b10dca 0x7fc27b852d0a3e 0x271c061882f1186 0x13142528ca1172a) (w 0x21e40cf83c10262 0x25d4575891d08e2 0x25c4092840f08b6 0x1d0420884250836)) (q (w 0x24d45bf8aef0d76 0x1ca457180730b42 0x179c166862a824b 0x1f444f787bf0ca2) (w 0x1ccc16c41318d6e 0xb2c4d686bb0d6e 0x11c40618b9488e3 0x116c25084c70956))))) (q (q (q (q (w 0x8e40188d691186 0x17bc2fa8d0d0bee 0x2dfc5778a01011a 0x13e403985a1126a) (w 0x1924092852109ea 0x2bbc3938a0088e3 0x1cc2d0893516fe 0x49429084f509f2)) (q (w 0x1b7c149834089ef 0x26b42558975123a 0x13423080b10942 0x259c5bf84870d6e) (w 0x14844b884ef1182 0x2bac5cb84f7172a 0x24d42e5847115c6 0xd0609280730b42))) (q (q (w 0x1adc4ba8dd30dbd 0x2e54291897109de 0x11c45718aeb172e 0x26b409289350b96) (w 0x11c603985a109ee 0x11c425585730941 0xd044618031016e 0x49429084f916fe)) (q (w 0x2dfc5778a01011a 0x13d403985a1126a 0x4921a0c1250a42 0x355c51844718ae6) (w 0x25bc23884f78942 0x2dfc57785210682 0x13d403985a1126a 0xa4c5054341824a)))) (q (w 0x25d448e851f8dbe 0x30c5ca89ad172e 0x12a4046802f1186 0x13e435d86b70a62) (w 0x131c2558341024a 0x16845bf84c512de 0x5ff80e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(48,792727552393306248),(57,123155906289694),(68,75264487744119319828267208),(114,1080987067548942382),(133,95663820357678),(136,116560246309013),(146,123159396466783),(149,1121523865061097589),(152,8620303888645783627377463232553007),(185,673463561990712115465021431822),(201,534854176828931903333271257224),(264,80273610948643),(269,873790146729820294),(270,873792345753075846),(271,873796743799586950),(272,124804368777350),(273,14905419600110310195234),(274,873791246241448070),(275,873793445264703622),(276,873797843311214726),(283,107214464712872),(292,10847144907794660253702),(301,819750800968704134),(302,1035923583082487942),(303,1035927981128999046),(304,1035927981531652230),(309,950366185211486346),(312,130870057148278909912268808),(320,900821639964467334),(330,2170465435547780508135207559380998),(332,2028384577127457100133599765872650),(333,10994736874783114616842),(335,95669055742090),(336,11678351531),(337,11544125578),(338,11678343306),(352,132506722107596),(385,74962293209726508034547885),(407,11289920813158069854226),(408,11289920815357093109778),(410,12215287987),(411,12081062034),(412,12215279762),(416,123159866228831),(420,127243722429311588778786836),(468,101167352037427),(481,1612416766616059942),(483,1026942224498704541),(500,12617973809),(510,14794739153262386675778),(521,1121521666038046921),(522,16443408573),(523,1468216364308684806),(524,1468229558448218118),(526,1121523315976560841),(531,7748524323750460604470),(533,1035941177416278150),(549,8006823787225169404044),(553,1247046469598402444111371694857565554346160134192789567779444947017800),(555,1486230763086635018),(556,1486246156249423882),(561,113263389532298),(568,123158926704735),(584,38689906390261073732845630),(585,827043686533885356516693344326),(604,12064621030353373036610),(613,972861642084868232),(633,185823102918674),(635,72846193301955953345216706),(638,136904768684201),(655,21270183513565901021192847237761589262),(674,297135835857880420980431011864),(686,9187505488733100589209),(710,247617025508219547944967749660),(723,38386042693122816755359914631568482326),(731,13651113095330338922551),(739,194620672491619),(740,194621209362531),(741,1859778),(752,8412728728488221728962),(767,67707557560791031950327903),(771,7627077366491404415415201427030088),(772,13282196222757367775272),(773,123709353738286),(783,1117024664621465768),(784,1080992019110232232),(785,1117020816129196200),(786,1117024664621220008),(787,127008761258150),(800,13429788193594314162220),(802,16108069036),(803,130307430523052),(831,13724936103172250435636),(833,16645005524),(834,16645005492),(835,16443408564),(862,233105055793214),(869,14351864145614343323654),(870,14057252220474607173720),(871,14499438098204019736582),(872,10671571097),(873,14647012050793696149510),(874,14315123789751604543522),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,2332742054721694262400277683683342),(879,111225898334040836727767088),(880,20462784885691854871261966920465438891250589237307),(881,10588710347877613092878),(882,3547451),(887,8892380097151891751054),(888,3547409),(890,3318039),(891,3449113),(892,3547417),(894,3318043),(895,3514653),(896,15975632503058324643854),(897,3023135),(901,38689094494794762149904398),(902,3547423),(903,14499591230488700059682),(904,14647165183078376472610),(905,126034796609696959604080660),(906,14499591248083033849922),(907,96217939001483),(910,3350823),(911,237503102304318),(912,3186987),(918,3449191),(919,166584602312766),(920,98967925784622),(926,3187043),(927,3219787),(929,41376927422658410936198717563786805270),(930,38689094494807957900247062),(933,3547447),(936,3383611),(937,2580783),(942,13208413748962376736809),(944,80273610948709),(945,14647165200672710262850),(946,13097638698481107927106),(947,14942313105852063088706),(948,711649014735487006),(949,1035908187906162790),(950,80273610948722),(951,15052993570294320398402),(955,1080944184179867760),(958,3383631),(960,3481935),(961,3514703),(963,3187027),(966,10671562894),(967,1044962122311065775),(969,702641815480746012),(974,100615985512595),(975,1116972981198831736),(977,80273610948714),(980,316946806196426614562297086022),(982,8486326530506415587462),(983,13288783955),(985,7379494858986439647366),(988,3383659),(989,127007486197902),(991,3481963),(995,13466573562360965169186),(996,125903880405126),(998,3121521),(1000,3481969),(1001,136355079839911),(1002,111225898279994892151955529),(1003,972886384183664778),(1004,103916265373852),(1005,3039535),(1006,3449203),(1012,94905289007684416478355482),(1015,20771641895413477735266988153133924386),(1016,114363102478407),(1020,74962293182703809416749256),(1021,74962293182703809416757448),(1023,38690238436163497690120252),(1024,95667645571118),(1027,1008869544892489779),(1029,316946805790553202896428195902),(1030,3383667),(1031,209465555796030),(1032,230906032537662),(1033,69823804947928685181386896),(1034,38689094494794762149871630),(1035,68915929865480813025755282),(1040,20106703344301110340738612848971055138),(1041,6715331001493094449206),(1059,684627416971264024),(1077,1035943925054292115),(1078,55011991564231430332530742),(1094,316950433158366405036788400176),(1095,123708346933398),(1110,74960116147105199498666038),(1111,14496743495),(1113,8264961080428006727734),(1115,80273610948666),(1116,14497234967),(1117,11326598117525976858630),(1119,927821796849270862),(1121,8264852994036614611039),(1123,10671472667),(1124,815237854552817804),(1125,990879339733221515),(1127,11812577437),(1129,1085492869623152834),(1131,66498742214450520209424524),(1133,123708816728209),(1135,98967590600828),(1142,873792346357121158),(1144,96218408689806),(1145,114852675792881974466011165),(1146,8412647649397116616839),(1180,13614273655877214765116),(1238,8264925050529462878257),(1239,196819561537603),(1240,196819561537571),(1241,1026942225639678146),(1242,113813011112078),(1243,91276186993368266130579473),(1244,3383655),(1245,3383583),(1246,2548015),(1247,2941231),(1248,9150621011627119288416),(1249,9150621011629736509529),(1250,9150666047626010296409),(1251,932357836364963985),(1252,3449209),(1253,3088753),(1254,1026940025743884441),(1255,113945981302062516437450784),(1256,13872496542763753201752),(1257,2596388616234354967852985130106902),(1258,106691171848117653227094030),(1259,227057741840446),(1262,8560329705972183711912),(1263,38690090862203211029659704),(1264,194072393007166),(1265,38689205319405182097276960),(1266,316949223900487379383126261798),(1267,36574286196931022469922886),(1268,8855473062466563088465),(1269,8855148803293056737310),(1270,2028448957264014187371642338213922),(1271,3481959),(1272,1914086473058533414),(1273,1697913690944749606),(1274,8412728729038313029826),(1275,207266532540478),(1276,100617260548153),(1277,74962256293719262832951494),(1278,118761216139399),(1279,1026940026280878283),(1280,68916778559838786648817806),(1281,1013423728699367519),(1282,202868486029374),(1283,8412670175645416308881),(1284,91277699689437103546294314),(1286,235304079048766),(1287,157788509290558),(1288,2482463),(1289,106389641527148872540037137),(1290,127008089776263),(1291,91277847263391892245962766),(1292,91280319559469721832374286),(1293,932354533937168400),(1294,100615985512590),(1295,127008090218643),(1297,14020088512500382261301),(1298,132506722082992),(1299,13577348635934796931113),(1300,109962371203209),(1301,14027399318),(1302,905332938186752167),(1303,309521583996834513706558095408),(1306,91579599102934788543299598),(1307,10551974489564368805902),(1308,1085497268139466959),(1309,136904768422041),(1310,1026944424058912962),(1311,123709018415257),(1312,3121505),(1313,132506252411087),(1314,100616455241874),(1315,113811198828698),(1316,6715330993791345016878),(1317,55011991514685236757053486),(1318,3514721),(1319,125909182128248),(1320,16174743721),(1321,132506252411081),(1322,3449143),(1323,21269615559050743809752956564605714454),(1324,86865646903326),(1325,3416379),(1326,2580767),(1327,80273610948732),(1328,1008886590141939808),(1329,716158662817660986),(1330,103915929870492),(1331,12349505692),(1332,8412728729037776216258),(1333,127007553347786),(1334,15101296793),(1335,38689094494794762149904406),(1336,1040432131049119914),(1337,3481903),(1338,11437814525719537303574),(1339,8412728724089973891266),(1340,64080595611984007657504902),(1341,10588710352276196474902),(1342,819735405792378934),(1343,316949224232528778208664404024),(1344,38689094494803559316766734),(1345,824246153252077704),(1346,3547439),(1347,1507377),(1348,792729753295634571),(1349,12617900205),(1350,3416445),(1351,3514655),(1352,136905573728409),(1353,113810125045899),(1354,8412539553661888675987),(1355,14315123807345938333762),(1356,932341891634380959),(1357,87421510426771),(1358,13023680565607273906190),(1359,14496743571),(1360,824241204979908742),(1361,1597590),(1362,932341340804694166),(1363,132503769120943),(1364,153522700935649406041897386006),(1365,18136064257745605194104854),(1367,10671538323),(1368,2596388618048038926270742678208526),(1369,127007553347726),(1370,136354475286653),(1371,1085494517078286505),(1372,136904298651801),(1373,16174776493),(1374,8523422686684984516783),(1375,995414277253963912),(1376,62871780463815627174445190),(1377,68917073707744516361486534),(1378,851281496925184166),(1379,1013410532143865992),(1380,11678236735),(1381,10603716655),(1382,954867036932235413),(1383,927837191353917486),(1384,1040432130981970062),(1385,15503745190),(1386,8892344067255361183910),(1387,13208413754460270542886),(1388,41210936217137443824796279840960725022),(1389,1117005967889727583),(1390,2454451367624186462040841685172271),(1391,783706608773414958),(1392,121508115734677),(1393,1035951070201561183),(1394,711631969956159518),(1395,86868331618334),(1396,1008869545362612320),(1397,1008893184862609503),(1398,16443138194),(1399,125909115060319),(1400,923324245609709708),(1401,232747236229651964539936358414),(1402,74962293209726508034556072),(1403,932332543839166510),(1404,100617059377294),(1405,1035914786183626779),(1406,16711983288),(1407,132505715417264),(1408,309521584070648513799190675530),(1409,316949224232533276310196650032),(1410,2535600816102068336287974356025400),(1411,1040445877024571527),(1412,1121528813870399686),(1413,1116994424628682904),(1414,37221913377809567285519144020150140942),(1415,132506721845357),(1416,1085469226834428073),(1417,14497112214),(1418,1035951073422786655),(1421,3039601),(1422,15200693644016407478328),(1423,95661739925550),(1424,113812742193233),(1425,15906472108),(1426,3121529),(1428,2028448957264014187361744988487686),(1429,2028404384168011861222355525255174),(1430,644057631560024080),(1431,13872496542762679066649),(1432,1116979576859156510),(1433,3416435),(1434,3088755),(1435,1697920838911410226),(1437,2596448045819016551326959614181398),(1439,91277847263391892178780174),(1442,55617118538808251510825103),(1443,977373487780929670),(1444,1630414672786972770),(1445,13651153631026661179442),(1446,8264857502584044306528),(1447,11879669898),(1449,828761299295240348),(1450,8892159404827030659228),(1451,132503500562588),(1452,1116988373153439787),(1453,123159127670879),(1454,1008919578443243574),(1455,123159127752799),(1456,8892357580805304344770),(1457,91580374014819517065412634),(1458,91277699838055891182370830),(1459,13208332681418425950255),(1460,3121467),(1461,113810125013127),(1462,14020592919508079771708),(1463,8264857500385557954656),(1464,1008893738108510304),(1465,72846488503903778604712080),(1466,13023977843318680387640),(1467,111225898279992692725637137),(1469,113643491664804369251631160),(1470,1666466560019808306),(1471,123159128031327),(1472,111225898279992692725645329),(1473,11621728020403931463718),(1475,11142477469355365228586),(1477,11476918411),(1478,123159128334431),(1479,8412661165696778182803),(1480,797233351916126238),(1482,1008901984646586414),(1483,123155906379871),(1485,103915594293390),(1486,8486322025257252274310),(1487,94904919870141509616984090),(1488,3416427),(1489,8265069166818728394847),(1490,761188061149233288),(1491,15975159623998677336106),(1492,940873120095347694268727517276),(1493,30226244917210667918311442),(1494,13355924648406880313355),(1495,927808051544481870),(1496,8412728729038245978306),(1497,1026944424595808450),(1498,1085491220020134095),(1499,101715093700662),(1500,114852675792884724251983932),(1501,8412728722990328021142),(1502,123708951306390),(1503,8412728721340859244694),(1504,14094229639),(1505,8412710712439907877058),(1507,936862535503962271),(1509,827009234103651465859982557263),(1510,14496882823),(1511,74962293209726508034818248),(1512,1026944424662892738),(1513,115462613680263),(1514,255044362110371238552971591702),(1515,9187505493132019597506),(1516,13688060629973029552184),(1517,67705970929102916227088435),(1518,116009148268686),(1519,1121523865866666196),(1520,1026944424931295426),(1521,127007485812883),(1522,136903694680169),(1523,75264635363109006095352008),(1524,1121515066820534441),(1525,8301967189356127182993),(1526,932356186829086879),(1527,1085491219147604166),(1528,1482928),(1529,131953543463056),(1530,12349513907),(1531,16616688732438838669006218255830958086),(1532,779209057533853835),(1533,123709555384470),(1534,1116996073896181912),(1535,8892357587952331268290),(1536,136904768684244),(1537,87421510361227),(1539,15101264077),(1540,59489240974920005169863324911066726422),(1541,87421577486478),(1542,10671513742),(1543,12349481133),(1544,1507501),(1545,15101296841),(1546,123159127605343),(1547,106389641527148872540094481),(1548,6715398548333900587023),(1549,8154384215269987958920),(1550,123709823754385),(1551,828762948898046099),(1552,316950433453550339013697060920),(1553,38689205319407381657403424),(1554,136904298872982),(1555,708130114515642441741661061145),(1556,9003002016999626956948),(1557,13356005721448725102666),(1558,109412682498185),(1559,109413823348873),(1560,1121528813870252208),(1561,8412728726838417309849),(1563,1085495068847743184),(1564,72846525415409622799892653),(1565,596757225045783636285458874541),(1566,86441664356061815668711446),(1567,5756068777307792465944),(1568,62871522110316104501043340),(1569,127007687565462),(1570,62871780463815627778539664),(1571,114363102093451),(1572,10671595662),(1573,111225898279994892219064399),(1574,15975159623998677270554),(1575,871548476862227118711013711904),(1576,871548477747684348347361263641),(1577,12349415569),(1578,1035925232752582790),(1579,1630361895557636173),(1580,228707009282110),(1581,316950432568012044583183843357),(1582,38690238436163497690366014),(1583,6789090952341408063623),(1584,15200693646216236204092),(1585,819750800296763438),(1586,1121528813870399695),(1587,16711647415),(1588,173181672079422),(1589,38689094494809606832078874),(1590,2596448045819939095722619451408464),(1592,14497235079),(1593,114363102478471),(1595,1026940026213769419),(1596,1441849),(1597,113643491664796120766554137),(1598,1085491219147604103),(1599,15975159621249294188566),(1600,8486475166888452751554),(1601,14094483545),(1602,75264635363109006095425736),(1603,136904298954960),(1604,316949224343254281396377288766),(1605,8486331036855090659496),(1606,8412710712439840768194),(1607,13208413754460270772294),(1608,950360688727310483),(1609,8117414166480538542228),(1610,1044962122311065769),(1611,1121530463808970968),(1612,115459392454791),(1613,8855486620552901755047),(1614,15101296721),(1615,75264118786709951224545474),(1617,127008089751687),(1620,118761350160531),(1621,594278926414552331282430550159),(1622,38689094494810157191938074),(1623,38689205319407381120532512),(1624,12349472829),(1625,15101239504),(1626,13873000952519625441368),(1627,127008090243279),(1628,1612380482799722594),(1629,87421577511051),(1630,10671538315),(1631,316941062728683098577054122001),(1632,1121498023718281262),(1633,708130115142863265445177409553),(1634,911162559152462534475478999119),(1635,136905573990583),(1636,810743601982406702),(1637,16443449524),(1638,8486475164689026793555),(1639,132505111461993),(1641,1486230763086635051),(1642,828762948696940713),(1643,69521536635568978170282178),(1644,1441853),(1645,499761),(1646,20771641885508748347590385332159676450),(1648,499769),(1649,466993),(1650,1013422079767593006),(1651,14497136663),(1652,8412670172896100368519),(1653,873790146729861258),(1654,1666466560019808338),(1655,38689795660254835611516976),(1656,2596428236360868531539409442701329),(1657,87421241925767),(1658,8486475168537720193218),(1659,10671472775),(1660,10671472663),(1661,20771479616325677961960456857401491490),(1662,124524082331787358938792016),(1663,1080965077316993168),(1664,1507389),(1665,132506722107595),(1666,38689795678274732618809406),(1667,15101263965),(1668,14496194583),(1670,74962256293719262833090758),(1671,136904298954965),(1672,136904768684215),(1673,113810125013137),(1674,1540145),(1675,115458788417671),(1676,1121528813870244045),(1677,1765467133854670854),(1678,828762947153215635),(1679,127008760471591),(1680,123615100291544634567647238),(1681,118761349963929),(1682,8597155617034575487126),(1683,1040432129908031623),(1684,114363101438023),(1685,2596457949339663019895266176401437),(1686,931042135440921994812029796393),(1687,8892357587952868163778),(1689,132506655146185),(1690,114852675792889122835365948),(1691,15200693644017212915800),(1692,16174776465),(1693,136904701657289),(1694,132506990485680),(1695,132506722107537),(1696,1085495067505197165),(1697,63144374267366975972841018894749884426),(1698,13652112894998512156756),(1699,113810125045905),(1700,8412566572510404124811),(1701,136904768422005),(1702,16174743697),(1703,132506654998729),(1704,1666447868389384242),(1705,2150183021712667094620374800023562),(1706,127008089825415),(1707,132505044336841),(1708,10671595670),(1709,136901815623856),(1710,596757225045801650684908077250),(1711,990911228590743706),(1712,15906242733),(1713,2596457946921811380661609713369117),(1714,127558852821199),(1715,75264524651118265860980930),(1716,1121521666105114818),(1717,100067437764751),(1718,127008090022023),(1719,16711549081),(1721,1121528813668991177),(1722,16711647385),(1723,136904768684185),(1724,8412728729037172129949),(1725,9187518998980884619417),(1726,819754099772031030),(1727,113812742193227),(1728,8744783628215627874498),(1729,10671595667),(1730,1121515068766748853),(1731,9187564044322335940742),(1732,921139219441970303187357958226),(1733,108207753123015370616922210),(1734,8117513262163739984015),(1735,14353233284987550974036),(1736,1121523865128206516),(1737,1121523863249158325),(1738,1085463728873414798),(1739,8412728726838752960706),(1740,932356186829086859),(1741,896312544523829383),(1742,96218408665226),(1743,1044962122311000233),(1744,936862535235526815),(1745,123709823770769),(1746,11812544665),(1747,11342651537),(1748,12617949337),(1749,11611119761),(1750,12349513885),(1751,7674741834561635860620),(1752,851280396406726710),(1753,990895282651816076),(1754,8597119583838369095820),(1755,1049465169229701254),(1756,1040428282691272873),(1757,614091105752709613889171071176),(1758,66498447057536491931697290),(1760,833265998165647414),(1766,12349415561),(1767,5829873742162616893457),(1773,2596457948433337581042625440620570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2260842,get4 s2260842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2260842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24744e086330dc1 0x13bc577808912ea 0x25bc092897109ea 0x2bac57180730b42) (w 0x108c2938ae3172e 0x2dfc25584c50bfe 0x49427a840f0682 0x1cc2d0893515de)) (q (w 0x19b411c8bda8bff 0x2a143ee82db16ca 0xa4c31587c10f7a 0x2e5c5758631123a) (w 0x30c02e8b95090a 0x230c2938ae3011a 0x27f42508a6b094a 0x2bbc35d840f0bfe))) (q (q (w 0x13e4277893516fe 0x1684092897109ea 0x2c322ffc34100e6 0x24744e086330526) (w 0x172c5ef8d6512ea 0x230c0618b95172e 0x2340178445099a 0x14c425484a112de)) (q (w 0x2bbc2ff841b1aae 0x1cc2d0893516fe 0xd0409284f509f2 0x1ce092856b08e2) (w 0x2e8c092c15f155d 0x1cc05f80c50196 0x2e8c5e08d9c8683 0xd040398c0d0372)))) (q (q (q (w 0xf045af44718aee 0x24d44b483c710f2 0x1cc23881f6899b 0x45410f43418682) (w 0x17fe0dc81f688e3 0xa8a300c16500e5 0x36745ce825f0456 0x367232ccb9d00d6)) (q (w 0x14c234bc2ef00d6 0x2fb4370c4a718ee 0x1ac2373c42517a6 0x6bc0fb47278c76) (w 0x5940dc8ba28e53 0x1cc60681f903ee 0x14b421e842a8e67 0x1d1e27c87418a66))) (q (q (w 0x2e8a3adc2ab1655 0x1dd603981b9036e 0x3672231c4630af5 0x9541bd47ab84a6) (w 0x1cc52383408f63 0x87410d82ee8f7b 0xfd41fb8bec8f83 0x2f4c2ba8bec900b)) (q (w 0x6dc3e08601084a 0x201406587bd0372 0x1b9a1a0c0730682 0x96a2bac0cb02ca) (w 0x96e2f785f504f2 0x25b2300c7530765 0x6e45a646e78526 0x1b9e373891c8ea7))))) (q (q (q (q (w 0x15ea3decb830761 0x149c20f83af099a 0x25ac395825b14b6 0x23ac35d8bd505ae) (w 0x2d740b281370682 0x2aa2266c07302ce 0xf941f383b706fe 0x1b9c2e584cd05e2)) (q (w 0x1a45ad8807123a 0x5940af8b5d1746 0x1aec0fa813702ce 0x2341a088eb126a) (w 0xb5a266c0730e66 0x14ca403c6bb16c6 0x1dd40f980330aee 0x1cc39984cd03e7))) (q (q (w 0x7e45b881f6899b 0x338c1b4477580e6 0x1d545398a5505ae 0x230e1e083af0eae) (w 0x29843a9815f03e9 0x1dd406380c10ea7 0xdb2266c073099a 0x1aec1218b65137a)) (q (w 0x26f619488b68eeb 0x1ca4ecc15f108d 0x108c2fa49db82ce 0x2aac1e08a5e93fb) (w 0x6643c988b70652 0x103a505c1f71892 0x108c12d4a21883e 0xca43ba876b1463)))) (q (q (q (w 0xd0409b89db1166 0xa4c3b68221011a 0x30445b8af70f46 0x28ce0398125018e) (w 0x22cc40383cf1a29 0x6640d882270452 0x28cc0fa8aa31542 0x22dc3d1876d0526)) (q (w 0x49457b80c1018e 0x1ca403c08d00e6 0x21da0f9c80703e6 0x107c2bd83c71186) (w 0x1dd458a825b0a4e 0x22fc45980690652 0x7d409b802f13b6 0x2d7c2e5829303e6))) (q (q (w 0x23a448d8c1516b6 0x2344038959171a 0x13342cf83410d76 0x1daa0f9c073024a) (w 0x1db42118a0b0486 0x59456f84a914fa 0x6e42bc813702ce 0x7cc39981f703f2)) (q (w 0x1ce1a08073024a 0x8b413a833706f1 0x2caa0f9ca4504ba 0x199a1a0c245047a) (w 0x161c6ed44cd8b8a 0x1cce17d88268af3 0x2223bac5491401 0x24e432848078836)))))) (q (q (q (q (q (w 0x1a8c34f85f70cde 0x230e57e89889167 0x12e61f684b9082d 0x129420d847b09d9) (w 0x2ccc33548e98952 0x282e17d8adc93b7 0xd9a519ca8505a9 0x35944bc4aa98652)) (q (w 0x310a555c5d70bb2 0x1b8621187bb0dc2 0x2ab628585211401 0x2b76224843f0a61) (w 0x2912571c2430b8d 0x22ba575c1f30062 0xcc2fa48af8a6a 0x13044d04aef8062))) (q (q (w 0xfa61f482d895ef 0xb541d782390751 0x11c21d4ca850dca 0x2c361bd837702c6) (w 0x25aa58acb250d61 0x18342f84b178486 0xbc411c82d49633 0x8ac1398b52964b)) (q (w 0xddc0b1825d045a 0xeec1d74b2786f2 0x29da59cc3d1063e 0x31c5834b3d8b36) (w 0x2d0e31986b09683 0x2caa5a6cdaf17d5 0x19a203ac07500ee 0x29c40e40778b8a)))) (q (q (q (w 0x2544164b2b8132 0x42a595cb2b1132 0x153c0394b51959e 0x2d7625b865496b7) (w 0x22425afc72f05b5 0x20525b1c3db07ae 0x90c5404b65814e 0x2c5e58b890496e3)) (q (w 0x246c44c819f10ed 0x22940cf888296f3 0x67c43c4b7f924e 0x2e162c385b09707) (w 0x12525c4c6c10c9d 0x1b246254b8d8966 0x110c22286a09727 0x2e565d3871e8d43))) (q (q (w 0x1db25cbc3091075 0x2e664c280110016 0x2e8e18283010015 0x2f161828301102d) (w 0x2f261ec83d5176d 0xb9a5eac9210029 0x8dc008800b043a 0x2f6e008800b0436)) (q (w 0x2484008800b116d 0x2f6e11b8bda980b 0xf445eacbd51809 0xf4445b4c159afa) (w 0x54405f8a4b186b 0x312e16581f503ee 0x544637c0c503f1 0x30d661a8a7c98eb))))) (q (q (q (q (w 0x312c63a8c778372 0x296652c88909897 0x312c650c1b71535 0xe5c5e48a591897) (w 0x2c7e1eb8b1e9793 0x2c7c5db83d311c1 0x1f825dbcbc9072e 0x19467547e1949a)) (q (w 0x23f25e4c2eb05ce 0x318a652c3d907aa 0x329452c4b6396c6 0x2f6e00a8bda98c7) (w 0x227c00580110ed1 0x1a42653c89f002a 0x2c543484b37966e 0x18cc2fc8b158d72))) (q (q (w 0x198c23e8b2299a3 0x13e42954cdf8cbe 0x273e4e786928a57 0x33ae1be81190f39) (w 0x342e13d827505cd 0x257a021c043031d 0x7e268ac4b50982 0x6dc5504d3182ce)) (q (w 0x15044204d7182ce 0x32ec6b84daf910e 0x2b743114cbb82ce 0x36fe5ff86629ae3) (w 0x1aec35c84b51561 0x59c65d81f49563 0x32ec0048a449977 0xc40fc4dc382ce)))) (q (q (q (w 0x370e65d81671b86 0x370c6378cbd1869 0x31405f8c349b8b 0x30141e88d7c9b8f) (w 0x30d40b28dc4980b 0x301418082e5053a 0x370c1ce83a31b8e 0x372615b83e49b8b)) (q (w 0xf444904dcb8602 0xb9a6e8c0151afa 0x37441808dcb9b96 0x370c1ce83a31b8a) (w 0x14d42088ab09b8b 0x2414558c52d0a66 0x21bc29682090a9e 0x20940fa886d0236))) (q (q (w 0xbac04680b91492 0xf44165800902be 0x375601a81f89ba7 0x212c6e98dc705d5) (w 0xf446be8301176e 0x37246e1839d0746 0xe8c1e88d7d0602 0x24726e9cdc3073a)) (q (w 0x8242968ab10a9e 0xf340fa88710236 0x246c413815f1ba2 0x32c05c8dc707ca) (w 0x2a22558c08d1ad6 0xd46028c350602 0x213455881f902be 0xe8c5db8dc51ba6))))))) (q (q (q (q (q (q (w 0x23f2558cdc3073a 0x2ac458f8cc107a6 0x59463b4ab19b86 0x7e40fb815f180b) (w 0xec03a4c359b86 0x272406e80df18f6 0x125c3c2877f0de2 0x109c29684110a6a)) (q (w 0xbc4185890f096e 0x1aec19d835307ca 0x244c458890711fe 0x292405f808d1562) (w 0x21bc104811b01fa 0x292c0af81f510da 0x20945db884b018a 0xf4c4708c350172))) (q (q (w 0xf9201dcdc307a2 0xec1d38305079e 0x292c0af81f510da 0x2edc5858c35018a) (w 0x370c1e988e11562 0x9d412f403b87a2 0xbac17380c500eb 0x1b6c3d385c881bb)) (q (w 0x109e0928dc681fb 0x5943c2c1b9116d 0x109c0fc81f702be 0xec6e188fd163e) (w 0x16fc23f81dc8077 0x2fc00c44278b3a 0x2a82436c0c50172 0x94c1be4a4982ce)))) (q (q (q (w 0x2b40598aa09497 0x2ebc4b04ab182ce 0x31de338899a986b 0x31ee41f86711075) (w 0x273e35d86b9139d 0x20926b5c5c51215 0x31467b4dc58132 0x75c241808a9ba3)) (q (w 0x14d42e04dd383a6 0x376601d83e29baf 0x22926eec2df07c9 0xf9a6efc90f07b2) (w 0x18cc4514de18746 0x15f429a85bc9bc7 0x379e651890a9bcb 0x5aa6f4c4ab1bad))) (q (q (w 0xbb26f5c52d18e2 0x37be5778ded84ae 0x37c626b84dd081d 0x37ce017803505d9) (w 0x1a7434f84491935 0x101464d86a29beb 0x37de6fa86870a2a 0x13a6274840309d5)) (q (w 0xa8a275c4b30b65 0x8ac68582ed00ce 0x19426fcc27b04ea 0x2ffc6a74dfb8bf2) (w 0x197a6a7c40507fe 0x2341754dfd8c1a 0x38063ee866c9bff 0x16ea701c61b09f9))))) (q (q (q (q (w 0x12ac4f14e0597fe 0x382626f840e9c0f 0xdec06180c908e1 0xf9a705c2ed06ee) (w 0x18cc6824e0d8732 0x11243124d058d82 0x1a6634c82831c1f 0x17c2708c2930c55)) (q (w 0x1b1c4d54e138c2a 0xdda55acab512ea 0x27c435e4e158732 0x2edc0c849f18b8a) (w 0x9fc15e8d7c9c2f 0x1a8c1f183e706b6 0x318c29a803b0d3e 0x11143124e1987a2))) (q (q (w 0x15b46e381f69c37 0x10ec515852902be 0x57c4764e1d98c6 0x2eec65b81f7173a) (w 0x139c28685750196 0xc2c1848e1d081e 0x301c2e085bd07ce 0x244c2a089050076)) (q (w 0x23844258c631c32 0xf4c29a89091202 0xb1457a457587a2 0x370c2ba48ed8466) (w 0x329c11c8ac49c33 0xc2c15e8abd15b2 0x227c1f183e705e2 0xdc415b82e6958b)))) (q (q (q (w 0x329c18083e50a5a 0x14a42088ac50722 0x103c28c850d198e 0x1ae470c8897113e) (w 0x16f4603857507aa 0x2b1629a85c10956 0x14d456cc56b0a51 0x17042de8ac50876)) (q (w 0x86c5864ac58a6a 0x329c11b8011002a 0xf9c1ad82bd1746 0xe6457e869f07c6) (w 0x38766e188a89c33 0x226c70fc5411085 0x2b1470c8e1d1b86 0x2b162ba83d50a6a))) (q (q (w 0xc1470cc39507cd 0x2b162ba8ac51c3b 0x33aa710c16706f5 0x47419b4ceb82ba) (w 0x326a712c3511c47 0x389e2dd8e05088a 0x1bbe22286ef0c41 0x38a6202840909cd)) (q (w 0x38ae0db81b90435 0x38b61bc8e250a59 0xdda717c399198e 0x5843b44e3186a2) (w 0x38d62968c711c67 0x1da412981691489 0x15ea71ace3509f2 0x327a71bc59308be)))))) (q (q (q (q (q (w 0x126c037806915a2 0x103c2c885bb0af6 0x34442948e37087e 0x9542b58e2695a3) (w 0x2b4427a8e2506ee 0xe6444f88971c6a 0x3202568cd11198e 0xb9a64fc529087e)) (q (w 0x45419b4e2780ce 0x28aa71ac37b06ee 0x301c2e0840f02ce 0x23bc47385350c16) (w 0x331c0b38e2c9c6f 0x23ac2a088f91982 0x2b1456488491c6e 0x15d61e985350aea))) (q (q (w 0xaf41ac827d1991 0x385c0ca83e307ce 0x2edc29a88e102a6 0x385c34f88ac91d7) (w 0x24146be835906b6 0xc141f185351b86 0x23ac5db83e70602 0x23ae2ba83d107a6)) (q (w 0xc1418484470091 0x17042de83e7157e 0x1702562cbb718ea 0x301c563840f088e) (w 0x239c47788e10c16 0xf4c29a88eb158a 0x385a473c57507a2 0xc04653835902b6)))) (q (q (q (w 0x2edc1f183e7060a 0x110429848eb8a6a 0x29644758574958b 0x15d64738ac907aa) (w 0x239e139815b06f5 0x23ae1e683cb194d 0x294a52cce2705d9 0x329a563c4031866)) (q (w 0x2caa660c3170622 0x329a70bc4cf09c2 0xbb2713c3a3073a 0x337a716c27f04f2) (w 0x7f46134e378c36 0x14a421f86a2984f 0x86c40288be9c73 0x110622080489c77))) (q (q (w 0x38f629881950072 0x35f271fc9cd032d 0x240a720c3170622 0x21ba721c90f0966) (w 0xc546be4e45833e 0x365c2df4e47861e 0x39262c98bd09b2f 0x65a725c5511095)) (q (w 0x29c4814e4d825a 0x15741cf8e4c9c9f 0x24244808e48873f 0x54453e455d80e6) (w 0xfec2e54e4d8296 0x9ae1fc826a8b97 0x1ca728c5190829 0x176c3234a039406))))) (q (q (q (q (w 0x326e2ec8c9a8c8f 0x32326e0c3971b81 0x54c7264c8d87ee 0x1b7e36086de9c9b) (w 0x34d240bc015102d 0x1b045dc4d358d7e 0x394e0a88cf29773 0x292a6e3cdc718c5)) (q (w 0x168c6614a4b82d2 0x35ce2038d729987 0x13aa072c07301c9 0x154c71c44eb8d92) (w 0x349e0048d269c73 0x376a662c6c91989 0x1b242bc4ddb8d82 0x2ab61fc8aac8af3))) (q (q (w 0x38da6facafd1be9 0x1b146444e378456 0xe7e11a839e9913 0x30ea610c6bf1841) (w 0x1b244054c3b8466 0x34b63628d2c9017 0x33c267dc5d319f5 0x174466e4cf18d92)) (q (w 0x1fbe2e987ee99bb 0xd0247ac00d11e9 0x174441043418426 0x5ce0b781729043) (w 0x22ca67ec6c519f9 0xf4c1d448b38d82 0x34400380d28753 0x34e11b881681a3)))) (q (q (q (w 0x2e323eac6c90fa9 0x167c27548178b3e 0x2e363628ba889d7 0x202a181c2330605) (w 0x1b0c6b1480b8b3e 0x147e360851e9753 0x2ae36986eb0155 0x1bae4ba82011111)) (q (w 0x291268bc02f1a2d 0xec1f34d6384a6 0x318a72bc30b1cab 0xadc1754c4b9896) (w 0x4a40d68dd29cb3 0x318a6e9c00f0796 0x2abe6318aaf02be 0x396e1ce8d9307c5))) (q (q (w 0x318c0fb8c0503f1 0xf4c4708aaf1b8e 0x17142f343d187a2 0x301631a89ec955f) (w 0x371e177806f169d 0x397601c85ed1b6d 0x397e2c38a4d0b61 0x39864b284b5107d)) (q (w 0x398e40d84b510ed 0xb9c52c82bb0545 0x399e1c883e09ccb 0x39a61ca839117b5) (w 0x307a735c4031645 0xd341bc4e6d82ba 0xe541c88cc89cdf 0xcdc004825c9ce3)))))))) (q (q (q (q (q (q (q (w 0x39d61a68e739c6a 0x39de2ec85db0cbd 0x2bd273cc2551b95 0x227c7348e7b9ac2) (w 0xf4472a8ac9072a 0x227c7348e7907aa 0xf4472a8ac907aa 0xadc53883029cf3)) (q (w 0xbc1bd4303858a 0x39ae735862294e3 0xf447068e7907cd 0xddc12a8c9a9cf3) (w 0xd6c1a6869d0d42 0x1aec35c8d2a8d43 0x39f670683d09a57 0x37d273fc1ad0f39))) (q (q (w 0x8dc10d4e8184aa 0x59c1e84e838022 0x3a1e740837a9d0b 0x18925e4c06b1791) (w 0x172c312c5f10c4e 0x39e41bd83950c4f 0x872744c3d11cfa 0x2964744802f02c2)) (q (w 0xf4456982ed05ce 0xf440178e329d13 0x4742994e3387aa 0x1044719837d148a) (w 0x22a44508ae714fe 0x15d41ea86b9114a 0xdfc73e8e7907a2 0xbb452c8e890076)))) (q (q (q (w 0x38d41a683de94ff 0x29fe1e88a7f06ee 0x1d36387874d071d 0x310264ec57d1939) (w 0xf9429882c30a9a 0x12cc25b889b103a 0x378c4554e338956 0x38cc745c64f1d13)) (q (w 0x10443f987d10d72 0x8e43f589b90bd2 0x229473e88a90bf2 0xdc412a88a11cf2) (w 0x92c1c88ca7176e 0x38ce1ea83d114fe 0x1a543f987d11d15 0x228473c88a50bf2))) (q (q (w 0x1ae41e88a7f04aa 0xf5473e88a90aea 0x16fc2b784a09d17 0xbac15c80f69d1b) (w 0x226c509881d017a 0x226474584ab1d1a 0xe444218ca71c66 0x293412586bb176e)) (q (w 0x26e42f484110fea 0x15d435c86950fd6 0x39f445485f90472 0x9544508e79114a) (w 0xf9c1ea83d114fe 0x39b400a40f798f2 0x265c2fc89aa8feb 0x57468e879c9427))))) (q (q (q (q (w 0x29fe05f87288f3b 0x2b2207bce5501ed 0xdea07bc0f71caa 0x3762719c2731002) (w 0x376656480f7057a 0x349c56f88011979 0xf447388ac90f3a 0x1a72400cdd907a6)) (q (w 0xd345934adf8c1a 0x37661c88dad07c6 0xf4c1e88e3301ed 0x38cc6078cc89c67) (w 0x3dc56488011bb2 0x2b2401d83d307a2 0x58c71d8b0c87a7 0x20060fb81f900da))) (q (q (w 0x303e58682530435 0x1bc552837105dd 0x1f02664cbc7188e 0x20026ecc15d02c6) (w 0xc1418083d10fea 0x20b440280cb1066 0xf4c07b8309103a 0x37640fc480187aa)) (q (w 0x20145e388011992 0xc2440e882d0196 0xf441ea84c10966 0x200625583d301ee) (w 0x25525e3cdc307a1 0x1da2664c82f096e 0x1eae25284610f56 0x370e06480c30ed1)))) (q (q (q (w 0x1da4252845d177d 0xdec54a82e104a6 0xc046538391113e 0x370c3d5445d860a) (w 0x12dc44c845d02c2 0x2f1c44d8309103a 0xf441ea84ab1002 0xde222ec3d301ee)) (q (w 0xf8a3d5c69d06a2 0x3a24678480191d6 0x1aec0ad8843041e 0xc2440e82f10aea) (w 0xf441ea80f707a6 0x17e434e88a8952b 0x2b9c2f34bbf8bee 0x2efc32a87cb1372))) (q (q (w 0xdec45083510472 0xbc435c87b106f2 0xc04653839108ba 0xf5407b83d3060a) (w 0xf8a54aca9507a2 0x329c1c8889f157a 0x3dc1e983050602 0x34425dfc3d107aa)) (q (w 0x22842fc88a90a9e 0x2a5444d83d1177e 0x229a719c5f707aa 0x22a44e88e3b9662) (w 0x19543e789c90aea 0x3dc35c82f11c66 0x2b42719c45d07aa 0x34443108e390ada)))))) (q (q (q (q (q (w 0x38cc1c88c870a9e 0x329c32483d10bbe 0x226c1e983050602 0x2b4607b83d5152a) (w 0x189c719c54f198d 0x228412a837706a2 0x192454a889b15a2 0xc141808ca70722)) (q (w 0xf441ea80f707a6 0x272471d868e8c4f 0x22842fc86550f9e 0xbc42ba86b9177e) (w 0xf5445480f708ba 0x1f3c35083e28f9f 0xc0465383910c92 0xf5407b83d3060a))) (q (q (w 0x269a313c62707a2 0x2672350c9930bf2 0x1f023e7c98f0bf2 0x8dc5d18011002a) (w 0x1daa54ac301060a 0xc045d18011002a 0x1ae45814ad1860a 0x117407b82f10aea)) (q (w 0x25e41c88ad088bb 0x4400a879e8aeb 0x2e8e4c48b038016 0x9ec18083910732) (w 0x38ee01d8626977f 0x2a940aec15d1a39 0x20140658c0f1bb2 0x303c006879e9a3b)))) (q (q (q (w 0x2a8a6ecc9890fea 0x39c66078e5582ce 0xf446ec8afd0fea 0xc141808e3b0c4e) (w 0x189a3fac0f707a6 0x2fd40084dd99d0a 0x3dc18283011312 0x37641bc83d30fea)) (q (w 0x4273cce3b07a2 0x39e457e8e8106a2 0x1fd46ec837b06f2 0xf4471d8301060a) (w 0x1fd632483d301ee 0xe446eccbf506f1 0xf4c05f81f89c77 0x175c0694e798c4e))) (q (q (w 0x15d412a837d0be2 0xdfc22e85f70bf2 0xc1418087f507a2 0x7ea22ec0f707a6) (w 0xdec60782e102ba 0x189c1e8823708ba 0x3dc1e983050602 0xe447368e7088bb)) (q (w 0x189c1e88e7908ba 0x189c1e8816707a6 0xf445e38b9087a3 0x3de1ea80f707a6) (w 0xedc55343d19126 0x39a41cc830287a7 0x39dc1f383e5194a 0x129a181c3d10616))))) (q (q (q (q (w 0xf8a1eac2ed0fa6 0xc0c564445d8722 0x15d60ad83788607 0x189e2a08587139d) (w 0x26323fac59d17a1 0x273e4c489850ce2 0x1e7c52f86711731 0x273c0058011002a)) (q (w 0x4400a82209723 0x18925e3c5d70016 0x5410d4c0f84aa 0x39c611b80111cd3) (w 0x258273cc50f0d0d 0x268273ec83b096e 0xf9a742c9a50ce2 0x2c6c3284e89860a))) (q (q (w 0x1ae42e285f90cd2 0x3a2e33889129637 0x2e72746c30507c1 0x17e43484e8f8f76) (w 0x3a4e01c84a69d23 0x66e0ce819b0db1 0x1b7a74ac13d0db1 0x5841bc47cd8f9a)) (q (w 0x2cde35c8b369d2f 0x314635d86b918a1 0x14cc551843d1785 0xc45384bc38a5a) (w 0x3a6613983e694e3 0x337a74dc2fb1039 0x9541bb4e6b9cd6 0x1afc4078d349d3b)))) (q (q (q (w 0x2b9c2fc85e69d3f 0x16c45208d349d43 0x36466c88d109483 0xc146dc4ea38c36) (w 0x3a9666586a29b73 0x3a9e1d186150d3a 0xf9c2de827d157d 0x3aae19483689d53)) (q (w 0x332c343850f18e1 0x1a1e07b884c8a1f 0x28f2300c60105ad 0x153c2e04ccb8b26) (w 0x21645e885289d5b 0x103c21d856b10a2 0x1cc42c85930b22 0x17040394eaf90a2))) (q (q (w 0x164c5e88eaf1d63 0x3abe428807310b2 0xf524ecc16513b1 0x5442343d58196) (w 0x216400588590022 0x4400587a29d67 0x87275ac97d002a 0x22fa75bc0150016)) (q (w 0x256400a80110016 0x256c12189029d73 0x238e07b88e29d77 0x18344ee4ebd8216) (w 0x19a43ed82d49d7f 0x3b065428a168fb7 0x3b0e07b83d711f9 0x14a2762c3171bc1))))))) (q (q (q (q (q (q (w 0x2f6a763c3f907ea 0xa241734ec99cee 0x14346384ecb8472 0x2582766c00d081e) (w 0xa4c4864ecf8132 0x2c5304ed191fa 0x2062769c011002a 0x22a76ac20d0416)) (q (w 0x22e0ee81d700be 0x2aa276bc6c713c5 0xa8c1754aa981ee 0x20ba76cc0070062) (w 0x6276dc203040a 0x25a47694edd8022 0x54005876a9da7 0x2e6276fc9790022))) (q (q (w 0x39d41f14b99802a 0x28cc38f4ee19916 0x3b06760871e9467 0x198a771c1090cd9) (w 0x29c4ea4ee589a6 0x1b0435e4ee789d6 0x14c3ad4ee981ee 0x309a3adc2d905aa)) (q (w 0x3dc6564eeb833e 0x3bb601781f4995b 0x175413383450445 0x185630a84fc868b) (w 0x2bca777c0a712a9 0x19e41114ef1814e 0x111c07380489de7 0x17742ec869a81cf)))) (q (q (q (w 0x3bd6121898e8bbb 0x3bde16c8a17121a 0xf9277cc6331c21 0x3dc48d4efb8612) (w 0x3bfe18783e49dfb 0x3c0636084b71119 0x1d9a781c9f70d21 0x15fc3b74f058afe)) (q (w 0x14f46274f078b06 0x3c162c18f04989f 0x3f2784c7a50b91 0x922785c6710cfa) (w 0x38b43124f0d8046 0xe0c36d4e2d8be2 0x3c143574f0f870e 0x194434686b09e23))) (q (q (w 0x2a6e0d68a9a9e27 0x2c1a5d5c4ff1755 0x2e40fb40b7816e 0x3c563df862a960f) (w 0x300a3f0c7e10cd1 0x11841354c03835e 0x3c6623084a49e2f 0x69c3654f1b8162)) (q (w 0x384e1268e129e3b 0x3c7e6fe82bb19bd 0x3c863198f151dd1 0x2c3a626cc4d0e3d) (w 0x13442e04b0f8bee 0x16f42cd8df09e47 0x236c6198f258b82 0x4dc11c836c9e4f))))) (q (q (q (q (w 0x3cae1e58da89e53 0x3dc1d98a5d03e1 0x3cbe3e88ee89e5b 0x30ca798c1450d95) (w 0x10d45944f338986 0x13c28480ff003a 0x16c42d986b308de 0x70c0e081ed03d6)) (q (w 0x1bfc5478a4d0ffa 0x161c1d887590ea2 0x168407b83c1033e 0x30cc2de404f8d86) (w 0x6340158b4681ff 0xae1a983590322 0x275a0e0c0311b6d 0x8e417341c381ee))) (q (q (w 0x11be280867e886b 0x36fa284c66f1aa1 0x343c697467f8c32 0x1d4607b8b9e8dff) (w 0x16f42df855b1be1 0x343e5078cc2973f 0x103a6a8c6391041 0x3cd63308aff0902)) (q (w 0x18ec79bc5c91c21 0x3cee6da86649e73 0xd9a772c3191dc9 0xdb279ec3870476) (w 0x3c7279fc2db03ce 0x8ec36a8f1d834a 0x2ce479f83bf0482 0x1d2c5428c6b075e)))) (q (q (q (w 0x3d0607b871f0dca 0x2fda798c1431e61 0xa2c14882410476 0x3d161ce83e29e87) (w 0x2e5607b82931729 0x1fba79cc7a71e71 0x3dc3de4f4785f2 0x3d265eb8a528f7b)) (q (w 0x2f5a7a5cbd70b81 0x3d362df85c10b3a 0x171c334846f0cd9 0x1b5436d873d0fce) (w 0x171c33a866888df 0x1b5a3f3c7a50446 0x16fa04dc0a10136 0x144c79a4f4f89c2))) (q (q (w 0x3d4626786629e6b 0x359a7a9ca1105ad 0x359e33086630c86 0x359c704c4d91c11) (w 0x3d5614983ae9acf 0xddc52c8df308e1 0x3c826f9c2550f62 0xd446fb4f578b8a)) (q (w 0xa8c1734f599bea 0xa0c64a4f5b94b2 0x1f1e3e38640992b 0x137e30784df0cc5) (w 0x183e1a6835306ed 0x103a7aec095142d 0x2f5c2de461d8c3a 0xdea7b0c4d71ebf)))))) (q (q (q (q (q (w 0xb6c0f78239026e 0x3d867b085be9ec7 0xdd2300c2930c01 0xae1a6822d0056) (w 0xe64306830b1915 0x2214338888886eb 0xcc645d83309ecb 0x6aa45dc2b903b5)) (q (w 0xb6a0d5c6d30df6 0xcc237dc1ef1422 0x37b2198c217020e 0x28c0d54a118192) (w 0xaf46fe4ded813a 0x25440d4f67858a 0x242c306890e9ed3 0x113622680489ed7))) (q (q (w 0x345441684b31071 0x3946728869e9a2b 0x22427b6c6c112dd 0x29c0f74e4f9c9e) (w 0x8dc0088eb69edf 0x2e664c28b989d6f 0x1dba7b8c21b06ed 0xdea2c0c5850b02)) (q (w 0x205438f81370e02 0x1c061288e348b0b 0x1a3a7b9c2931899 0x1a8a7bac5d50ba2) (w 0xfd42f74f778c1a 0x1140784f7987f6 0x2c00a8edc9ef7 0x165c09781d49dbb)))) (q (q (q (w 0x3df613c8e348b2f 0x3dfe0da81b3117d 0x267210fc21f1ee1 0x1bcc0a44f7196b2) (w 0x1bce66e86548293 0x63a7c0c3291959 0x1daa7c1c5130a36 0x257a7c2c013002e)) (q (w 0x1e4a7c3c95d0c66 0x3e26008800b002a 0x4400580150eed 0x197c1628cde9f17) (w 0x3e3e162865e9f1b 0x21c215ac2b51d6d 0x90c5574f918402 0x3e56053895c9f27))) (q (q (w 0x28ea7cbc19f03d9 0x3a444954f99874a 0x2a027cdc923124e 0x81c40d4a819656) (w 0x3a6c4524f9d8402 0x3e7e0cf87e89d37 0x24ac4d588871152 0x1b2436189a49f43)) (q (w 0x1bae37588aa9f47 0x3e9649382931331 0x20bc66480990a3d 0x64c2ba4fa792aa) (w 0xa4c5d3419382b6 0x8c418d4ba78f42 0x373c40e431b845a 0x8047784dcf9f3a))))) (q (q (q (q (w 0x3ea64ae88a31102 0x3eae48d80a71125 0x22927d6c6df1155 0x3ebe44988ab0a3e) (w 0x3b9a399c733124d 0xbec4164fb18b0e 0x3b0c75e4fb392be 0x3ed61008c3c9d87)) (q (w 0x20b2722ce4511f9 0x21e27dbc899040e 0x67c40d4fb983fe 0x3eee5bf82fb104e) (w 0xf827dec2390be5 0x171470848e791ce 0x3f0609b8fb49f7f 0xc547e1c3911745))) (q (q (w 0x3f161f283e3061e 0x3f1e10282011081 0x3f1c421820b10cd 0x3e2e4c08f8a9f8f) (w 0x3f26429854112c5 0x24aa7e5c4b313c5 0x150440c4fcd8a82 0x16cc7e484b5107a)) (q (w 0x10442f94fcf8b62 0x3f4e4198edc9fa3 0x3b54420820f1035 0x3f5604a88269dab) (w 0x3f5e43285411355 0x221a7e6cfcd1099 0x161c4b24fd98b0e 0x161c4414fdb90ee)))) (q (q (q (w 0xc647c54fdd934a 0x3f644d54fdf861e 0x3f8661088a69fb3 0x27127f1c3151bc1) (w 0x16c42d98fc90966 0x83c4214fe58b4a 0x81440c4fe7840e 0x29427f4cfe7103a)) (q (w 0x30845cc4a51872a 0x3fb63078e349fd7 0x74c0ec851b0265 0x3fc646180d29fdf) (w 0x2e627f9c30f07bd 0xefc5b64ff58796 0x1a3c2fb88210cba 0x3f865658fe096db))) (q (q (w 0x2b2c5b28b7914dd 0x14cc01c87409fef 0xbec28f4ff986f6 0x18827fdc0950982) (w 0xf827fec69d0aa6 0x3ffe18780f50586 0x3fca800c311119d 0xb2c67f4ff3879a)) (q (w 0xc447c783e0a007 0x14c42f68a24a00b 0x34cc1888567081e 0x3fec41e4a258466) (w 0x3f5c2a089c5133a 0xf2c74150079f9a 0x14c2741cff307c6 0x2344ea50099a1a))))))))) (q (q (q (q (q (q (q (q (w 0x402e204856693ab 0x346468883fb1ad1 0x3442632c60d18ca 0x34663068b090a4a) (w 0x1e8c14980a70df5 0x21da37dc8b7117e 0x257c7ed8b791bb6 0x3bc4806c91b12ca)) (q (w 0x3ec44404ef19f52 0x3ea64cf895d1332 0x15ec255819913a5 0x27542d84485890a) (w 0x1f4242857d1836 0x14d42918d6908be 0x1914733835b198e 0x121600981370462))) (q (q (w 0x3e941498cc51259 0x1c243e88a7305b6 0x17dc80680a703de 0xbc47d484851b22) (w 0x1bec8018e831de2 0x3a5c69d804b1a32 0xb2c6458afd1596 0xd42e582390732)) (q (w 0x33fa025c1371c2a 0x67c6ed44858732 0x1e8c3c986fb8b0e 0x274e45b8a5f0eee) (w 0x274c23080b10f75 0x3a5c68c84851d06 0x322c01a85cb0096 0x8140b682cb1c2a)))) (q (q (q (w 0x319a025c39915fa 0x4544eac337069a 0x3fac5d1404b8096 0x2d947e44c1b91be) (w 0x352268cc20502da 0x2a1c5794d49879a 0x3e844ce4af39656 0x8146a68af29de3)) (q (w 0x196c1f34af3826e 0xb2c2118d651582 0x12827d0c0350b96 0x17b41628b2308b6) (w 0xc64772866107c2 0x8e45798fa109a6 0x2c8e5b2895895e7 0x400c5918e831fed))) (q (q (w 0x4dc1028acb02c2 0x25440a4b23806a 0x386c2b98a6a9f43 0x35945558d0d0a52) (w 0x177c5798b230846 0x12c16583771916 0x30e43304af38b96 0x48418884ab1852)) (q (w 0x4dc0bd8c1b0b6a 0x16a424b46858d0a 0x17d420886851f92 0x17c469985d915a6) (w 0x14a2342c57d02da 0x10fc0ed8aff0aee 0x2bd433182c70c46 0x398c1e683110466))))) (q (q (q (q (w 0x4842558e610b0e 0x34640bd8c1b0b6a 0x1e547e7857d0d0a 0x1c244dd86f70f02) (w 0x2b2c59581ef0e0e 0x12c09b820502da 0xdc41c8837f0b96 0x172c4fe417b95e6)) (q (w 0x20f4610883e8d0b 0x1bde0f780951076 0x306c11983111cf5 0x3e8441e47079596) (w 0x5ec34287070a82 0x12c09b82051596 0x2bcc1b8839106fe 0x306c6d58ff682f7))) (q (q (w 0x8145658d190d0b 0x15cc2944707826e 0x188c6ab841b15fe 0xc643838ee513fa) (w 0xdfc2e5804b02f6 0x5ee57983710722 0x1c1e0b685a5200d 0x2b2c3838a0f0ded)) (q (w 0x1a1237bc137040a 0x36ac7ec46859596 0x27144c48b031dce 0x169434285411f92) (w 0x1a16102816d1596 0x12ac2518c2d01e9 0x1184058807b13c6 0x306c1878dab13a6)))) (q (q (q (w 0x2d647ab407b9596 0x27144e189a7133a 0x1ec7e68fd70a82 0x5840b4868513fa) (w 0xe441b8817b0dee 0xb2c2e58af306fe 0x4dc102816d0b4a 0x11442bd404b8096)) (q (w 0x5ee0da857a80f7 0xcdc342c60f07c5 0x12c08a836f06e6 0xe643d58d908097) (w 0x258425a883a86df 0x196c6228a808def 0xd346ad82f10632 0x361c0048039066e))) (q (q (w 0x274e11c8acb0596 0xde4299811d13a9 0x274c7ac85ed0732 0x2bf41bc837b06de) (w 0x103406949d38732 0x34cc2f68567200a 0x13e412e85330a5a 0xb2c6ec83370012)) (q (w 0xde40b689d30b4a 0x27562e5804b06f6 0x1184535865b1ac9 0x23d2507c2591542) (w 0x399c507825d15d6 0xb2c11a834d0666 0x142c5b048f58b96 0x108c5558c450a62)))))) (q (q (q (q (q (w 0x283e55185df1886 0x2a062e589fd08c5 0x35c4331849b0af5 0x34c1888a810e82) (w 0x159c289840d0812 0x474299852d087a 0xdf4004800f0232 0x150460d449b948a)) (q (w 0x17b43314a819746 0x102427a84e50a66 0x283c5408311144a 0x5b456585a50596) (w 0x283e2e58d331546 0x17b429a8e071a7d 0x289427a85330a5a 0x5b456585a51502))) (q (q (w 0xdfc5078aa30b96 0x16940b683910936 0x14c42858c3a941f 0x2a0401c8bc10622) (w 0x2a8c507825d1ae2 0x27541bf83910936 0x274c56585a50596 0x126e0b682050096)) (q (w 0x102406984e31ffd 0x30b45168567081a 0x47406a85330a5a 0x3561bc8337001e) (w 0x138e4d28c211341 0x16c42da84b31fb5 0x159e68a89e28a17 0x16c428584e31fb1)))) (q (q (q (w 0x126c38385668a17 0x2b2c102804b13a6 0x96471d80d48acf 0x126c16585a506f6) (w 0x3560b6804b13a6 0x3f9428585411fb1 0xe445408dab13c2 0x274c56580d506fe)) (q (w 0x126c0b682050096 0x2aac80440d58ace 0x177c06a850b8846 0x12c4e9849b0b96) (w 0x26747fd89a281ab 0x159e49589ab107a 0x278c4ef84c118f5 0x33fc1bf856709c6))) (q (q (w 0x12c4e98acb0e0e 0x159e165849b040a 0x1a547b285871425 0x1c1e40889c913be) (w 0x27564968293133d 0x9740048bf5066d 0x283e165837906f6 0x16c47ec870709c5)) (q (w 0x3f646ed899c8e0f 0x15044e28daf033e 0x27843838fcd1fae 0xdfc1c88a811b56) (w 0x126c06a8567141e 0x2b2c2d2804b13a6 0x257a025c20502da 0x3c5c53540d596ca))))) (q (q (q (q (w 0x35946868e1b196e 0x18942ef84231556 0x3dc47ab89a28937 0x26ac4d38995133a) (w 0x96455045679256 0x177c2854707948a 0x2bac74981f28a17 0xe40f949d3948a)) (q (w 0x2786298886b148a 0x8b43804a0f8a5a 0x2896528804a8e03 0x20fc41386331f7d) (w 0x28b641b88391076 0x25460b8fa505b5 0x29345428ba1145a 0x283438f8c5913d2))) (q (q (w 0x314c6fb85671dae 0x289411782051596 0x38d411c82cb0e02 0x27a60258395045a) (w 0x4dc0f9886b0a59 0x344441e8095102a 0xb2c71a824f04f2 0x14d41ca8701045a)) (q (w 0x15041ca8acb18a6 0x12e102804b13d2 0x93e09b84110f5d 0x17ba3d7c3710c49) (w 0x138c4d1486b8bb2 0x27a61ca870089c7 0x28961ca822d1d45 0x39a2516c4230a61)))) (q (q (q (w 0x2a0600882370016 0x972579c9d71639 0x17e45794b039d32 0x28061fb8a00963b) (w 0x1d62591c4230f76 0x353440e4b599cbe 0xe644f18bf5896a 0x30a602588991596)) (q (w 0x30844f1837f17e9 0x2b2c61488a9114e 0x2fd602588991156 0x2b2c5fa8fcb1149) (w 0x23aa5fac04b1132 0x30a66a68d39072a 0x30e66338fe311d5 0x30ee1f18c5311d5))) (q (q (w 0x36ac6534c458096 0x311468cc391072a 0x3f1c7f3881d0096 0x2fd6025816d17ea) (w 0x18346458e251901 0x32ba30cc61b0c32 0x186445284b31596 0x22a41cc8d110d3e)) (q (w 0x225c5fa85350a82 0x311602588990596 0x219c61c8e9b19dd 0x22ac5658c450b0e) (w 0x186445284b30bee 0x22a41cc8d110d3e 0x225c5fa85350a82 0x186602588990596))))))) (q (q (q (q (q (q (w 0x3f1c7f38c391039 0x15044548619188b 0x1866025816d17ea 0xb2c6328a251dc1) (w 0xe6430c804b113e 0x2fd61cc9002944b 0x1e5c5468bb91145 0x219c2c383c10b62)) (q (w 0x224c3808bf51872 0x289445283991156 0x33c440e4bf58096 0x16c26c3c8a51d36) (w 0xc742c383c1174e 0x314c61c8c8b10ce 0x2b2c16586331b0e 0x22941cc88931156))) (q (q (w 0x228c5fa804b144a 0x32a45764a258096 0x319430d8c8b1c4a 0x2bb61cc869f1a22) (w 0x103c53584c70909 0x184c65b84f50ae6 0x131e5768d110c2a 0x3a6c40e84c119dd)) (q (w 0x229468885f71596 0x3114512853515da 0xb2c0b6889f0c32 0x389471c46138096) (w 0x184c6298c8b0c42 0x344434f8aed098e 0xe646228a250a6a 0x225c44f816d0596)))) (q (q (q (w 0x337a263c6190096 0x184e11583170c22 0x172c76b84ab1025 0x22a42a08acb0596) (w 0x204e30c804b098e 0x229c59889f70d1d 0x2b2c4098ee50bee 0x131c45485410c32)) (q (w 0x2cc45b646198096 0x1ff47f088a70716 0x12ac2c1857f0fd6 0x228476b8c2313ae) (w 0x222c44a8acb0c32 0x22a42a088931156 0x207230cc04b098e 0x18647e38fe71852))) (q (q (w 0x88a30cc04b02da 0x3c1467d86b1077e 0xe2c25e857f0ffa 0x3b5c61189d7071a) (w 0x222c44a8b311842 0x22a42a088ab113a 0x204e4528acb114e 0x3f9c40e8d191875)) (q (w 0x131c30c88131f8e 0x12e025889302da 0x20e41e080950c01 0x249c4cc8b7f1106) (w 0x206a263cacb134a 0x18cc67888270df6 0x3cac1e68f8a8c33 0x220c5ac87e89027))))) (q (q (q (q (w 0x249c4cc881316fe 0xf3475a4813934a 0x1c347e049f79e56 0x16c418e87a106f2) (w 0x27dc4408587009e 0x267c4a088cd12f6 0x86c70a49f7924a 0x8dc069800b002a)) (q (w 0x34e79583cd0022 0x3eec41385791035 0x18022bcc61905f6 0x20fc0cf809505f6) (w 0x15e62bc892d1112 0x3e744198f2b1db9 0xbec54e4619840e 0xf7a512c095182e))) (q (q (w 0xd6c6334a9d9a92 0x183456f8d9115db 0x280650084a896b3 0x20625b6c34d0ae9) (w 0x2db41e74ba79a9a 0x3444292836e96db 0x17c2584cb090c1a 0x17dc8028cdf164a)) (q (w 0x1c7c3f58a850d1e 0x2c24431867113ae 0x2194430885d0526 0x2c962e58acb109a) (w 0x8e45fac2931465 0x305e5ea8eb505e2 0xf8c1e683e71c6a 0x3d744384c299e56)))) (q (q (q (w 0x2a142c3881b1102 0x1c2a61cc71f1846 0x222441f819f012a 0x1c2e1788c39125a) (w 0x198a61dcfd91845 0x161c2558f65196a 0x275c61189e30fd6 0xa4c0cf8c4c988b)) (q (w 0x30ec622892d1112 0x1c2c1f083b713ee 0x30a46e78c291a9a 0x2b2c5928d4d16b2) (w 0x3aca592c7010096 0x20644208ff31b5a 0x217c42e8ffb0df6 0xf8a37dc84d10ca))) (q (q (w 0x15e2069cafd01a6 0xc3c5b645799596 0x204c2bc8b5987ce 0x34c63383b713ee) (w 0x2b2c0258b250df6 0x155c4594b6d8e02 0x220431983b705e2 0x1bac1f183e71106)) (q (w 0x16940698b6d0402 0x12c3808b250df6 0x8e451248b39596 0x131c61c8e35107e) (w 0x2b2c16582f10636 0x27dc2bc8812898f 0x30a426383e1076e 0x131e565804b0df6)))))) (q (q (q (q (q (w 0x30a42638b5907c5 0x1c040258b250df6 0x16b444644c79596 0x22141db82f11d3e) (w 0xf9c44188871102 0x131c10086eb07c6 0x2c9437d88b31852 0x1c040258acb0b4a)) (q (w 0x5360a68c1e898f 0x1f9a2bcc6f30ca5 0x183468845ad8646 0x204e0ad8e3c8de7) (w 0x2e9c10380951ec5 0x1c7c5478a851167 0x213442e8293141a 0x64a4fbc04b1596))) (q (q (w 0x34cc296804909ea 0x3bc20c9c15b1ada 0x64a512cacb18d2 0x172c4fb8d4d1852) (w 0x131c29a8acb0e02 0x64428881108327 0x4460ad85750a5a 0x217c42e8ffb1031)) (q (w 0x204a288c84d10ca 0x14440ad837b04a2 0x314c37d45118a6a 0x131c0c985111596) (w 0x1c7a37dcacb0096 0x3ad45ea82930752 0xf9c1db82f1062a 0x4447f98f2b07c6)))) (q (q (q (w 0x12c56585110df6 0x64e0c984c70a6a 0x131e17d8a0516b9 0x3644069827f1add) (w 0x37dc71a40d39e56 0xd34645451195fa 0x204e2fc8b768df7 0xdec01c811d03e5)) (q (w 0x56c2ba85310a5a 0x17e467741f38a6a 0x8ac18a8b5293ef 0x39cc6454a05845a) (w 0x2d4e5028ee0964b 0x2a3c54288b310bd 0x1714506871f1e42 0x217442d829310c2))) (q (q (w 0x12c565884d10ca 0x18cc6fd48b38326 0x2d6641f88371072 0x8b411583cf11cd) (w 0x2664742807691cf 0x18cc63b4b6d9342 0x2d0e3388b4296ef 0x26444cb8993131e)) (q (w 0x307e093818c974f 0x9dc2ba833706e6 0x2b2c614822d1c6a 0x7cc38542779166) (w 0x322c592834d1cce 0x2b2c1658dcf11ce 0x2d4c13b88b30326 0x64e0c982cb04ee))))) (q (q (q (q (w 0x35ea13bc7011002 0x3a7c454470b8aae 0x219c2c383c10e16 0x210c56588a704ee) (w 0x64c44988ab0096 0x3cac66083e684ef 0x22940f98c888e17 0x34c4548b310e16)) (q (w 0x229c02588430596 0x64c13b88a11596 0x3534502862081a7 0x14d42b285b11b9e) (w 0x22a43378cc70d3a 0x161c1e08e9f0d66 0x1e543fe80d310ce 0x22ac13b88a713ae))) (q (q (w 0x2b2c0c988431126 0x400475940d38096 0x34c1cb83950722 0x16b467d41938096) (w 0x19c474f86b11e0a 0x316459989d70ffa 0x88c67d8f1083e7 0x288c31981f284ef)) (q (w 0x17e430282770776 0x14f43f587fd0d22 0x217c61089d70a6e 0x2b2c43086710326) (w 0x213c422885706fe 0x3acc153839910c6 0x213443283950722 0x64e02580d3072e)))) (q (q (q (w 0x67c42e83c11ee5 0x213443281931082 0x2b2c06983971086 0x18cc62e404b8096) (w 0x64e04a858481a7 0x3e220f9ca3505ad 0x8ac5aa427790fa 0x16b60b381f48acb)) (q (w 0x172c584470b8362 0xfdc230821e9167 0x3041fa821e91cf 0x239e47384a50942) (w 0xfa6542834d07d1 0x27a462188f51c45 0xcdc1f4871e91eb 0x23447a80cf001e))) (q (q (w 0x2a8c11c8e2b03f6 0xb2c0b3837906f6 0x5e21f4c04b1a4e 0x2340df81fb026e) (w 0x12fc71580df01c2 0x17dc30385f1007a 0xf8434787b705e2 0x1bc437c89c90db6)) (q (w 0xe341c583b7078a 0x189c69587a10f32 0x3f342c3867118a2 0x209c43889291256) (w 0x22d448f8919125a 0x22cc1f480f7109a 0x349c2e5870b1daa 0xf6324804b0bbe)))))))) (q (q (q (q (q (q (q (w 0x36b41f383171649 0x39842c38e6281c3 0x274c0b188e682f3 0x308c0bc89e2837f) (w 0x3fe45758bdc83f7 0x1a7432d81bf02ce 0xd341f083511cda 0x3845938b57164a)) (q (w 0x36ba1c6c04b0596 0x3f3c1f4cfd70b0e 0x275c3ca8ed503f6 0x32bc1f489e283f7) (w 0x3b540fd81bf0956 0x19c43f08c50837f 0x24a449585c50b0e 0x24b4492892310e2))) (q (q (w 0xe340df80f7109a 0x2d5c18e8b251cda 0xb2c0708ed5164e 0x2a4a01ec03d0096) (w 0x9cc71040e1835e 0xf402583e719fe 0x2e2c14f403d8596 0x7ee05685fe837f)) (q (w 0x1e7414fcab11a61 0x2a8201ec03d0096 0x124541438d94e2 0xcdc1a783ff0e02) (w 0xde4538821f15d6 0x7d40fc80650f3a 0x1e74550404982a6 0x394c0fa81f900ca)))) (q (q (q (w 0xb2c01e81530092 0x324c1f2403d8096 0x3e3c1f24049879a 0x2f8c55041538622) (w 0x33aa067c065019e 0x7d210fc00904ba 0x39fc0b38707035e 0x7d406781f8866f)) (q (w 0xb2c69380cf82ce 0x2bac0fc434f8096 0xd3c10fc167043e 0xf41ca804b0596) (w 0x12c092829e807b 0x3b3c41d403d807a 0x39e01380e68097 0x27621a7c0cb1b85))) (q (q (w 0x84c1a243e982aa 0x12fe18a8fde868b 0xeca1d8c0f70761 0x3dc1da43b381ee) (w 0xebe07b83ae876b 0x285a2ffc4071a9d 0x25e4568462781ee 0x1c1e2d08fb48df3)) (q (w 0x309a385c3930f55 0x8c46e9479987b2 0x1ede1ff8ac68f57 0x3aa23f0c22d1d4d) (w 0xf6477548b38742 0x167e2cf8c4e91cf 0x37ea1bac61b06e9 0x3dc30048f58d8a))))) (q (q (q (q (w 0x204e36288128c03 0x104a4ecce7715e9 0xd4c7374413880e 0xa6610a8298940b) (w 0x3c2a28fc0f70a3d 0xd4c0154a178432 0x19fe202867e8057 0x3d0a51ac3f11755)) (q (w 0xf5c5b84a83842e 0x2b1e7dd8e9a9563 0x31aa3e3c5d30f8d 0x168452b4ad181ee) (w 0x295e07b8ef68b43 0x2fda027c201009d 0x8cc6b34af5842e 0x2c9e2d18b649613))) (q (q (w 0x37da5a9c0f71899 0x2bf47ac4b5595fa 0x2dc62d18d0e96cb 0x3eba5c5c0f71f4d) (w 0xf6c79f4bab87a2 0x15e635f857897bb 0x1eda5f1c6bb1d85 0x3dc75547b7880e)) (q (w 0x167e363859e97ef 0x3d52613c3d71e79 0x110c2094c2981ee 0x110e2ea8a168827) (w 0x223233fc3ff0cfd 0x39dc79a488d8d82 0xc4e1898b08942f 0x1992584c3db164d)))) (q (q (q (w 0x2642593c48108f6 0x3ada5b6c9a316da 0x83c4264c398576 0xc5470c4c3b904e) (w 0x8b41ca8f7c988b 0xe543ce4c4d9ae2 0x59c0fc821f15d6 0x1943ce838c989f)) (q (w 0xe360b381f503f2 0x88a3cec63312d9 0x3b944174c518c6e 0x3196053809512aa) (w 0x18cc5c681bd0d61 0x18ac16885e698d3 0xf0430042d18b8a 0x3e9417d883698d7))) (q (q (w 0xb444eb4c778526 0x23d43e589b90f72 0x300c53042d18c66 0x3ba453986269927) (w 0x24a44d489a11336 0x3a7c6f28c209953 0x1ccc1f280f7076e 0x1c0467f4cb585e2)) (q (w 0x33be034857a99d7 0x33c65798c211425 0x343e42e8203106d 0x210a688c2031035) (w 0x7f44444c3f987e 0x7f44414d199156 0xf2c7694d2b914a 0x34ce0fe8c3c9a63)))))) (q (q (q (q (q (w 0x36ac6a7c3cb1745 0x30cc2e04d67910e 0x35ee1e583de9ae3 0x344661f81fd1a21) (w 0x16fc70b86271d69 0x361e5ea82f10b2a 0x4dc54781ff1879 0xf2c0158a0d10f2)) (q (w 0x226c4178ed3123a 0xf9c15e8d4d14a2 0x34ba015c39707c6 0x1a726c8c5bd0ab6) (w 0xe641a6835b06ea 0x370e31988f486eb 0x310228fc4b70a3d 0x2742225c5c10896))) (q (q (w 0x1a824e5c8f51396 0x2e9a678caf319e2 0x37ca6e9c9970782 0x27626ecc25515a6) (w 0x2af422e4df79cd6 0xc1460785d7178e 0x3ee444d445d8602 0x138a55ecdcf105e)) (q (w 0x2fc47644cf199e2 0x373e5288ebd0616 0x193a6fdc30919b1 0x1f441db8bb9193a) (w 0x1fb43f983e5151a 0x18cc517869505e2 0xc046a746958bf2 0x28be1f383e3060a)))) (q (q (q (w 0x3d6a545c3cd1515 0x337c6fb8c9d84f2 0x25b44e082d09a9f 0x25bc4b5897312ea) (w 0x25441b42d192e2 0x64c4504e078b0a 0xdda0c9cacb106a 0x1f2c18e89b91972)) (q (w 0x12ac6eb8c889973 0x17e447a865516ee 0x34ae695885e9c33 0x34ac70c8d1910c9) (w 0x16542de4e199596 0x25d45a1896c9c43 0x7b25a1c97112de 0x21fc450809518d2))) (q (q (w 0x17e4345898f106a 0x2ddc3484e238d42 0x1fac3e58e230ca2 0x283454789d70ffa) (w 0x179c01284b89c47 0x2d7425d8c8f004b 0x17142a1853b0caa 0x265c4328a13107e)) (q (w 0x388c4d4898b133e 0x204439689d70f96 0x124468488149317 0x229441c85c5012a) (w 0x268474289991322 0x388e0fe88789a13 0x25d433889c11e05 0x27064b8896f12e6))))) (q (q (q (q (w 0x3e2a712c2031079 0xbc437c8eb51b86 0x3a844504dc3860a 0xc046e14e2b914a) (w 0x1a442fc8ede9b87 0x339a71dcf8b1722 0x9cc5924ce78822 0x8b437d4e3d9c6a)) (q (w 0x397e1f383e31c7a 0x1cc47c58f2f1b85 0xc0418282cb17aa 0x2c6c65c88f49b87) (w 0x19c42e285f90c66 0x24a449389251246 0x21fa58dc0f7125a 0x105a65cc9231ba6))) (q (q (w 0x179c21987738ee6 0x27c465f80911a42 0x264441c89270b8a 0x1cb44d089451332) (w 0x374e53788151022 0x3e1c2558f190f45 0x23d45ae86550c66 0x34ac6e94e618bf2)) (q (w 0x17144cf4dd391a2 0x17e473085e71352 0x4dc7158dd31cc3 0x3a5c11c82e116b2) (w 0x183c5d38a4b06f2 0xf8c1db834d0796 0x1f2c3fe872d071a 0x370c58d89d71022)))) (q (q (q (w 0x292e72f830905e2 0x17f4388877908ad 0x18a425d828f052e 0x3c843e587bf0ca2) (w 0x18cc4468f010676 0x17140e180f71dd2 0x24ac4ce8ba3107a 0x261c4d589a3132a)) (q (w 0xc0452589a711b2 0x397c17883050612 0x2db47308b588977 0x1ff4599872d1972) (w 0x275c62c88110f96 0x370c58d814d1e56 0x15d418e830905e2 0xdec17082530472))) (q (q (w 0xf9c72f84bb02b6 0x2e8c1a68da8829b 0xc0425d8575029a 0x53672f83e7060a) (w 0x32e470c898b1a11 0x14d471d8e21061e 0x33c43e587eb0ffa 0xf456482d113ae)) (q (w 0xdfc6e18ebd043e 0xbc41ca83970722 0x2efc2b3415b829a 0x2b220adc14d02b6) (w 0x119c3b3421f8076 0x150c14982230c5a 0x266c4948a270c9e 0x19c433e8b7710c2))))))) (q (q (q (q (q (w 0x27b2168c5050baa 0x18ac2f38635047a 0x275433a85c50a86 0xb444d4899f10ca) (w 0x26c434885d50a0a 0x3842168c5f9135e 0x171429d83231aa2 0x217c5b689270d22)) (q (w 0x25144d28e851332 0x32e416889a111a2 0x14d471d82a71c42 0x1ff45d08b330e5a) (w 0x33c44e087cb0fd6 0x87c4eb8c591022 0xe441bf8ebd007a 0xb460a68395072e))) (q (q (w 0x23d4132805b0531 0x1f442f386290c56 0x1fcc19f89b90f72 0xa9c7cd8b370fd6) (w 0x17e431985c519a2 0x24944918bd50ce2 0x24b44948927123e 0x17044e0429981ee)) (q (w 0x218432785410956 0x14d43e5867116ee 0x275c3f5869119e2 0x59c6998b3088cf) (w 0x10447b28531026e 0x17144e08c8f1c42 0x267c432892d1fae 0x17e434884671352)))) (q (q (q (w 0x1fac38f870d072e 0x14d4408872d13ae 0xb44165829919e2 0x5341bf8391072a) (w 0x270c7108cb888cf 0x12ee29a89d70ffa 0x220c31c858b18b9 0x14ec1918e211042)) (q (w 0x2db449389c50d22 0x2694742899910be 0x119c4d088d1128a 0x14d471d82a70976) (w 0x316467887eb1666 0xb44165829913ae 0xe541cb839106fe 0x19e44f64299829a))) (q (q (w 0x23cc3588c570a0e 0x233c44342d18782 0x23642fe85fb05a2 0x17143198987129a) (w 0x1efc0e187fd054e 0x10d42f342d19dd2 0x1efc315828905a2 0x3ba431985c513de)) (q (w 0x24ac4ce85671746 0x269c4d589a3132a 0xe441ca815b0532 0xe34564414d829a) (w 0xa6614983a882b7 0x1a4432a8f470c9d 0xb462fc89af1362 0xf821d4c57d1d3d))))) (q (q (q (q (w 0x38f2233c3cd0602 0x28bc1f183e70796 0x142c13c849a8977 0x226213ccd6513fa) (w 0x228c74d881d1e02 0x141659588150937 0x20dc63d8c691035 0x203c5a1450b9076)) (q (w 0x25d443c891d0782 0x37c0ba885c8a77 0x32a425b8f011842 0x7b45638b790a16) (w 0x126c38686f10ffa 0x37e595871f13ae 0x1412285c2fb0a3d 0x67c5b840df81be))) (q (q (w 0x22244b288ab107e 0x172c13c80df125a 0x226425b8baa81bf 0x2cac4518e9b103a) (w 0xf040cf83b08a0b 0x224c5fa88a28a3f 0x3eac0fe85848a87 0xb622b3c871109a)) (q (w 0xa6654282991f2a 0x162e43081fd1109 0x150c2b382990e3d 0x15d475e85cb04f2) (w 0x3fb41e78239069a 0xedc17882bd02b6 0x5341c683e307ce 0x229424d88aa82b7)))) (q (q (q (w 0x170451584e68533 0x35429a8137180e 0xa7a06ac96f09c6 0x59c0fa80cf036e) (w 0x37c06a40cf9a4e 0x172c13c82991a22 0x2cc41e087fe81bf 0x228c45388670c66)) (q (w 0xe3645288ab1126 0xf040cf80a70c01 0x9dc75a8eb917aa 0x2fea24dc2f1061e) (w 0x135c5518df117a2 0x8cc22587af09af 0x126c1f287d90586 0x3af41ca83970722))) (w 0x24dc5cb04f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,59485062437019639940388342522091995207),(21,4888615366931838530152137503785022),(29,12416442431),(30,824229107063308335),(33,7969898747490334834823),(36,120957890175124),(37,927820695726317583),(39,2535548817783202240660741470543901),(48,792727552393306248),(57,1835103),(58,1035929631335964806),(59,13651113095330943262770),(61,120960373178443),(68,75264487744119319828267208),(69,66498447197157976588845200),(77,122406174417886809864421391),(85,1582191371073917348503010435743750),(91,1040445877024596103),(103,127005875355807),(104,927837191354318991),(105,316950433269073898224575283262),(106,22655951748469417950137278426729726996659258523679),(110,69520060742900351029821599),(111,185597557002239847294814347178793790682237206362783791),(112,113810125070475),(114,131956429144110),(115,114910240563337),(123,516155),(126,282281160255261575416230772770),(127,8412728728487684751513),(133,95663820357678),(136,972878686863982745),(146,1302675),(149,1121523865061097589),(152,8620303888645783627377463232553007),(164,14462490561363849658374),(166,9150666050926625685598),(169,16175136941),(173,614090801823951567625353429086),(174,828762947421692051),(185,82209907469565501607387150),(188,7600761199081552584785),(189,990907380299702411),(201,313090353523238629498103626177190505603104),(205,123615100178952994481725446),(213,163425615864559321056148537350),(223,95669055742111),(224,1049465169229701263),(225,227057741840443),(249,1906700021816972425492386522808334),(253,10671497355),(264,80273610948643),(269,873790146729820294),(270,873792345753075846),(271,12416565311),(272,124804368777350),(273,14905419600110310195234),(274,873791246241448070),(275,873793445264703622),(276,873797843311214726),(283,107214464712872),(292,10847144907794660253702),(295,5570617367),(301,8523413684433464967302),(302,1035923583082487942),(303,1035927981128999046),(304,1035927981531652230),(309,116009685147786),(312,130870057148278909912268808),(315,810742502202245148),(316,1117024664487215311),(320,900821639964467334),(330,2170465435547780508135207559380998),(332,594273484366512382673844297758),(333,10994736874783114616842),(335,100615985447057),(336,11678351531),(337,11544125578),(338,11678343306),(346,1026919682966642856),(352,132506722107596),(360,4193041052453414041352769845756149384232763439),(385,16174530623),(393,9187564032778806075537),(397,1080963428250927248),(407,11289920813158069854226),(408,282270278373146871828672757766),(410,12215287987),(411,127005875232925),(412,12215279762),(416,2089335797133173826439968242941962),(418,1819518574713471015),(420,127243722429311588778786836),(423,932341339932188702),(439,136904768413846),(442,9187564020133684224177),(454,614090800864599253309589012510),(463,75263159416390583672053896),(468,66797763764725472429588540),(471,1414163272303001642),(472,1414163272303001626),(473,1414163272302936090),(474,1414162721943142426),(481,1612416766616059942),(483,1026942224498704541),(488,10603716638),(489,132503500611645),(490,74961997935707891241967775),(500,87421308977176),(510,14794739153262386675778),(521,16711819465),(522,16443408573),(523,1468216364308684806),(524,1468229558448218118),(526,1121523315976560841),(531,1013422628717961364),(533,1035941177416278150),(538,96768768688167),(544,896308694488260742),(545,37783396502000237560561704),(549,68009751991583457846370444),(550,1049431081818857606),(553,1247046469598402444111371694857565554346160134192789567779444947017800),(555,1486230763086635018),(556,1486246156249423882),(558,9150666051476381900975),(561,8117513261617339646090),(563,101166815223965),(567,4125806661722910743014263376384913609589063714),(568,873796744135131270),(578,9187559513234917884048),(584,38689906390261073732845630),(585,827043686533885356516693344326),(589,2765619114076063749018750673381998234553794591),(604,30226244894692669781499910),(605,9150620989641584779384),(607,98967925956720),(611,316946806048807612779791245329),(613,972861642084868232),(614,13651113095330943262802),(619,1026944424125579409),(623,1085494517279621265),(628,1080987069898670224),(629,12987016787981905813536),(633,185823102918674),(635,72846193301955953345216706),(638,136904768684201),(642,72543149947084032363061278),(644,1666466566462398514),(645,309519165923708230582120095758),(647,16443146375),(648,9187559539074112348340),(655,11585118260681968443421),(661,118760544583827),(669,594278924458841629461943402558),(674,297135835857880420980431011864),(686,995414826875084854),(690,1085468677347025052),(700,61147023406922231373257586619848196130),(704,123314123386407213708361757),(706,30575955900951595433905902655983837198),(709,702645112404189215),(710,247617025508219547944967749660),(715,959353042628714636),(719,12987052816778052313120),(720,2596388617443280787467614304813078),(723,38386042693122816755359914631568482326),(726,12282224794),(731,13651113095330338922551),(739,194620672491619),(740,194621209362531),(741,227),(750,16711983320),(752,8412728728488221728962),(767,132506655137993),(768,32340979549718945017839630),(771,7627077366491404415415201427030088),(772,13282196222757367775272),(773,123709353738286),(775,103916131229862),(777,16175128745),(778,136904701575337),(780,51990009038567735256424479),(782,72846377841457033391915177),(783,1117024664621465768),(784,1080992019110232232),(785,1117020816129196200),(786,9150666051479267508390),(787,11142315338119512449038),(800,13429788193594314162220),(802,16108069036),(803,15906611372),(812,8486322025256245641350),(831,9187564041576979701936),(833,16645005524),(834,101167352160422),(835,10201063448),(842,4563859111255079386727093814100024),(843,96218408771726),(844,131957033476281),(848,1117019159076413545),(862,233105055793214),(869,14351864145614343323654),(870,14057252220474607173720),(871,14499438098204019736582),(872,10671571097),(873,14647012050793696149510),(874,14315123789751604543522),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,2332742054721694262400277683683342),(879,13577366650333239574576),(880,1040456872140914830),(881,10588710347877613092878),(882,3547451),(883,123151745146923),(885,1008893188419584033),(887,70428415436174596618125454),(889,1121528813870317751),(890,3318039),(891,927820695726727249),(892,1035926882221416550),(893,69520208325863988654358696),(894,3318043),(895,9187564041576979857602),(896,127005942538409),(897,3023135),(899,10551974491763392094230),(901,1121523862846480534),(902,3547423),(903,14499591230488700059682),(904,14647165183078376472610),(905,126034796609696959604080660),(906,14499591248083033849922),(907,96217939001483),(910,3350823),(911,237503102304318),(912,3186987),(915,114852675792886373519163437),(916,87421711663243),(918,3449191),(919,166584602312766),(920,98967925784622),(921,1080943079298834479),(926,3187043),(927,3219787),(928,1035943376841785478),(929,41376927422658410936198717563786805270),(930,38689094494807957900247062),(931,1035941174060408966),(933,3547447),(934,247605237042488134778759692312),(936,11585073225236054728730),(937,1008893736967520352),(941,27586958531725566733702461551460960173513735553030),(942,13208413748962376736809),(944,80273610948709),(945,14647165200672710262850),(946,13097638698481107927106),(947,14942313105852063088706),(948,711649014735487006),(949,1035908187906162790),(950,80273610948722),(951,15052993570294320398402),(953,1837511533753065478),(954,75264044963703209563013262),(955,1080944184179867760),(958,3383631),(960,3481935),(961,3514703),(962,716157562702053434),(963,3187027),(966,10671562894),(967,1044962122311065775),(969,702641815480746012),(972,86441664338046867269173273),(974,1008875043591921760),(975,1116972981198831736),(977,80273610948714),(980,316946806196426614562297086022),(981,815238954265763984),(982,8486326530506415587462),(984,1040432681274695830),(985,7379494858986439647366),(987,132506252288153),(989,127007486197902),(990,18136064262251954405949466),(991,3481963),(992,7158124910807975280774),(995,307042983687456028022492430370),(996,125903880405126),(998,14056981996249687916592),(999,1117019159009247337),(1000,3481969),(1001,136355079839911),(1002,13577312604388663763017),(1003,972886384183664778),(1004,103916265373852),(1005,2353044269853599608671035514503206),(1006,3449203),(1008,16711999657),(1011,549957784193497929607120731413282958934050),(1012,94905289007684416478355482),(1015,2535600817311215543840439949131810),(1016,114363102478407),(1018,8412728729038312980637),(1020,74962293182703809416749256),(1021,74962293182703809416757448),(1024,828754701017391134),(1026,113812541137055),(1027,616566683599825468033165025479),(1029,4169401060405654708286),(1030,3383667),(1032,230906032537662),(1033,111225640025575111036100625),(1034,38689094494794762149871630),(1035,12322934001327489499150),(1040,2454431560583041301546289728946210),(1041,6715331001493094449206),(1059,684627416971264024),(1077,127008962789574),(1078,788217355763310608),(1094,37783101309054662612598832),(1095,123708346933398),(1110,74960116147105199498666038),(1111,10067058759),(1113,123709555024025),(1115,80273610948666),(1116,14497234967),(1117,66497856833793073716871316),(1119,927821796849270862),(1121,15369437304),(1123,10671472667),(1124,815237854552817804),(1125,990879339733221515),(1127,11812577437),(1129,1085492869623152834),(1131,66498742214450520209424524),(1133,123708816728209),(1135,98967590600828),(1137,11677458478),(1139,86441664356074460052430873),(1140,72543814313632103021019278),(1141,851272699154243614),(1142,74962293182682366792278184),(1144,96218408689806),(1145,114852675792881974466011165),(1146,13577348635934797389872),(1180,13614273655877214765116),(1238,8264925050529462878257),(1241,1026942225639678146),(1242,113813011112078),(1243,91276186993368266130579473),(1244,3383655),(1245,3383583),(1246,5387070839946763231283),(1247,2941231),(1249,9150621011629736509529),(1250,9150666047626010296409),(1251,932357836364963985),(1252,3449209),(1253,36574286196933771584536624),(1254,1026940025743884441),(1255,16644874357),(1256,13872496542763753201752),(1257,69520909405721580576882834),(1258,8321884203),(1259,227057741840446),(1260,9150670557827942449320),(1261,1878064824006098994),(1262,8560329705972183711912),(1263,38690090862203211029659704),(1264,8486475167436664848534),(1265,38689205319405182097276960),(1266,316949223900487379383126261798),(1267,36574286196931022469922886),(1268,15503646889),(1269,8855148803293056737310),(1271,3481959),(1272,316947410622438425180156444710),(1273,1697913690944749606),(1274,8412728729038313029826),(1275,316949224232528776009104212016),(1276,100617260548153),(1277,74962256293719262832951494),(1278,127008761307302),(1279,1026940026280878283),(1280,8412692695292820635790),(1281,113812541005919),(1282,103916131229846),(1283,8412670175645416308881),(1284,91277699689437103546294314),(1285,2454451367624186462040841685164049),(1286,235304079048766),(1287,1035946673833361558),(1288,1040445325188653191),(1289,1117019159747502185),(1290,127008089776263),(1291,8892326058356624605360),(1292,91280319559469721832374286),(1293,932354533937168400),(1294,100615985512590),(1295,127008090218643),(1296,8523422699330777702594),(1297,14020088512500382261301),(1298,74959230689866219717902383),(1300,109962371203209),(1301,14027399318),(1302,127008090218646),(1304,8523413689381267292294),(1305,38689094494803559316799526),(1306,3689767695142089195538),(1307,10551974489564368805902),(1308,1085497268139466959),(1309,136904768422041),(1310,1026944424058912962),(1311,123709018415257),(1312,21270183533375360128731592733323919392),(1313,132506252411087),(1314,100616455241874),(1315,113811198828698),(1316,824246152782233734),(1318,3514721),(1319,125909182128248),(1320,16174735529),(1321,132506252411081),(1322,3449143),(1323,91282385702865980080119822),(1324,96768768655499),(1325,3416379),(1326,2580767),(1327,80273610948732),(1328,1008886590141939808),(1329,716158662817660986),(1330,103915929870492),(1331,12349505692),(1332,8412728729037776216258),(1333,127007553347786),(1334,15101296793),(1335,38689094494794762149904406),(1336,101167351849095),(1337,3481903),(1338,11437814525719537303574),(1339,8412728724089973891266),(1340,64080595611984007657504902),(1341,10588710352276196474902),(1342,819735405792378934),(1343,96217939026059),(1344,1026919682631073959),(1345,247607957310063223079140941863),(1346,3547439),(1347,1507377),(1348,792729753295634571),(1349,11745468573),(1350,3416445),(1351,3514655),(1352,136905573728409),(1353,113810125045899),(1354,1026919682966675598),(1355,14315123807345938333762),(1356,932341891634380959),(1357,87421711753363),(1358,8412544056711290527883),(1359,14496743571),(1360,824241204979908742),(1361,1597590),(1362,932341340804694166),(1363,132503769120943),(1364,11437499272096421175334),(1365,15369625702),(1366,1026940026213752974),(1367,13208386729564038815782),(1368,38689426680315922522431502),(1369,127007553347726),(1370,16644833409),(1371,1085494517078286505),(1372,136904298651801),(1373,16174776493),(1374,1008893188419747873),(1375,995414277253963912),(1376,62871780463815627174445190),(1377,68917073707744516361486534),(1378,118760745910409),(1380,11678236735),(1381,10603716655),(1382,954867036932235413),(1383,927837191353917486),(1384,4722789853673566847002),(1385,15503745190),(1386,8892344067255361183910),(1387,13208413754460270542886),(1388,14832828614),(1389,1117005967889727583),(1390,15638012054),(1391,1121530463808970936),(1392,121508115734677),(1393,13060772240176380764199),(1394,711631969956159518),(1395,86868331618334),(1396,1008869545362612320),(1397,8486326528305781686415),(1398,136905640829109),(1399,127008760782983),(1400,923324245609709708),(1401,38690090808160015501213752),(1402,2028404386284037923462673126735878),(1403,1080926589241925649),(1404,100617059377294),(1405,1035914786183626779),(1406,16711983288),(1407,132505715417264),(1408,309521584070648513799190675530),(1409,1035929081043280006),(1410,2535600816102068336287974356025400),(1411,96217939001489),(1412,4722722293080878473238),(1413,1116994424628682904),(1414,7158165463547197513866),(1415,132502963200105),(1416,1085469226834428073),(1417,14497112214),(1418,309521584107519482296520900664),(1419,8486511180284925698087),(1420,1121528813870399654),(1422,316949224232528776009641082936),(1423,11677458487),(1424,113812742193233),(1425,8523422702080093708430),(1426,8486331036855224877224),(1427,1085495068377850032),(1428,2028448957264014187361744988487686),(1429,927828394320977935),(1430,644057631560024080),(1431,13872496542762679066649),(1432,1116979576859156510),(1433,3416435),(1434,3088755),(1436,11585118260682304167978),(1437,2596448045819016551326959614181398),(1438,68917073748277462763585693),(1439,91277847263391892178780174),(1440,1040445877024710791),(1442,55617118538808251510825103),(1443,977373487780929670),(1444,1630414672786972770),(1445,13651153631026661179442),(1446,4564057206447332929401241392496780),(1447,11879669898),(1448,927837191353647150),(1449,4722789854223926640666),(1450,9187559539074112323751),(1451,132503500562588),(1452,911196409776455580584258174992),(1453,16711884895),(1454,111225898279992691517685777),(1455,38689094494803009225408526),(1456,8892357580805304344770),(1457,100067236364351),(1458,9187559539074112315559),(1459,13208332681418425950255),(1460,3121467),(1461,113810125013127),(1462,13651707639209487368242),(1463,8264857500385557954656),(1464,38688541092472550863355921),(1465,72846488503903778604712080),(1466,13023977843318680387640),(1468,927828395126538267),(1469,113643491664804369251631160),(1470,1666466560019808306),(1471,1080950782457413659),(1472,111225898279992692725645329),(1473,8264843959344266731547),(1474,871548477895258300936769241117),(1475,11142477469355365228586),(1476,13577366650333306880080),(1477,37222562414920511100912505753277169711),(1478,114852565094406983399596124),(1479,8412661165696778182803),(1480,1116991675178483829),(1481,13577312604388730871887),(1482,38689574254271261716135983),(1483,97318524043280),(1484,98967590600818),(1485,103915594293390),(1486,8486322025257252274310),(1487,8412728728487013326993),(1488,3416427),(1489,1116991675178483832),(1490,761188061149233288),(1492,309517654397566396361548759069),(1493,594258975374820855939447635982),(1494,13355924648406880313355),(1495,927808051544481870),(1496,8412728729038245978306),(1497,1026944424595808450),(1498,1085491220020134095),(1499,12416393279),(1500,14020088508102268911676),(1501,8412728722990328021142),(1502,123708951306390),(1504,14094229639),(1505,1026942225169875094),(1506,68915929865480813361356946),(1507,124806650757288),(1508,7158129430351393734795),(1509,827009234103651465859982557263),(1510,14496882823),(1511,74962293209726508034818248),(1512,1026944424662892738),(1513,115462613680263),(1514,98967590600762),(1515,9187505493132019597506),(1516,13688060629973029552184),(1517,8412526042313250930856),(1518,6288294709540321106910483858055195),(1519,1121523865866666196),(1520,1026944424931295426),(1521,12215238719),(1522,136903694680169),(1523,75264635363109006095352008),(1524,1121515066820534441),(1525,8301967189356127182993),(1526,932356186829086879),(1527,1085491219147604166),(1528,1482928),(1529,131953543463056),(1531,11437499272096421175318),(1532,779209057533853835),(1534,1116996073896181912),(1535,8892357587952331268290),(1536,136904768684244),(1537,87421711687819),(1538,153825742750172195952898288667683769876514),(1539,15101264077),(1540,59489240974920005169863324911066726422),(1541,87421577486478),(1542,10671513742),(1543,74962256293718160435437736),(1544,1507501),(1545,15101296841),(1546,819754099772031039),(1547,3651272011421216802537153266958383),(1548,6715398548333900587023),(1549,614072667493867892439263985720),(1550,123709823754385),(1551,6789108968389319221384),(1552,37783396492988639521259576),(1553,38689205319407381657403424),(1554,136904298872982),(1555,11437526291494759424041),(1556,11585037196439035723823),(1557,13356005721448725102666),(1558,109412682498185),(1559,109413823348873),(1560,1121528813870252208),(1561,8412728726838417309849),(1562,113257818792014),(1563,1085495068847743184),(1564,1067478468093370536),(1565,684626314707550241),(1566,86441664356061815668711446),(1567,5829873772406635765784),(1568,62871522110316104501043340),(1569,127007687565462),(1570,12282306705),(1571,114363102093451),(1572,10671595662),(1573,100067303432255),(1574,1117020816129056918),(1575,126456119541919),(1576,1000289707918863523600560095266),(1577,12349415569),(1578,1035925232752582790),(1579,1630361895557636173),(1580,228707009282110),(1581,316950432568012044583183843357),(1582,38690238436163497690366014),(1583,6789090952341408063623),(1584,15200693646216236204092),(1585,12215107647),(1586,72846340929890705251491855),(1587,16711647415),(1589,309517350763951759375514943502),(1590,2596448045819939095722619451408464),(1591,96217938968711),(1592,14497235079),(1593,114363102478471),(1594,96217938993287),(1595,8855085706165807865899),(1596,1441849),(1597,79172958330896),(1598,1085491219147604103),(1599,15975159621249294188566),(1600,8486475166888452751554),(1601,14094483545),(1602,75264635363109006095425736),(1603,136904298954960),(1604,36574286196931022201487422),(1605,8486331036855090659496),(1606,1026942225639629000),(1607,13208413754460270772294),(1608,950360688727310483),(1609,67705712670180088998838368),(1610,1040455771153162409),(1611,1121530463808970968),(1612,115459392454791),(1613,1080992019110232231),(1614,1049435481946030249),(1615,8597218685024296616130),(1616,10671562899),(1617,127008089751687),(1618,12214329375),(1619,810742502202261534),(1621,594278926414552331282430550159),(1622,4722789854223926706202),(1623,38689205319407381120532512),(1624,12349472829),(1625,15101239504),(1626,39881403772272812523642107748271136815),(1627,127008090243279),(1628,114856808336458836974968934),(1629,12282224774),(1630,10671538315),(1631,316941062728683098577054122001),(1632,1085466478122352670),(1633,86441110967250403264249873),(1634,111225787599529900205940815),(1635,136905573990583),(1636,8265069165717538734161),(1637,1026944424931360962),(1638,8486475164689026793555),(1639,132505111461993),(1641,1486230763086635051),(1642,828762948696940713),(1643,69521536635568978170282178),(1644,1441853),(1645,499761),(1646,2535600816102142132265419658395682),(1647,132506721845420),(1648,499769),(1649,466993),(1650,1013422079767593006),(1651,14496096279),(1652,8412670172896100368519),(1653,8855477588061859463312),(1654,1666466560019808338),(1655,990907377078362251),(1656,5030631862442428786982154953801784),(1657,87421241925767),(1658,8486475168537720193218),(1659,10671472775),(1660,10671472663),(1661,2535581007851665260734022372622370),(1662,15200662114420969373776),(1663,1080965077316993168),(1664,1507389),(1665,132506722107595),(1666,37783101309060161110409278),(1667,15101263965),(1669,101716571013289),(1670,74962256293719262833090758),(1671,684626315311325215),(1672,5829873772406635765791),(1673,113810125013137),(1674,1080977169931051089),(1675,14094033031),(1676,711654511353274393),(1677,1765467133854670854),(1678,7637780809464249835658),(1679,127008760471591),(1680,123615100291544634567647238),(1681,118761349963929),(1682,8597155617034575487126),(1684,114363101438023),(1685,8855148809893817745441),(1686,113652604392412726822567977),(1687,8892357587952868163778),(1688,8264992619920727711840),(1689,86441664356061265778647062),(1690,14020088512500852293692),(1691,15200693644017212915800),(1692,16174776465),(1693,136904701657289),(1694,132506990485680),(1695,132506722107537),(1696,1085495067505197165),(1697,63144374267366975972841018894749884426),(1698,13652112894998512156756),(1699,113810125045905),(1700,1026924630164873355),(1701,136904768422005),(1702,16174743697),(1703,9150670554525783679148),(1705,2150183021712667094620374800023562),(1706,127008089825415),(1707,132505044336841),(1708,10671595670),(1709,136901815623856),(1710,596757225045801650684908077250),(1711,990911228590743706),(1712,15906242733),(1713,824254949143756935),(1714,127558852821199),(1715,9150436333258219126812),(1716,1121521666105114818),(1717,8486321992267675230262),(1718,127008090022023),(1719,16711549081),(1720,8412728721890614984857),(1721,136905372664009),(1722,16711647385),(1723,136904768684185),(1724,8412728729037172129949),(1725,101167217901725),(1726,819754099772031030),(1727,113812742193227),(1728,8744783628215627874498),(1729,10671595667),(1730,1121515068766748853),(1731,50183245458722480125916783429280833583),(1732,921139219441970303187357958226),(1733,108207753123015370616922210),(1734,8117513262163739984015),(1735,14353233284987550974036),(1736,8892357587952868016281),(1737,1121523863249158325),(1738,1085463728873414798),(1739,8412728728488557273282),(1740,932356186829086859),(1741,896312544523829383),(1742,96218408665226),(1743,1044962122311000233),(1744,936862535235526815),(1745,123709823770769),(1746,11812544665),(1747,11342651537),(1749,11611119761),(1750,12349513885),(1751,9150287705671201398812),(1752,851280396406726710),(1753,990895282651816076),(1754,8597119583838369095820),(1755,1049465169229701254),(1756,127005338452137),(1757,614091105752709613889171071176),(1758,66498447057536491931697290),(1759,72846340947976033335263408),(1760,101716369547318),(1762,6715263404610951700495),(1763,914328042880680078),(1764,11812577451),(1765,96768768712870),(1766,12349415561),(1767,1085468127053725742),(1768,11745353863),(1770,91819892392071),(1771,15101198425),(1772,1040432681274704047),(1773,309519165923766777377276010522),(1774,103365838463119),(1775,1080963976731164735),(1776,16711549097),(1777,711637468185468958),(1778,15100256345),(1779,7969813177447140343862),(1780,15100223569),(1781,7969939295830436675730),(1782,1602473784304346536324238242103311),(1783,1040455770549117063),(1784,8412728724089973784721),(1785,8523269561548874842287),(1786,9187577558973266985127),(1787,9150670554525783654568),(1788,12416573609),(1789,11745239101),(1790,1121528814205984944),(1791,96768768688143),(1792,1896078671618916402),(1793,136905372663977),(1794,72846193360509896266252482),(1795,250478231065198216675536470978162533335071),(1796,8892357580805304238225),(1797,62569069330520607659778214),(1798,16711606448),(1799,1117024664621359272),(1800,13355929156955920621615),(1801,1121523315976298665),(1802,136901480038566),(1803,8892344068353730928655),(1805,1117024664621293736),(1806,12282355881),(1807,5829855740962542395422),(1808,15101264029),(1809,8264843959342521901081),(1810,9150233644879191466009),(1811,1121498023584841758),(1812,1080981022584717456),(1814,74962256293718159898493070),(1815,136903694672022),(1816,1103483076057931942),(1817,136905574064311),(1818,101167352152230),(1819,136905372336297),(1820,136903292166328),(1823,68916298863415429503811720),(1824,1085467577835462710),(1825,8855364996965891448886),(1826,819740897712529435),(1827,819754100107386934),(1828,1026944424931434690),(1829,1013429225384230936),(1830,716156463526002742),(1831,7600878300365559554063),(1832,1121517817747185848),(1833,87421443252359),(1834,13087727775),(1835,132502896500799),(1836,851277098341736590),(1837,16712007861),(1838,128106460790951),(1842,130303940485286),(1848,8412526040113757872262),(1850,69520208325863988520140968),(1851,16175112368),(1852,16443400372),(1854,927820695726858321),(1856,75264635363083714307678375),(1857,564556274700693874521679208582),(1858,131949516464240),(1859,75264635363083714307678358),(1860,12349464745),(1861,9150404784419448447030),(1862,103366442475689),(1863,62569364469414189308428422),(1864,113643749955257346237980728),(1866,1012654900665982928595003260938),(1867,101167352135827),(1868,12349415591),(1869,8855148803289835233310),(1870,1040432681274720431),(1871,37783396492988639789695036),(1874,1121531012960420020),(1878,16711950544),(1879,121506236194840),(1880,14497218655),(1882,98967590600810),(1883,1026919682631098536),(1884,927840490828922958),(1885,8486430115490425069607),(1886,11677712430),(1887,75264524642109965081100456),(1888,316944992290999183177706496014),(1890,16712081577),(1891,1769667),(1893,96768767647783),(1894,8412710711890152063111),(1896,100059182391339),(1897,1008905284121591904),(1898,702645114417979425),(1900,792729753228730503),(1901,1008885483583037465),(1903,1035926881885814886),(1905,13651108582381641228307),(1906,132506722099345),(1908,1909594969065898043),(1910,87421510344839),(1911,8265069139324829949967),(1913,1000293334991506301463919132706),(1914,1035886192102858791),(1916,109412398870107956040917039),(1917,12617900177),(1918,13825065023),(1919,12617883793),(1920,309519165923775795572653817873),(1922,122408351372412926619615298),(1923,123315045737123898500644930),(1924,222109000056931),(1926,10847144907794660253719),(1927,123617129618052973334986786),(1929,63145794043468081231188187460934246448),(1930,1914089222441812010),(1933,114363102011531),(1934,117570471193471488694116358),(1935,9187564043776405405867),(1936,37783101309056862575353898),(1937,123709555335313),(1938,8412728726287990104209),(1939,8412728714190879137937),(1940,11437733509854981972018),(1941,12147990681),(1942,232750863449850680044907839502),(1944,117570471175457090184601610),(1945,68917073730263064254103705),(1947,896375582583995310105178890287),(1948,8276119424661462350836712159436845),(1949,72846488431829688402452620),(1952,1427417850506677007530128195947216313386287135),(1954,16711647413),(1956,75264524628598617919791298),(1957,9187505493131415617730),(1958,9187505493131415535773),(1959,132506252443793),(1960,1085495068646301872),(1961,10588710347877613125646),(1965,96768768704678),(1967,9187505493132220924098),(1968,9187505493132220842129),(1971,1121528813870096557),(1972,5756032695184325312527),(1973,9187527987483609186358),(1974,1080987064529297504),(1975,708130115142863273691581767702),(1976,136351119769643),(1978,1693423836756484184),(1979,1121528813870317752),(1980,15571148995),(1981,6494015106405159256204),(1983,927827845304074318),(1984,38689869402176441069002778),(1985,995412625906122888),(1986,126456924520550),(1989,1080962878159519856),(1990,132506721951920),(1992,702614872076328991),(1993,108203104088588605979025455),(1995,708130114515660456140170567694),(1996,16712007833),(1999,94905289007684416478371869),(2001,16107184225),(2002,131948911910955),(2005,927828388549615631),(2006,111227005084638763425333278),(2009,8855364976073895190575),(2011,7600770206280807202849),(2014,127558852591655),(2017,9150418327107859185784),(2018,1116996073963004024),(2019,711654513232846881),(2021,316946805790553200696800821280),(2022,1116976276981882938),(2024,127558852329543),(2025,810742502202146832),(2026,648550235332927503),(2027,1116976278793887833),(2028,1116978477548707933),(2030,1080949679992873053),(2033,16711491729),(2036,711652313672720417),(2038,103916198355110),(2039,56826155056903920744022156),(2040,6789212565475876470904),(2041,101166680875153),(2042,851274898848587890),(2043,4178567614557488042317614990745622),(2046,75264635363109005356892328),(2048,16174653597),(2050,132506721910957),(2053,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2260842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c1878cd916a5 0x24b444489d511be 0x33c06f838d0936 0xe441bf814d0a76) (w 0x56c10f8395072e 0x209a06fcebd007a 0x56e492891b1e02 0xf9417382b70fb1)) (q (w 0x37c12a845d07ce 0x26b478040df829a 0x25b44aa896f105e 0x3b4c29a8e20843f) (w 0x1b5c3f3438d9836 0xa4414583ad0c0a 0x189c16b81ed0d22 0x2ccc1bf813d0272))) (q (q (w 0x2054542870d0fd6 0x1c7c4eb8c590b0a 0x25ec4cd885d0ce2 0x4f676088cd1282) (w 0x56c09e8ec11a1d 0x20ea09ecb2b1596 0x4f609e8cb505f6 0x217c41c820301a9)) (q (w 0xf409e821e81ab 0x3b0209ecebd1596 0x267c496883f05f6 0x2cac14c80d5027a) (w 0xf42ef85cb04f2 0x3af406f83371596 0x534675839706fe 0xf2c60b8fec81ab)))) (q (q (q (w 0xe3209ec3e307ce 0xf409e837f0722 0x53419b8acb13d2 0x37c06a8dab1d7a) (w 0x37e28288a481ab 0x56e48e8b8b12d9 0x87e1ca83051be5 0xa6610f85cb181d)) (q (w 0x3540a6825515a6 0x4dc26b85be81ab 0x67c6ed8f2d0afa 0x20f47e283b71ace) (w 0x22a44b180a70a16 0x33c4ce8f7104f2 0x23e44d189890b96 0xcde4d5892b13d2))) (q (q (w 0x4461cb85510221 0xf44b983370299 0xa6219bc0d511f2 0x53419b80d5129e) (w 0x23ec01e897481ab 0x290c5298ccc829b 0x3b7c29a85c50922 0x8dc75a8b991722)) (q (w 0xa661bf83911836 0x18bc0cc84ef00f5 0x171414987e90922 0x31645d0871f0dca) (w 0x1714703407b81ee 0x2ccc338866915ce 0x147c453433798b2 0x64c19b88851252))))) (q (q (q (q (w 0xc741a683e105e2 0x1b945ab8c8b164a 0x64e1818ebd0e3e 0x228c1e083a900f5) (w 0x19c444988a110ce 0x7bc70b866280f7 0xcdc09b8a0e866f 0x1a4429a85f700f6)) (q (w 0x275c3f586711842 0x1ee75e8a0d151e 0x7b409b8c4d18c9 0x24740cf8d3303fa) (w 0xe361c88dac866f 0xcdc43c90011da6 0x28340158a8f10aa 0xc0c528803d1136))) (q (q (w 0xea4469402b81aa 0x225c45388ab0782 0xcde4498867113e 0x2f5413b8f9f1d69) (w 0xdfc1c8807b0622 0x1ee1818ebd0326 0x22144948f9f1335 0x64c688807a8327)) (q (w 0xea42df407b9d7a 0x1ec69c84e1076e 0x4445288ebd0326 0xc0c19b871f0dca) (w 0x313c01580d5189e 0x3b944b2407b9d7a 0x2540538c4d107e 0x34cc68c81ed026e)))) (q (q (q (w 0x24b44448865033e 0x2834547833700f6 0xac08880d50606 0x4f203dcebd189e) (w 0x3548008a510532 0x3af4627802b0606 0x12ea015c0d500f6 0x313c51290011f86)) (q (w 0x35401588f914a2 0x385c5598b2a8057 0x1b9c5a9407b811a 0x21e41e0819f123a) (w 0xf448e814d1136 0x17b4802413d9d7a 0xd3427783cf0a66 0xbc418e83e10cd6))) (q (q (w 0x2ccc2c2837906f6 0x53640a813718b2 0x24b44448f971155 0x1c1452d81928533) (w 0x24a4453819f03da 0x14b21cbc9a9110a 0x308429a85bd0ad6 0xa64338814d06fe)) (q (w 0x283440a8a8f026e 0x44403d8d11072e 0x1f6203dc303066e 0xf9c6208661058e) (w 0x34e418c84df09c2 0x27a409e811100f6 0x1ee06a802b019e 0x16546c38e7711a5)))))) (q (q (q (q (q (w 0xc0c38f8a85046e 0x40041c6803d1da6 0xac06789e900f6 0x17fc207407b81aa) (w 0x234c088c5910b26 0xf44b98989129e 0xc0c085807b01aa 0xae06a802b019e)) (q (w 0x1ee11683950ac9 0x38744ec8d611b9d 0x354015830b0596 0xe446e48bda819f) (w 0xb9c569821f1be6 0xc2c73b80cf04aa 0x322a015c0d50056 0x82440e40cf99aa))) (q (q (w 0x3566888c3f10ce 0xf7a09ec2391b39 0x2e045ac414d862a 0x6d47f7421f8bf2) (w 0x2a7a14cc22700fe 0x250467d433782c2 0x20143e04397919a 0x6445a3818c8753)) (q (w 0x126e29a88b888bb 0x19b225dcc030f3d 0x324210bc2170432 0x134c78d411d823a) (w 0x137e0178d9c89af 0x138e039854f1ad9 0x22229dcbb300e5 0x108420785931c0a)))) (q (q (q (w 0x14b429885dd09ea 0x340b4854f09c6 0x18cc4e5442180e6 0x116c57584a289c7) (w 0x18cc09887f28a87 0x273c2fc89d10b8a 0x25f44c28981131a 0x2f44672898912f2)) (q (w 0x150a098c53500e6 0x3400481310986 0x14c40398bbd0842 0x3672098c169084a) (w 0x1c09882530192 0x227c2d189588263 0x14c427a8ce884a7 0x340398bd118e2))) (q (q (w 0x22842d1895a8a87 0x25947d984e28acb 0x168c4ae895f186a 0x1cc29a8c1d01be) (w 0x138c4f08c7089c7 0x15942108adb02d2 0x150c2c98d63159e 0x24039813104a6)) (q (w 0x2f645b6413182d2 0x257a210c6b71d0a 0x358a271c8a50b46 0x28722b3c1690012) (w 0x29145758bc10aee 0x159c2bac1690012 0x15cc63e41318262 0x1616039816917a6))))) (q (q (q (q (w 0x18d642185a310a5 0x102400685931a5d 0x161412981690a86 0x159c2ba813100e6) (w 0x5a62e585f48263 0x4c609882590852 0x22fa1d4c0cb0751 0x25922a1c7690b46)) (q (w 0x12822b3c8ab0b46 0x1cc2a3852514ee 0x161603484a68aeb 0x1b9e54a8a890021) (w 0x1a3c20884ef1905 0x20344e48c8f099a 0x1adc3fe88031372 0x2e34378c5f90b8a))) (q (q (w 0x26344e789890e0b 0x1ebe4c0898512fa 0x1bc435747b992f2 0x261435b89cf1312) (w 0x1772357c98d0c66 0x168c4b047ff8a9e 0x228c2d1895c901f 0x203e40788a69173)) (q (w 0x22247cc4ef0999 0x8e452c48fb99ea 0x133459a89d09317 0x14d42a78adb0ce2) (w 0x19c438244cd80e6 0x26be5e885bc8e0b 0x1ca47cc8f90a51 0x4644fc49b18b7a)))) (q (q (q (w 0x1943f58aa116f6 0x1484647857b1372 0x12942ba84a10822 0x26a45e885c508b6) (w 0x1cc4a9899f131a 0x27924dcc5350262 0xde41be837f0472 0x15ec0328aa10232)) (q (w 0x15d425084110a42 0x1adc5e8845b094a 0x270629a813100e6 0x17145808d2913cd) (w 0x272e4c2897d139e 0x27861fa83f70941 0x14d44dc89cb1382 0x18cc63649b98bf2))) (q (q (w 0x1adc4be898d139e 0x1c0c32749c18bf2 0x80c046819903d2 0x15ec00c81370c66) (w 0x225c4a988510952 0x4c00b8aa31286 0x29dc4ff83f907ea 0x26e425584d11382)) (q (w 0x4c435d86b70bf2 0x1cc2a385510a6a 0x26244a785e083d3 0x7a6039854703d2) (w 0x27d44c689cb1311 0x15bc2dc84a107ea 0x1cc2a6853503d2 0x8e44f9869283d3))))))) (q (q (q (q (q (q (w 0x4641bc837d06fe 0x14846c680651542 0x129425085750822 0x1cc35b8bd108b6) (w 0x1c0e4f085350262 0x26e600980170eed 0x26e44fa8a770e05 0x266474289a10b8a)) (q (w 0x4c40f489811346 0x7a6039854d0a8e 0x46465c86cd06f1 0x36340328aa10366) (w 0x129425085750a42 0x1cc35b8bd108b6 0x19c44bc85350262 0x29dc4f089971326))) (q (q (w 0x26544bc8f8513ea 0x1cc2a3854d03d2 0xbac30541e98262 0x182e03982f105f6) (w 0x14a420d87af081d 0x15f42c985910ad6 0x1cc2de8ec700e6 0x182c3e646cd83d2)) (q (w 0x12740da806b1972 0x20d427a85290af6 0x16ec25584d114ee 0x25e476380730d6e) (w 0x11844cb8991131e 0x26544bc876b1762 0x7a419b8ec70d9a 0x21da0f4c13100e6)))) (q (q (q (w 0x15ec48d8f7f0782 0x2c04277848f08a2 0x171429a84cd13ce 0x203447c43378ce2) (w 0x193c3d487cb0822 0x1ac419b85bb0956 0x1c1431986f10afa 0x2b6c2fc85c50ce2)) (q (w 0x138c45c880f0ace 0x1cc35b81e90aca 0xe6428841e98262 0x29dc6428681066f) (w 0x321c2ee8ec70992 0x123e0f480730a9e 0x153c29485dd100d 0x1cc24785910ad6))) (q (q (w 0x3b1c47d448f83d2 0x16ec2b58c9e899b 0x1334202841317be 0x123c1298b5b1d8e) (w 0x32ea0f4c07303d2 0x7a60f4848f8262 0x340a266c41309cd 0x1fea305c7f90bb2)) (q (w 0x353a366c2c10bb2 0x4643d6837d05c2 0x190c6c680651542 0x12942ba8bcf0a42) (w 0x102c200859317de 0x153c2a686cd0c16 0x7a403984cf0262 0x355c2ec840e8233))))) (q (q (q (q (w 0x164c2c8856f0582 0x133c08c8bb51d8e 0x197208cc1e900e6 0x1d1a1bec5d90bb6) (w 0x16fc039457582c2 0x15ac64f8c368de3 0x4c378859317a2 0x4c412985750a86)) (q (w 0x32ec08c807303d2 0x2f4467a47038262 0x15d42a1801317fe 0x136c08c813104a6) (w 0x1cc0f4870309aa 0x1d042bb81f483d3 0x4c408c81e902ce 0x7a64358d0c8233))) (q (q (w 0x287c3eb822113f9 0x234c4fd45758846 0x153c2a68c8d0b96 0x129c1fb80690aea) (w 0x1cc5558a6b0846 0x1a608c85df0262 0x21dc7d98c6b1235 0x138c28285a316f2)) (q (w 0x14162b38b2b1172 0x150e00980170a85 0x1c0e29085cb13f5 0x1c1648d85a31125) (w 0x1cc09885431995 0x32ec378806904a6 0x147c48d40698262 0x26ba3a3c89910ee)))) (q (q (q (w 0x94c26d840f0b22 0x133c098854309aa 0x3dfa3d4c06900e6 0x37e06f85050b46) (w 0x2d443c786990f61 0x37c4292857b01be 0x151c38181e913fe 0x172c60985bd0a9e)) (q (w 0x1a408c80730d76 0x4c42a182530f52 0x103c20f8ad881bf 0x37c2dc85930b22) (w 0x4c403982530a86 0x29da06fc0690232 0x32dc763813189ea 0x1cc2e582790a9e))) (q (q (w 0x177c55587a900d2 0x1a624780df0232 0x240a06fcc950e01 0x46603488910b46) (w 0x118e007811308c5 0x1ca247c00d0a85 0x1416247825311a6 0x1f441b38d1f0c9d)) (q (w 0x2d2c3f187df0e96 0x150e35d86b70712 0x4142e786031469 0x2fdc3348b8d0c9e) (w 0x1d2c4068a8d0fa2 0x1fdc3f587ed0fe6 0x19c41c485430d26 0x2f4456d863508ca)))))) (q (q (q (q (q (w 0x16f429a854f0aa2 0x123c12980730d6e 0x18cc25581190652 0x172c378850509c6) (w 0x159c45c880f0e0a 0x18d41c48b048a87 0x14d42a7855115b6 0x138c2a185650b7a)) (q (w 0x22e437884ab0a0a 0x46608c80730ace 0x138e09b837f17ed 0x2eec006801702d5) (w 0x1cc261806914ee 0x14160398a7707f2 0x25e44c089c11311 0x15442a382790a0a))) (q (q (w 0x12ac29a85cb0a9e 0x4643788073099e 0x16f208cc0730b7a 0x94c51e45058a9e) (w 0x4640398593091e 0x2f441fa8ac28a87 0xdf42c885930a9a 0x5c0b58aa28acb)) (q (w 0x168e5e88567801a 0x15344c4894f081d 0x172c13c45cf8a9e 0x1a43dc85a28c6b) (w 0x153c08c85930afa 0x159431a80730aa2 0x4642a180730a9e 0x2b622a1c0730b82)))) (q (q (q (w 0x123c207843b0b72 0x1cc08c85910b26 0x3ad2129c54304a6 0x26042ee8aab0d5e) (w 0x29a411a822f0466 0x133c2dc857d1d8e 0x150c08c825300e6 0x94e04c850a8233)) (q (w 0x33ca1cbc633072d 0x142e08c848f82ca 0x3e122a1c0690ab9 0x26e44a189530d2a) (w 0x169c36687b913ea 0x7d409b81650a4a 0x1aec35b85710b96 0xe242be85350232))) (q (q (w 0x164c2e785511d5e 0x1bc42a180730a8e 0x157609287c88a87 0x4622a1c5431d61) (w 0x57c11345659406 0x168e29281f88ae3 0x3ac22d3c15116d5 0x150e2a180730a9a)) (q (w 0xf9a2b4c5690b75 0x1fa447e463584ea 0x18b2327c90d10de 0x9cc71b46af8c66) (w 0x1b3675f860d0be2 0x150e0398ead0a85 0x1f443588cdb0dbd 0x1bc63f687f3151a))))) (q (q (q (q (w 0x282a380ca6d00e5 0x3212382c5430956 0x17742868519196e 0x2f8446945198a9e) (w 0x1ea62a1807309b6 0x2cea3d6c1b103b1 0xfa433883290712 0x246453e8535026e)) (q (w 0x3b1c4a78aa31296 0x1aec35b800d0026 0x14a235dc11900d2 0x2f842b587af8876) (w 0x15ae2a180730b72 0x15ec21481b90eed 0xe24210870303d2 0x14d42a389ff10be))) (q (q (w 0x15ac4d887011826 0x268c4d089270652 0x1a435d87a9121e 0x4642e581250a86) (w 0x1ea44d2442180e6 0x1b72210c42112a6 0x27744bc89210486 0x1a448485d9045e)) (q (w 0x39dc1858ce50132 0x138441984070816 0x26044c2854300e6 0x172c210895912fa) (w 0x15ec0dc876c8843 0x264c0f487030852 0x266c43083890d2a 0x1a435b8911134e)))) (q (q (q (w 0x304c38085cb0c92 0x151c2a189ff0a6a 0x49435d856b1362 0x1bc20f4c0730232) (w 0x18cc2a184ab0d6e 0xedc49c86de8b73 0xdfc1f383e305e2 0x1adc31985b90d26)) (q (w 0x1e8a2dcc5430956 0x7e40fa8d170372 0x2fdc335813709de 0x1fdc3f5874b101a) (w 0x217419483890d26 0x19c42dc890d124a 0x46409280690d6e 0x1a560b28c988b73))) (q (q (w 0x4942bd81b90f3e 0x148c0fa46b78232 0x16e435b85778aee 0x14d42a389ff03d2) (w 0x1aec2b589b10e02 0x150c08c8073024a 0x1a5452f41e98842 0x464092857b0372)) (q (w 0x26c42a389ff0aee 0x1cc0f489530ad6 0x1f620f4c5430232 0x15ae1f383e51616) (w 0x4640fd850b0ab9 0x7a4203840b09ce 0x7a62a184210c92 0x130c2b28bd10a75)))))))) (q (q (q (q (q (q (q (w 0x10860f4854300e6 0x7dc0fc81650cb1 0x171438288ef0196 0x20cc5cc8d6512f2) (w 0x2624484897d1302 0x175c11782330bb2 0x133c2688421046a 0x464034807303d2)) (q (w 0x104c5f040698a86 0x153c76385dd0a86 0x1a42a789b100e6 0xc7c389406980e6) (w 0x5945b540738246 0x6541aa81348233 0x1a44eb4123831e 0x1b1435f89a4826b))) (q (q (w 0x10861c4885c83d3 0x14c2285ce650cc1 0x268a29dc033005e 0x35e22a1c6bf0d82) (w 0x25c41f455d94a6 0x215476d889a8acb 0x186476945779fd2 0x19661e58f448b73)) (q (w 0x194c34accdb1771 0x1ade31987cb0ffa 0xaa34ac6950dbd 0x90c5af402b80d2) (w 0x2fc476946bb80d2 0x1bc623d8dba8dbb 0x6fa380c4dd0b81 0x17745f34703856e)))) (q (q (q (w 0x70e03481c28e0b 0x1c4e23d84831b69 0x37823d4cde31149 0x26aa3dcc3a317d2) (w 0x1a465747c983d2 0x1e763ce896e8f9b 0x3ea3efc3051bc1 0x36ac76f47e3808a)) (q (w 0x3a223f6c6591fc6 0x17644ee47f78742 0xbb23fcc5d7045e 0x29ec0f547fb861a) (w 0x49c265480780d2 0x226425988a48997 0x203e0ff8018901b 0x20922a1c5430f91))) (q (q (w 0x1cba3e4c8350486 0x15442e0472f80d2 0x10a412b85f490d7 0x10a63ce897484af) (w 0x229442f813f1edd 0xbf23cec069121e 0x90c48748b98e6e 0x3db44ba48ef9322)) (q (w 0x5fc0e948f99f46 0x2046034881091f7 0x258a49ccbf317f9 0x2da469a49af986a) (w 0x1a40f549b18762 0x7be03481ee83d7 0x16c22dac0690b69 0x1a40f645b180d2))))) (q (q (q (q (w 0x7c603481f083db 0x16ba2d9c0690b65 0x1a424a45af80d2 0x125e0348496892b) (w 0x205224cc0690931 0x1a4611481580d2 0x27060348c209373 0x1d124e5c0691879)) (q (w 0x1a44ef474580d2 0x1c7e034871e939f 0x28324ebc06918b1 0x1a435e49df80d2) (w 0x124e03484928d7b 0x29ba4f2c06915a1 0x1a45e549e780d2 0x27b60348ba893d3))) (q (q (w 0x278a085c0690215 0x1a468249e380d2 0x27c603489f093e7 0x3222248c0690921) (w 0x1a43cc49f580d2 0x27e60348c5c8f33 0x3a7a4ffc0691d79 0x1a46564a0380d2)) (q (w 0x239e03488e69417 0x3ba2506c0691e01 0x1a47904a0f80d2 0x28960348b94943f) (w 0x3d02446c0691119 0x1a45194a2780d2 0x28ce0348ab0945f 0x32fa51ac06916a5)))) (q (q (q (w 0x1a47c04a4b80d2 0x7ce03481f294df 0x33c201ec0690079 0x1a458e4a7b80d2) (w 0x34e03480d29513 0x2e12263c069098d 0x1a45794a9f80d2 0x2ac60348ff69543)) (q (w 0x2902563c06918b5 0x1a47e54a4180d2 0x27de03489f6959f 0x3a92034c0691edd) (w 0x26a2568cadf0c1a 0x153c5214ad98d86 0x321c6b98be095b7 0x2b9e4a589850a9e))) (q (q (w 0x3612575c2eb0215 0x2b6c66b4af3873a 0x2bcc5cc8f6709b6 0x2b9c5ff85591c06) (w 0x2e6256dc94b130a 0x15647018af31576 0x2b6c4a5898517fe 0xf044914adb95ce)) (q (w 0x39d46454ae790fe 0x2c162a7869e9603 0x15ea58dc03104bd 0xe745ed4b1d89ea) (w 0x7041754b258746 0x39442dd41c185ce 0x3e2c36088de966b 0x2cee1d1839d166f)))))) (q (q (q (q (q (w 0x29aa5a1c09703dd 0x35a42ba4b4788b6 0x2d4e673849696a3 0x2d5e29c853f0edd) (w 0x7e40b2815f0ed9 0x146453b4b598e52 0x38c434f45198992 0x285c2e04b5b8726)) (q (w 0x2da6053849696bf 0x76a5bbcadd0c41 0x67c0f642c7858e 0x2e0609c86d896f7) (w 0x125478380590db1 0x3d4c0f74b858b66 0x4245944b8b812a 0x13e46214b2989fe))) (q (q (w 0x7d40d6876c971b 0x2e561418b989723 0x2ce05980ad0ed9 0x83c5d3c15510c1) (w 0x1db25d4cc031076 0x2e620a5c1510296 0xf341e581cb174a 0x20ec0598b588397)) (q (w 0x2ea40a58861041e 0x82c5d34b5982be 0x2e625accb59110a 0x4b40788ff3062a) (w 0x2e625d2c17d02fe 0xc540cb8ba78736 0x3c40ee89b3061e 0x252c4c28ba501e6)))) (q (q (q (w 0xd7c28a86829753 0xe6c1cf81970672 0x72c4a583151732 0x22140e280850106) (w 0xce61d08ba6838b 0x2ea404181c507be 0xbc0ab80290396 0x218408981b50eda)) (q (w 0x1db2014c8851076 0x221403c8159029e 0x2e6418a8f7a82af 0x2e940e983cd0796) (w 0x65a0abc88502ae 0xf9a0e2c1d51366 0x4b446441cb8672 0x72c07183151732))) (q (q (w 0xf3447d8ff281c7 0xa40ab80e30106 0x804430883b110a 0x2d644538205040e) (w 0x38e515840e8053 0x146c0c380fb08f6 0xf347f981d903a6 0x252c4c2830f0106)) (q (w 0x4b46298b9882af 0x3fd21afc1570672 0xd7c0c681d3008a 0x2e621afc1570672) (w 0x4b40e6814d829a 0x35ec5cc439f8672 0xe7c0c6804501d6 0x22140ab833906be))))) (q (q (q (q (w 0x229c10382011076 0x2e620abc02903ea 0xce40c680451e56 0x71c096814c86bf) (w 0x1db20a6c33906be 0x62407880650a76 0x3ea1afc187024e 0x14b21cfc18f1366)) (q (w 0x7742b6839f0316 0x20c1e68ff306be 0x252c4c2814d061e 0x81c100883b110a) (w 0x2ca0a6c1570052 0x2214106883b036e 0x53445381f90362 0x7e20a6c02902ae))) (q (q (w 0x22140fa81ad0166 0x83c10588a71076 0xa40a68861040a 0x2ce07681dc8053) (w 0x7c40a6c70d0e3d 0x236c5e88f2482af 0x25c44a58985035b 0x1fd42df435f8052)) (q (w 0xa44b8894b130a 0x11fc0d888d68adb 0xa44b88bd10a8e 0x26cc4308203114e) (w 0x20ec4c2894b0ada 0xc5c50b435f86be 0x178c2f989928adb 0xb645ae84970472)))) (q (q (q (w 0x258441d82fb0096 0xa42ca89708bc7 0x232607b89288d07 0x25c41af86830b79) (w 0x16442de435f8052 0x1ff434a899a8d07 0x15f446481350f96 0xa44b884ab0b7a)) (q (w 0x252c4c28df10a8e 0x82441d802912e2 0x23ee430835f110a 0xbc43b384af0ca5) (w 0xedc1e283e50446 0x19f433d8cfb0d6a 0x1f2c3fe86050c06 0xe2409a8aa1139e))) (q (q (w 0x269c01589111192 0x153c46a89491306 0x17042df85350afa 0x2214014897111f6) (w 0x26a44b0835f10c2 0x12be36089a8878b 0xe245448b231325 0x269c01589111192)) (q (w 0x1ad629a8861130a 0x2f5c23a84831699 0x3c8c6d18cb30d6a 0x12bc1e280bb09a2) (w 0xa44b8894b130a 0x82441d858b114e 0xf16430835f110a 0x15b45cc82c30895))))))) (q (q (q (q (q (q (w 0x3d3c69c8bf10b82 0xf144d0831909c2 0xd7c44282091076 0xa44b8894b10c2) (w 0x2a1454182d886bf 0x12c38f8a0b146a 0x16fa025c9491306 0x252c4c283c597c2)) (q (w 0xd7c01489710f6e 0x2ffc2ad86828907 0x25c44a589850906 0x63a241c35f0052) (w 0x15442b6c5bd15c2 0x8ac11880e70b17 0x25c40fc835f03ea 0x28fc1e246838052))) (q (q (w 0x25c44a589850d06 0xd7c0aa835f0052 0x1a0e0aa835e878b 0x170445980e7157d) (w 0x9c3d946b58b7a 0x23ee5cc8359031a 0x8b413e8acd0319 0x1ad42b0855b11f6)) (q (w 0xf8c34181f903ea 0x25c41e2833907ce 0x22ca1e2c35f0052 0xa44b8835f0aa2) (w 0xd642a881908ab7 0xf8c15e855b1732 0xd7c014897107ce 0x20ec0ff88848ab7)))) (q (q (q (w 0xce41ee830f084e 0x25c44a589851866 0x1a0e1af81890052 0x7fc41d839f173d) (w 0xf9416183cd110a 0x26140c4818b0d06 0x229c01489711296 0xd7c2ad8339078a)) (q (w 0x1ad626e8be08d07 0xf3444281ff1076 0x23ee453894b130a 0x1e0c54287cb0bc5) (w 0x10ec4ef871f026a 0x22142cd8d7914ee 0xc3c47b883b03fe 0x386c47d83e50602))) (q (q (w 0x1a0c2de85c10956 0xe9419c89a70d8a 0x26142ad8bb70742 0xd7c01489711296) (w 0xf1445384831342 0x74c0cc81568ab7 0x20ec0ff8095110a 0xc0418782bf11ee)) (q (w 0x4dc1e288a707ba 0x156c0bf8339176e 0xd7c1d289a70d8a 0x55a2cdc4831342) (w 0x7fc41d80f1011a 0xf344948885033e 0x1b142cd83e50586 0xe9419c8183134e))))) (q (q (q (q (w 0x120c4d0835f176e 0x156c09b83c5114e 0x26a437281928b37 0x12bc47b83db0e3e) (w 0x268444281ff172e 0xf9c1e288a70906 0x66402543c58b36 0x16fc261847f038a)) (q (w 0x23dc015859d1222 0x1b042b18c330302 0x3dc459830504fa 0x3cac4948b991352) (w 0xedc15e83c51e4e 0x166c1f383e305e2 0x25c44a589850ab6 0x120c4d0835f0052))) (q (q (w 0x12e2b087008053 0x27920e2c00f1791 0xbec4db435f8526 0x1b6a1e2c1df1596) (w 0x10445b44483855e 0xaf416180fa8ab7 0x178e19489268b37 0x1ae412183290fb5)) (q (w 0x1f6e3068f788d07 0xace15982ad0765 0x23f247dc09503d9 0x26de52b89231466) (w 0x1af21d9ca5d0765 0x1b044b24a3f8fa2 0x276e4ed89d69597 0x3642566c4d30cc1)))) (q (q (q (w 0x198a570c7b71af2 0x136407d46118c22 0xd4c6c94b4d810a 0x2e963df86bc96b3) (w 0x18cc360813518c1 0xbac58d82e6974f 0xc00081469637 0xe26085b28003)) (q (w 0x129a0a3c4b30b69 0x5140cd4ba98176 0x2a7a0cdc1ed03de 0x2f842de4a9f96ea) (w 0x2ec607b88fc96eb 0xb6416d8c770e65 0xf8c13d82b49767 0x161c3e6427b87ca))) (q (q (w 0x57c5524bb78d86 0x2ef650b85be9777 0x2f824fcc67113f1 0x10f46464bbf89b6) (w 0x150a21ec4a5094e 0x3d342a14bc18a9e 0x3a025e4c981128e 0x2bb47404bcb86b6)) (q (w 0x18ba5ecc51117a7 0xb143234ba5974a 0x2f9e63f871e97bf 0x20f25f4c32913c9) (w 0x7c25f9c8190712 0x2fd628f819f14ba 0x32c623806b0ddd 0x32c1c98d1d143a)))))) (q (q (q (q (q (w 0x11243104393845a 0x1bbe288869d045a 0x24a44cd8293145d 0x268456d89a6943b) (w 0xf425fdc6c10d7e 0x70c4944c1787b2 0xc4418b8b989837 0x7ce04a81f29843)) (q (w 0x14c230bc617089d 0x26cc50b4c23805a 0x30d6259888c9867 0x3d7a574cae912d5) (w 0x76246dcd7911b6 0x33244b74c3780fe 0x279c44d4c3d9a2a 0x31061858e76987f))) (q (q (w 0x24c2621c30f07cd 0x2ffc32e4c4793c2 0x313e25b8496989b 0xf9a62cca771e99) (w 0x1f6c4a34c5b8612 0x77c60b81568fb7 0x1f040358e8e82af 0x291c0fc8113006e)) (q (w 0x2fb4065880506c2 0xd45b547c187a2 0xd445b4c5d916e 0x3dc52381f900da) (w 0x31860658dc70196 0x302e0658c0b148d 0x30360658c0d18c1 0x1bc17680f718b9)))) (q (q (q (w 0x302c0658c0d05d6 0x2c7c77e83d10f82 0xf455c891c8f83 0x1ae407b8be30056) (w 0x29c403288b69573 0x7e41cc815d01ee 0x2faa58fc6b90056 0x2d6412e831b0bda)) (q (w 0x299c116860f06ea 0x246c45b81af00da 0x58c48e8c6707ce 0xe6407b815d163e) (w 0xf42d686b90056 0xf444718bb10d72 0x1f045d8406d8f82 0x1c2c3d8839282bb))) (q (q (w 0x2bf468e86e702ce 0x1ae457c802b0732 0x1b41e880cb02ba 0xaa036c0f71236) (w 0x319a0aec6b91c2a 0x4545e281638c1e 0x248448c815d1c16 0xe6456480f71236)) (q (w 0x1b40ef86b90056 0xc0c1cc8bd2822b 0x57656486b90056 0x5745ea830107cd) (w 0xac1cc81150496 0x77c35c8ac901ee 0x1b40ef8c6300da 0x576652806c822b))))) (q (q (q (q (w 0x1ec41bc83510a21 0x2b2401583991d0e 0x77c181811502ba 0x2f62036c6b900da) (w 0x456015839904aa 0x4540aecfed18cd 0x12a208ac02b0732 0x129a125c3f507ee)) (q (w 0x319a1c9c4a908e6 0x2bf41398e71057a 0xf9c01a802b0732 0xaa1e8c02b0732) (w 0x1dd2239c22d090a 0x2bf4663869d0bda 0x2aca242c24b0732 0x2bf42428681140e))) (q (q (w 0x11cc125802b0732 0xd41e8822d04ba 0xd41cc8b0287a3 0xe641288cfe88e7) (w 0x584114447388e6 0xd45f880e913c2 0xac1e884730162 0xf9c15e8e7082c3)) (q (w 0x319c0b083d1988a 0xe6457e803508e6 0xe640ae41618056 0xe640b0815c88e7) (w 0xaf47f8415d8056 0xac2a78e2e82c3 0xf9c1398cfe890b 0x12160ae84848b5b)))) (q (q (q (w 0x1dd62688cb31585 0xe640ae85ad06f5 0x16b60ae8d130056 0xf9c622834d02c1) (w 0x5861cc868918ce 0xac1cc815d06f2 0x25439782d88f83 0x226c3e0882f135a)) (q (w 0x8e4242896f0b5a 0xac1cc815d06f6 0x1ee20aec10b007a 0x16b667f84858a9e) (w 0xf40ae89550732 0xac03681150216 0x1f061ad8e328e5f 0xf9c62282bd1d72))) (q (q (w 0x5744aa872f18ce 0xe6408a810b007a 0x257a08ac06d0056 0x17b43ba415d9596) (w 0xf44067855f16b2 0x316c63383e71e46 0xe641bc803515fa 0x4540ae88f91c2a)) (q (w 0x58608a854302c2 0xf464a38a771791 0xf44360895318b1 0x1ee4533855902ba) (w 0x8bc116811511f2 0xf4608a8543072a 0x30422acc5430229 0x2f2c307455f8732))))))))) (q (q (q (q (q (q (q (q (w 0x157c7c58c6719fe 0x15641e881610732 0xe645768df48abf 0x2d6c1a886ee8c1f) (w 0xe6419b860f1c2a 0x1cc42a78b5a866f 0xb2c19b82551bb2 0x1b0467f88f90732)) (q (w 0xf442ac83990abe 0x3fc208ac11502c2 0xe6470a81631822 0xe4434241618d12) (w 0x2e8c35f88de82c7 0x285c1888163066f 0x133c6238a430b7e 0x58608a8161156a))) (q (q (w 0x58c1f383111fe1 0xac34483991c2a 0x274a0b0c11502c2 0xd443858adf0cb6) (w 0x58e1cc83730666 0x2d840b385251581 0x2b7c340839915fa 0x33c01a87db0de6)) (q (w 0x192418c816306f2 0x2b7c64540cf8732 0x33c6ad834d06b6 0x3d9c73840cf8732) (w 0x58e1bc8c8b006a 0x58c7f88f671601 0xe6457e86891ab6 0x58c1888a8082c7)))) (q (q (q (w 0x33e067839915fa 0x10f4018811118a9 0x133c1be8a430b7e 0x58e067802b156a) (w 0xc412e81110b7d 0x58c7a887d3094e 0x2ad42678c4706fa 0x4540b080cf0056)) (q (w 0x5865fd89a8819f 0x33a0b1cab50055 0x7ca067c11514a2 0x1afc4b141f3833e) (w 0xc4475c425d8056 0x294463383e706ea 0x4544b2825d0732 0x2ed2067c0cf04bb))) (q (q (w 0x2fbc311856f15fe 0x3d4456a87d304aa 0xe441ca8bdb0732 0xac55a830b1cee) (w 0xc2c12e83e70732 0x326a067c115019e 0x18746df41158bda 0x324212839284bb)) (q (w 0xde630d86628667 0xf7a1cac5db1871 0x1e8a1e8c3150742 0x15666508e5303f6) (w 0x173a2afc3031bbd 0x101c33f456f8a8e 0x1a61ed80688b9f 0x28220e2c0130389))))) (q (q (q (q (w 0x1b24001460f87ae 0x186e07b8b7a8007 0x1f5a0a3c6c9028d 0x39dc619461d9d8e) (w 0xdf61be8bce8cff 0x327a340cec71901 0x45c23146859d8e 0x1bbe1ec880688c7)) (q (w 0x1bc2039c3b900e5 0xf6c5c546f18806 0x1bce10a8d5287b7 0x34a385c0f717e9) (w 0x1b0c56340d38d82 0x1cc635f8a408e5f 0xa623bac6c513ed 0x157c3ce42998462))) (q (q (w 0xfc61f88b288abf 0x2a7a0cdc3d90335 0x177404443d98d8e 0x1ade36086b68113) (w 0x87a3cecec717c1 0x7a453d421f8d8e 0xb4635f82d083d3 0x2ae2363c6c31709)) (q (w 0x2cec2a147d78596 0x201e3628a888fb7 0x1ca35dc3d70d75 0x102c37840738702) (w 0x238e1188ad08de3 0x2b3a4e9c6bf13f1 0x1a240f446c98d92 0xe841cd800a83d3)))) (q (q (q (w 0x1c591861c93ef 0x28c44fe8aef0846 0x26d46c084a48c3b 0x1c9e1df872693f3) (w 0x199237dc6fb14cd 0x170422486fb07ba 0x1ec0b185ff17be 0xcda1eec02b0a86)) (q (w 0xf8c1f283910622 0x1ee03d83dd0a86 0x26342078bbf0b2a 0x1afc4a985930b22) (w 0xe460b1802b0a86 0x1ea1eec2bb13b1 0x26244a7840f177e 0x164c2ca85910722))) (q (q (w 0x1ee0b1802b0a86 0xb9c553837115b9 0x34f46fb82bb17be 0x2f846df825d0bfe) (w 0x164c2c8894f06e3 0x150c03d830b1cee 0xdc21c8c1630056 0x39dc1c886bf12a6)) (q (w 0x164c2c8807b0616 0x1ee0b1802b0a86 0x1ec4c4894f11a5 0xdc60b1802b0a86) (w 0x254c4c6807b11a5 0xac2a183710d7e 0x190c330402b82c6 0x3f4c04b8ca680f7)))))) (q (q (q (q (q (w 0xc045cd83e482c7 0xb0c1628f3a86e3 0x24ac35f892c8723 0x190e37181f08b23) (w 0xdda332c05d1fdd 0x1a244618ff11502 0x4521bbc02b0732 0x1f045334115887e)) (q (w 0x15962b288aa887f 0x6ec633843f11f1 0x220a21fc02b0732 0x23e2371c8890d82) (w 0xdda37dc02b090a 0x1b8c1c686fb1822 0x10fe0158399087e 0xf9c15e87c106ed))) (q (q (w 0x12140158c670732 0x383401544858056 0xe645b28c8a8df7 0xac1cc8e990056) (w 0x38d23e0c02b08e6 0x29c3858879071a 0xc7448e81371136 0x33c70a837b161a)) (q (w 0x25d449a802b0732 0x121421f80e5007a 0xdbc08a8532863b 0xac1cc811d06e6) (w 0xc7412c8a611d2e 0xe64072803d0f82 0x456242843f0056 0x2b4c2388a711b39)))) (q (q (q (w 0xe6412a8e9d0f62 0x3ff45ad411d8056 0xe642888e1d06a2 0xac70a8115023a) (w 0xc7631989ec84b3 0x2bb45aa43518966 0xac08e83991bea 0xaa08ac11504b2)) (q (w 0xd6c373411d88e6 0x37d462a82e104e6 0x11cc00386891186 0xac1cc8c6707ce) (w 0x26b40ad4259822a 0x25d44b780cf090e 0x47412a80e5007a 0x56e242843f04b2))) (q (q (w 0x3dc053819f0c85 0x9cc14f889a84e7 0x21e46338a05026e 0x3c00382511d06) (w 0xe6434488c3022a 0x10fc01e891d02b6 0x8e412c825501ca 0xac0678485023a)) (q (w 0x9440ad8e8314ce 0x230c08a800f000e 0x47401583990d12 0xac1cc8a8704b2) (w 0xddc1ba8c66807b 0xac37d8311062e 0xd6c582402b807a 0x278c0bc89b8807b))))) (q (q (q (q (w 0x3f1c7118854819f 0x45612a85f481cb 0x7b208ec389139d 0x4fc4f3414d829a) (w 0x1f320adc90510aa 0x20520bcc207096a 0x318a128c205027e 0x53c60f42598056)) (q (w 0xa7e4e684ca84e7 0x47a170ceef1135 0x3cac55e436f829e 0x35721bac57706e7) (w 0x249a1bbc5131366 0x9c0fc437b8966 0xc1c1bc415182a2 0x16d42588f06860f))) (q (q (w 0xaa437943798b62 0xe361d883af00ae 0x106c5b085851aad 0x3d3426e88da8733) (w 0x29dc2c28a6a887f 0x11c62118cb70a1a 0x11ce44f889717c1 0x12166608da5194d)) (q (w 0x5c44b880f0f25 0x2672265c00d0026 0x17ec46c894d180a 0x194c2e885f90bfa) (w 0x18cc5c444dd8caa 0x6541aa818e8a23 0x20dc0ff88808a27 0x16c61498a348b0b)))) (q (q (q (w 0x1792308c3170c21 0xac4374025804a 0x1aea321c8410712 0x179a373c291013e) (w 0x30c2379c26f04ce 0x3b4a23ecdfd08fa 0x248a37dc353058a 0x2432385c9250b8a)) (q (w 0xa4c30747b19ad6 0x203e6bc85be8f83 0x212a46cc04b17c1 0x2a0c51a48db9aea) (w 0xa1422649ed9416 0x12d410789e2850b 0x6c47768c48889b 0x282651f8654940b))) (q (q (w 0x187c31184491485 0x20e404a88a48893 0xb2424081d88c3f 0x1b0c4cf42c9810e) (w 0x188e0258b748903 0x274a50bc7670fcd 0x4d43ca85af0c96 0x1b6c1df88708b5f)) (q (w 0x21ec32586b10686 0x120a520c26f10d2 0x120e35886530686 0x18fc66e833d0fcd) (w 0x3c1452084830c66 0x1a3c13786031e0e 0x21cc434887b13ea 0x1fac3e5857f0ce2))))))) (q (q (q (q (q (q (w 0x20443ee81350ffa 0x3c3c4374a418d8a 0x120c31f8a518056 0x14f42d48f071a5a) (w 0x1f2c3f587fd1482 0x21cc434887b026a 0x2942241c6710d8a 0x21a443d8871077e)) (q (w 0x29464e088869483 0x2d2c1b4810509e5 0x1b6c015833f10de 0x171c5d3888d055e) (w 0x20443a587dd1a8a 0x1a4474886050e3e 0x1e943c381350fd6 0x16a47838f05152e))) (q (q (w 0x160c2418a510a7a 0x21cc434887b0afe 0x21e444386710d8a 0x337419f87e68907) (w 0x1b143488e910c0a 0x1d9c520863f0ce2 0x274c3ee863d0ede 0x21a443d88111406)) (q (w 0x19c406986c510e6 0x14dc29e81350fd6 0x120c43c88870d8a 0x4d42d78d368b53) (w 0x1b1443c84830b52 0x2202241c8870ce2 0x16a6443867101a6 0x120c2d4857d14d9)))) (q (q (q (w 0x14d468385a88b5f 0x221c2d786431382 0x3ccc2de44838906 0x26c78445a98b7e) (w 0x16be14986270c1e 0x1cf404d86bb0b91 0xbd417c86d50446 0x16be1498ef90b5e)) (q (w 0x3c746908f390da9 0x289c59c836503e2 0x1af43df86e50e1a 0x2a1416d82410476) (w 0x22920f8c3d70e3e 0x1e7a31ec8ab13e6 0x62321c16502be 0x57c0b283e9041e))) (q (q (w 0x2a045e38b1887d3 0xe4e1c9840e8fcf 0xe4a3d7c7af0d01 0x521c9c4231556) (w 0x22da520c3cb079a 0x29460fb8717018a 0x2f52538c02b17c5 0x29ee32c8e131516)) (q (w 0xf8a31ac63504bd 0x3d9c0e0403d807a 0xf740e04a81856e 0x16c6a1871087bb) (w 0x17243158629042a 0x1cd439c873d0e42 0x9b42e885f905fa 0x27cc3df8a8d055e))))) (q (q (q (q (w 0x18cc35e89d7111a 0x1a34671865085fb 0x1b1435e87d10c66 0x2efc51e468d974e) (w 0x28fc2bc472191a6 0x18b414784428e73 0x180c2c6846918ae 0x141c1d189a70bf2)) (q (w 0xf345d389291732 0x2fc41f383e5076e 0x27cc34a82f104da 0x16542df84ab111a) (w 0x275c3e887bf151a 0x260c4a488c90d7a 0x18cc0b085a50376 0x20ea221c9a91342))) (q (q (w 0x2fc3b64507835a 0xac488458d818a 0xf6e09f83da8e7b 0x9ea51fc8c90e3d) (w 0x30bc07c4a839e8a 0x2a265d480bb07ce 0x3cda54fc70d147d 0x2bd436b82b30f4a)) (q (w 0x7dc0cc89e5064e 0x23404a808f114e 0x1f0416b82410476 0x260c4a488d5145e) (w 0x2a14149802b1222 0x1af43df8a3f0dca 0x30841f342b39192 0x22140d886d0954f)))) (q (q (q (w 0xa62555c9a90b0e 0x281432c8b99079a 0x2edc4d442999296 0x4943dc8299110a) (w 0x2aac4308541134e 0xa43e689e30a6a 0x34fa14cc8c915b2 0x2aae18c83e70506)) (q (w 0xe4401f8ca10ed9 0x2fc45558b990b36 0x26840fd83191a72 0xa6425584b30dee) (w 0x2324128403f890e 0x29c56c802b1222 0x11a42188a9684a3 0x205c2758b690a06))) (q (q (w 0xa6605384b30d92 0x40047958339154d 0x3c7444282991342 0x29340a281ed0c36) (w 0x277c40a8a8f0f06 0x29c12888610052 0x235456c803f114e 0x244446489831292)) (q (w 0xfe47b89290056 0x9463db8be11b21 0x26a441d82531335 0x26845368be10096) (w 0x24a44c2894b04a2 0xbec283856a8533 0x19f433d873905e2 0x16f42558535023a)))))) (q (q (q (q (q (w 0x26a44a488d50b7e 0x23244c2894b02c2 0x21840158911134e 0x23dc01f89710532) (w 0x5d41b543919342 0x337411d8aa104e2 0x1acc33e867b0fde 0x15ac1e088f305e2)) (q (w 0x2f842ca842d110a 0x23544d083910afa 0x1c7c3a589a91292 0x24a40b089d7151a) (w 0xe244c2894b1192 0x21840158911134e 0x23dc01f89710532 0x9c62c9872082eb))) (q (q (w 0x5d446989851296 0x26144a5803f12e2 0x164c7a48be082eb 0x104c2e042998dfe) (w 0x252c2c98be117ae 0x25c40ba8505130a 0x5844b8403f807e 0x1c3451f817595b2)) (q (w 0x232409f809503de 0xa4015891111ee 0xbec25782b28723 0xacc178867e8a0f) (w 0x133c0b08a430b7e 0x1aec4c941619296 0xe9c0fb86cd011a 0x3e3451a82830332)))) (q (q (q (w 0xf945f883e7076e 0xa4c2e5802b1222 0xbc447b89291336 0x5844b88ad902da) (w 0x229c4cd803f12c2 0xace47b89290722 0x1f0411c89fd1325 0x1af453982b3143a)) (q (w 0x23240b0897115b2 0x172c494802b1222 0x23dc01f89611336 0x58428389a082c3) (w 0x58649488f71336 0x221452d87e91351 0x7dc62489d70332 0x266c46480bb095e))) (q (q (w 0x2ce42d742b39342 0x1efc52d81a51352 0x1af44eb89e714e6 0xacc453813f095e) (w 0x260c4a488d51342 0xa401589111192 0x2e521c8c99b0526 0x34e47728d4d0796)) (q (w 0x239c4428dab0722 0x2a221c8c02b1222 0x23dc15984d30632 0x5b401f89611252) (w 0xe42159c1611076 0x5d415988a7153e 0x24a447b81611076 0x28c20b0c03f12c2))))) (q (q (q (q (w 0x258401585cb016e 0x10e43b240b7807e 0x27cc4f185c90b06 0x25c427d8a1f0d2a) (w 0x134c2688a071342 0x177c4d480b70956 0xa44a589831292 0x1af43e889290526)) (q (w 0x23dc4cd89d7151a 0xfc4b081751192 0x7e445340b7930a 0x36ac09b89a90326) (w 0xf9c1bf833906d6 0x1aec307808d05e2 0x1b9405b89930486 0x28fc1498a850e96))) (q (q (w 0x23dc46481751336 0x2184494802b1222 0x4dc1b640b782c2 0x23c4538af503f2) (w 0x1aec04680950126 0x295417b82f30526 0x90c4088a1d1336 0x23244c189491326)) (q (w 0x24a4015891111ee 0x2a4a0c9c0b71076 0x169c650876d0372 0x235414981f08567) (w 0x2544cd89831292 0x244447b82b3114e 0x58443089290056 0x64c2ef80b71076)))) (q (q (q (w 0x5d44d4803f12c2 0x2de09f8068807f 0x290a0b0c4231325 0x2d7c2df4193977a) (w 0x29fc0a58b9083e3 0x337a0a5c03f18ea 0xd426f42b385ba 0x1db201ac03f000e)) (q (w 0x229c58381b700d6 0xa24316848b102a 0xbce014803f1192 0xbcc19ccb9705d5) (w 0xfc73e84b7015e 0x24a450787bf026e 0xbce4b089a90c66 0x1a341e08a9d1109))) (q (q (w 0x8e4488836b06fe 0x1a8452c878f049a 0x1b7c28882f10bee 0x269c01f88c9130a) (w 0x266c2e58a0f0fa2 0x1d2c09b82f3049b 0xd44cd88c90e3e 0x1a32179c9291352)) (q (w 0x8e41b5837f1962 0x1a843c785f11222 0x1b7c28882f10bee 0x172c4d3803f1192) (w 0x110c44243919336 0x25c458388a71396 0x44c1c884b31cfa 0x258401a82f30eda)))))))) (q (q (q (q (q (q (w 0x192409b8029007e 0x2a3c4d48a0f0fa2 0x24a438f874b13be 0xce201ac99b1192) (w 0x1294228862d0512 0xbce01f883b017a 0x194447a860501f9 0xa2414782eb05e2)) (q (w 0x1294228862d1856 0x1efc3e8898311aa 0x1ff43198a23141e 0xfc4d488c9026a) (w 0x32c40a88a68673 0xe4601f88c9011a 0xa8c31582a701f9 0x18142fc82eb0512))) (q (q (w 0x1b7c288824d05e2 0xd41c883390956 0x23544cd86331446 0x4dc014803f1306) (w 0x283c3df87d1134e 0x1d2c09a87fd1352 0x1b1446489290e3e 0x12cc5db4035934e)) (q (w 0x6cc0da876c81fb 0xce621e85c0849b 0x7e221ec1751469 0x229c3d580350b1a) (w 0xfc464896116e2 0x110e2648a3c806b 0xd4213808b1af2 0x26845cc839d06aa)))) (q (q (q (w 0xc041858305172e 0xf941f18efb110a 0x261421e83b70782 0xd60ba803f1296) (w 0x1f343e586ad0ca5 0x26842608a35026a 0x2324178830b172e 0xd44b88175007e)) (q (w 0x5d466c8a34806b 0xadc58d4035806a 0xf945f883cf0456 0xfa21ec02b007e) (w 0x8ac64e448b8616 0xd601a89a8895f 0xfc5cb830b15ed 0x141e5c08b5689bf))) (q (q (w 0xedc12688bb1635 0x14745d3850f1732 0x300433783570746 0x18242ef869b0d46) (w 0x15f429a803f0d12 0x1ed42fb8bb7110a 0x278c21c802b1e0a 0x27cc13689490f9a)) (q (w 0x26a409a87cb0dbe 0x23240148ad91336 0x25c62743579306 0x52c17e8961114e) (w 0x21845d384111aca 0x1a842a0868b0bde 0x22142fb8357134e 0x266c4d48bb713e6))))) (q (q (q (q (w 0x1e0401f82cb0b96 0xa446489e30d7a 0x183478f414b95b2 0x2964015825e85fb) (w 0xd5e01f82a3000e 0xd5c15b82b903b1 0x15f414480350332 0x2edc4428e371252)) (q (w 0x1f344d4814b1342 0xd656c80291192 0x38dc01a802b1635 0xd60a589a1007e) (w 0x3e3466f851d058d 0x37f464b840f049a 0xd423e8def0c1a 0x14d44a589851ae6))) (q (q (w 0x52c4d089e30afa 0x2edc44285cb007e 0xa446487cd1352 0x2a2c0e5403595b2) (w 0xd44d3854110c2 0xfc4d48bb7110a 0x2b6401488c913c6 0x194c19d8cdc806b)) (q (w 0xc144d08b990caa 0x252446a830b0602 0x4d43e582f1007e 0x278c01a87cd0a06) (w 0x26a40148ad91192 0xe745f2414b934e 0xc144d08b990caa 0x1f2c01f830b0602)))) (q (q (q (w 0x23244f18535026a 0xd4178802915b2 0x2fc41ca40358296 0xc1c61886610382) (w 0xac01f814b8cc6 0x266c31982f2849b 0x9344d084b312c2 0x232456c86bd0f7e)) (q (w 0x93601a84df0956 0x934260814b1341 0xd426f84ab007e 0x2e620a5c9a90056) (w 0x1bdc5f88d39058a 0x258425989a10cc2 0x93601a84ab09be 0x353215cca3710c1))) (q (q (w 0x2684331824d0506 0x12ac4b086f70966 0x582126c03509be 0x1f4c33189a115ae) (w 0xbb425382390822 0x2044396803f017a 0x137c25588c915b2 0x93401a814b134e)) (q (w 0xbb472e84a682c3 0x15d423b89cc858b 0xb1e72e8db70942 0xb1c17382bb0395) (w 0x30c330894b130a 0xac33182c50192 0xb1404682b9007e 0x268433183d5114e)))))) (q (q (q (q (q (w 0x9340b0883b0982 0x137c01589110296 0x277c54780350956 0xd656c803f1192) (w 0x17ba064c2c50cc5 0x52e618860d093a 0x139c2388ecd0ae9 0x5865e88a3d0b7a)) (q (w 0x17dc1848d651cf9 0x223431987cb0ca2 0x23242e5899b1836 0x122c4d082f1007e) (w 0x25c20e5c1751352 0x383a126c0350b7a 0x261446942b98a9e 0x44401a89711296))) (q (q (w 0xd44b8894b130a 0x2a3466c8bb88223 0x23242be899b13ae 0x26840ba89a90396) (w 0x367a126c24d0222 0xf9c5cc86990b96 0x4440e58bf11516 0x15aa088c03f049a)) (q (w 0x72c08882c58056 0x25c412685510a9e 0x19fc2ae4111806a 0x268444689a88397) (w 0xfc46482f10616 0x3e32126c4ab1336 0x7a655081e90bee 0x14d40f4854f134d)))) (q (q (q (w 0xdfc1f281111192 0x5d401a897107ce 0x16f46bc843c83d3 0x25c44a5898503d2) (w 0x7a61268111006a 0x229c09f855110c1 0xa401f80cb0722 0x2ef2014c03512e2)) (q (w 0xc2c01a89711296 0x16ea126c1e9007e 0x70415d824d0c8e 0xfc18586630cc2) (w 0xd84088803512e2 0x17044b841c183d2 0x1292126c1e9006a 0x3bec34a8e7d0052))) (q (q (w 0x1f2c3fe8bb9076e 0x32344d48175026a 0xfc46489850afa 0x7044d081e91336) (w 0x25c40f485bf049a 0xf746fb4029806a 0xc2c16085cf04ba 0x5d6202840317fe)) (q (w 0x23241c48dd7100d 0x4444c9803512e2 0xd840ba89a1134e 0x35c4430803f0222) (w 0xd44b880290806 0x100c7a589851296 0x252c01a89710052 0x104c35041c1930a))))) (q (w 0x26840e084ab13e6 0x252c4c289a902ea 0x44401a8971007e 0x2324014899b06c2) (w 0x53 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252017190694215691),(1,12987016787981905428497),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,7261360160768999016160686343028808),(20,933943),(21,183),(29,12416442431),(30,136904298660021),(33,7969898747490334834823),(36,120957890175124),(37,123708548259985),(39,2535548817783202240660741470543901),(48,792727552393306248),(52,10551893420373096783894),(54,639039),(57,126034796605192810220724249),(58,1035929631335964806),(59,13651113095330943262770),(61,1085481873164337325),(68,9187559539076260069576),(69,66498447197157976588845200),(77,122406174417886809864421391),(85,1582191371073917348503010435743750),(89,66498631664601462463430801),(91,86441110935733452277014553),(100,72845455409661261185933454),(103,510078449605780451109127045152),(104,927837191354318991),(105,4612208498113751253054),(106,711654513233231905),(110,69520060742900351029821599),(111,127008761110697),(112,113810125070475),(113,8412670175645214982294),(114,8264852999535111446559),(115,114910240563337),(123,516155),(126,37783101264010418793480221),(127,8412728728487684751513),(133,11677450286),(138,1040455772025577647),(140,13892837511),(142,38690090862199910749888537),(145,65289816381322892860866696),(146,1302675),(149,1121523865061097589),(152,8412728723540218077378),(154,27717009470),(158,96216798019623),(163,12987016787981637378080),(164,14462490561363849658374),(165,75264524642109966758838415),(166,4722645723640808816654),(168,87421443186823),(169,16175136941),(171,4722614197893325832206),(173,4543710407336177997602677089099802),(174,131955220815950),(176,594281042735793996477742203024),(177,54408008319311277428695055),(180,15503769766),(185,82209907469565501607387150),(188,38689205310393033831997457),(189,990907380299702411),(201,8892344067807264653488),(205,8296213649545309759541139105619982),(213,163425615864559321056148537350),(214,1026944423119003793),(223,95669055742111),(225,27717009467),(226,96768768565387),(229,72846193360510444545376413),(245,10551816850933027127318),(246,10551816850933027127310),(247,10551816850933027094542),(248,1085491219214647472),(249,1257655486859883259644425086935057),(253,10671497355),(264,80273610948643),(267,203417369329699),(269,873790146729820294),(270,873792345753075846),(271,911196409776424050988820471856),(272,124804368777350),(273,14905419600110310195234),(274,873791246241448070),(275,873793445264703622),(276,873797843311214726),(283,107214464712872),(292,10847144907794660253702),(293,13893132430),(295,5570617367),(296,1085492869622939801),(297,37783101309046414865981457),(299,127008761045127),(300,1294399),(301,8523413684433464967302),(303,1035927981128999046),(304,1035927981531652230),(309,116009685147786),(312,1085492869623161026),(313,828748653367812232),(315,810742502202245148),(316,1117024664487215311),(317,125356943507627),(320,900821639964467334),(322,128102769434758),(330,2170465435547780508135207559380998),(332,1121528813669064898),(333,10994736874783114616842),(335,68916298863400586096828552),(336,11678351531),(337,11544125578),(338,11678343306),(345,8892375574860365389991),(346,1026919682966642856),(348,1080992018774827176),(354,136351254282392),(356,61964385023750113577902234),(360,511845831598309714870363812961930837426223),(368,8265069173412978876431),(382,1121528813869990059),(385,16174530623),(387,1121528812326477993),(393,9187564032778806075537),(397,1080963428250927248),(398,309519165923789306921090285597),(407,11289920813158069854226),(408,282270278373146871828672757766),(409,113813212225671),(410,12215287987),(411,1116991675178483841),(412,8412728729037709107342),(416,2089335797133173826439968242941962),(418,1819518574713471015),(420,127243722429311588778786836),(423,932341339932188702),(424,309519165923789306371334471709),(431,4722848400468722704410),(439,7748434236364347834515),(440,11745468558),(441,8264956583426120613921),(442,1008905832937685025),(443,72846340947973834647601346),(444,67797767510161627584789409332214644768),(445,1080917242319331386),(446,9150670557827942711496),(454,52174349017582079009859655311515041832),(457,69823288434587174737920102),(458,130304208887976),(459,37783101318056363772248104),(460,72846193301955953278075019),(463,37887480772766443021092091777892057224),(468,7637740263871517638790),(471,1414163272303001642),(472,1414163272303001626),(473,1292566082363932698),(474,1414162721943142426),(481,1612416766616059942),(482,11142342353119804121105),(483,1026942224498704541),(488,103365435662481),(489,132503500611645),(492,309521583664748076135027572765),(493,136187913165410317496314175505),(500,5866744738157469376545),(504,2028471242300489109506482273075206),(510,14794739153262386675778),(521,16711819465),(522,16443408573),(523,1468216364308684806),(524,1468229558448218118),(526,1121523315976560841),(528,684613670927802423),(531,1013422628717961364),(532,131956428611680),(533,1035941177416278150),(538,96768768688167),(543,9187505493130475708561),(544,896308694488260742),(545,8412728721340859228354),(548,9150634525732053311656),(549,68009751991583457846370444),(550,38689205292378635322466321),(553,1247046469598402444111371694857565554346160134192789567779444947017800),(555,1486230763086635018),(556,1486246156249423882),(558,55616786497414924738887814),(561,990905181410615443),(563,101166815223965),(567,4125806661722910743014263376384913609589063714),(569,1013431425616298014),(574,1121528813870227632),(576,8657911905),(577,74959156763271189135605788),(578,8892141386029535010846),(583,10671497351),(584,4722888963654916128830),(585,100957481266335730660638790),(586,1504246261309063182),(587,1504246261309030414),(588,1504245711217672206),(589,14093590551),(599,128104917229737),(604,30226244894692669781499910),(605,74959267587867864047075448),(607,98967925956720),(611,38689795660246588066226193),(613,878288799226003489),(614,9187559527530716823696),(619,132505043869835),(622,61149518160634641779709352876397953068),(625,11437814574651831443511),(628,1080987069898670224),(629,12987016787981905813536),(633,185823102918674),(635,72846193301955953345216706),(638,136904768684201),(642,16711950556),(643,136129065463146919049809389030130734678022),(644,1666466566462398514),(645,1085481871218172070),(648,13577366650333239771216),(649,972877035583225992),(652,616566683526024983688022450370),(655,11585118260681968443421),(661,118760544583827),(669,14496686215),(673,16644964481),(674,297135835857880420980431011864),(684,87421443252330),(685,12323321301549594304543),(687,5801363412875189371982506428325920),(690,711647914283884559),(691,107214598815896),(692,1013428677575835851),(693,1116992774958448792),(694,68010047157495888950247560),(695,123709622419576),(696,7158115910756150100102),(699,1008893188151312417),(700,61147023406922231373257586619848196130),(704,123314123386407213708361757),(706,702640713820807199),(709,8301845566324644954248),(712,16644055098),(715,959353042628714636),(717,936852637952909448),(719,12987052816778052313120),(720,2596388617443280787467614304813078),(721,119310367580302),(723,113810125037703),(724,8412728728487886078105),(726,9187559536325333205136),(727,18180337976085584042765346105809986261731377621192816791379986),(728,4722848401019082498074),(729,12987084341976316379168),(730,12987084341976047943712),(731,13651113095330338922551),(732,554651545608169671683456901151),(739,194620672491619),(741,227),(750,16711983320),(752,8412728728488221728962),(753,1080927140004159539),(767,132506655137993),(768,32340979549718945017839630),(771,7627077366491404415415201427030088),(773,9150670554527931392200),(775,11142297321521979711530),(776,132506654998697),(777,16175128745),(778,136904701575337),(779,69823436013043914066174088),(780,51990009038567735256424479),(781,10551803340134145040398),(782,69823878815972524306120878),(783,8855148803294063091727),(784,1080992019110232232),(785,8412728726287990071441),(786,9150666051479267508390),(787,11142315338119512449038),(794,1035927981665869958),(798,72541378829947382803185694),(800,13429788193594314162220),(801,1116980128896860280),(802,16108069036),(807,94907392157221485462020122),(812,16711590045),(818,465519862226156918735029526667),(831,1085489020795371696),(832,1035946675645563080),(833,21436154476303134535663187721095340074),(834,1049465171511754958),(835,10201063448),(842,114861530230040104836759632),(843,96218408771726),(855,13356005721448724906026),(858,8412728729037776109713),(859,15200680128819680215120),(861,4722830383870988599310),(862,28455206974),(867,2158003661430264906565246617357488003359393888857611157510),(868,4169401058206027333664),(869,14351864145614343323654),(870,9187564043226314096814),(871,14499438098204019736582),(872,10671571097),(873,14647012050793696149510),(874,14315123789751604543522),(875,14942159955973048975366),(876,15089733908562725388294),(877,15089887040847405711394),(878,1008903085098336352),(879,13577366650333239574576),(880,1040456872140914830),(881,131951865372700),(882,3547451),(883,38689426612764127604891659),(885,1008893188419584033),(887,16926990787607296603275286),(888,1117025214175879373),(889,1612345298024603689),(890,3318039),(892,1035926882221416550),(893,8744765601171123798112),(894,3318043),(896,123709555286161),(897,103915527168159),(898,9187577558973267247304),(899,10551974491763392094230),(901,126451555524666),(902,3547423),(903,14499591230488700059682),(904,14647165183078376472610),(905,8597178146578054185105),(906,14499591248083033849922),(907,96217939001483),(910,3350823),(911,28992077886),(912,1085492869623021762),(915,114852675792886373519155245),(916,87421711663243),(918,3449191),(919,4612122915973915475997),(920,309521584070576447957808676896),(921,1080943079298834479),(926,933942),(927,3219787),(928,1035943376841785478),(929,41376927422658410936198717563786805270),(930,4722645736836559159318),(931,94908277609961269970452530),(933,3547447),(934,247605237042488134778759692312),(936,11585073225236054728730),(937,1008893736967520352),(941,27586958531725566733702461551460960173513735553030),(942,13208413748962376736809),(944,80273610948709),(945,14647165200672710262850),(947,14942313105852063088706),(948,711649014735487006),(949,1035908187906162790),(951,15052993570294320398402),(953,1837511533753065478),(954,4464621029225822404656),(955,1080944184179867760),(958,3383631),(960,3481935),(961,3514703),(962,716157562702053434),(963,3187027),(966,10671562894),(967,1044962122311065775),(969,702641815480746012),(972,10551785325185745502233),(974,1026944424931426504),(975,1116972981198831736),(977,80273610948714),(980,1080950780377014302),(981,815238954265763984),(982,990895282786115724),(983,1035946675645587662),(984,1035927977571672118),(985,7379494858986439647366),(988,16711876777),(989,127007486197902),(990,18136064262251954405949466),(991,3481963),(995,307042983687456028022492430370),(996,8486322008206566809616),(998,4722803382616404246560),(999,1117019159009247337),(1000,3481969),(1002,13577312604388663763017),(1003,10268172335),(1004,103916265373852),(1005,131953811882113),(1006,3449203),(1007,16711540905),(1008,16711999657),(1009,7674638261116592070796),(1011,75264524642111064458494120),(1012,94905289007684416478355482),(1014,1121522761589727334),(1016,114363102478407),(1018,8412728729038312980637),(1019,11745435801),(1020,127008962429102),(1021,1085463728604979342),(1023,16711983329),(1024,828754701017391134),(1026,113812541137055),(1027,4464621029226359275576),(1029,4169401060405654708286),(1030,8855364983771751915550),(1031,8412728721890346549405),(1032,28186771518),(1033,111225640025575111036100625),(1034,4722645723640808783886),(1040,2454431560583041301546289728946210),(1041,6715331001493094449206),(1059,684627416971264024),(1077,15101198489),(1078,788217355763310608),(1094,4612194984014522073136),(1095,123708346933398),(1110,74960116147105199498666038),(1111,10067058759),(1113,123709555024025),(1115,80273610948666),(1116,14462468055461750177808),(1119,927821796849270862),(1121,15369437304),(1123,10671472667),(1125,990879339733221515),(1127,11812577437),(1129,1085492869623152834),(1131,66498742214450520209424524),(1132,8412728729036769140881),(1133,1121499673522520088),(1135,98967590600828),(1137,1121528813870055597),(1139,10551803352778528759833),(1140,72543814313632103021019278),(1141,851272699154243614),(1142,74962293182682366792278184),(1143,8855473083357954695207),(1144,96218408689806),(1145,114852675792881974466011165),(1146,13577348635934797389872),(1148,16107962497),(1149,86440483710397902728937489),(1180,74962256100039186598527120),(1221,96768768434215),(1238,8264925050529462878257),(1239,136353267228750),(1240,309521584070553912365539541018),(1241,1026942225639678146),(1242,113813011112078),(1243,91282385702903913231278094),(1244,4722803382616941117472),(1245,3383583),(1246,5387070839946763231283),(1247,2941231),(1248,4612231017210124419128),(1249,9150621011629736509529),(1250,9150666047626010296409),(1251,932357836364963985),(1252,3449209),(1253,10551803340134145040406),(1254,1026940025743884441),(1255,4722911482202137542712),(1256,13872496542763753201752),(1257,4612231017211466842174),(1258,8321884203),(1259,27918336062),(1260,9150670557827942449320),(1261,4722888963653842223154),(1262,8560329705972183711912),(1263,28723642430),(1264,13960339651),(1265,4722803380417380991008),(1266,576493191252230170),(1267,4722645723640808816662),(1268,100953275647418391828496463),(1269,8855148803293056737310),(1270,2596396037224760788993072257359898),(1271,3481959),(1272,38689869460746876463071270),(1273,4612194984016132833342),(1274,4464634545523806371902),(1275,1026922431410020487),(1276,71637267482341324170477710),(1277,74962256293719262832951494),(1278,127008761307302),(1279,1425454),(1280,8412692695292820635790),(1281,4612231017210392854588),(1282,10671595655),(1283,8412670175645416308881),(1284,4722875446807511941168),(1285,576493741612089370),(1286,37783101309046415067316241),(1288,1040445325188653191),(1289,1117019159747502185),(1290,127008089776263),(1291,276877924064535709366595673838073737355698426647740450),(1292,91280319559469721832374286),(1293,932354533937168400),(1295,4612194984015730008106),(1296,8523422699330777702594),(1298,4722848401019082522671),(1299,174245343079359018887799839951105105870879),(1300,109962371203209),(1301,14027399318),(1302,127008090218646),(1303,4722645732437975711782),(1304,8523413689381267292294),(1305,4722830383871055749134),(1306,576493741612023834),(1308,1085497268139466959),(1309,136904768422041),(1310,1026944424058912962),(1312,1026924630164873363),(1313,132506252411087),(1314,100616455241874),(1315,113811198828698),(1316,824246152782233734),(1317,38688541092472550863323153),(1318,3514721),(1319,125909182128248),(1320,788217356300206138),(1321,132506252411081),(1322,3449143),(1323,91282385702865980080119822),(1324,96768768655499),(1326,2580767),(1327,80273610948732),(1328,1008886590141939808),(1329,716158662817660986),(1330,103915929870492),(1331,12349505692),(1332,8412728729037776216258),(1333,127007553347786),(1334,15101296793),(1335,4722884429816101527578),(1336,1425471),(1337,3481903),(1338,11437814525719537303574),(1339,8412728724089973891266),(1340,64080595611984007657504902),(1341,9187519004477838565434),(1342,819735405792378934),(1343,96217939026059),(1344,616566985941785177053134708909),(1345,136904500019371),(1346,3547439),(1347,1507377),(1349,11745468573),(1350,3416445),(1351,3514655),(1352,136905573728409),(1353,113810125045899),(1354,1026919682966675598),(1355,14315123807345938333762),(1356,932341891634380959),(1357,87421711753363),(1360,4722911475605067776056),(1361,1597590),(1362,932341340804694166),(1364,11437499272096421175334),(1366,1026940026213752974),(1367,13208386729564038815782),(1368,510079054511412088701194592278),(1370,16644833409),(1371,1085494517078286505),(1373,16174776493),(1374,1008893188419747873),(1375,995414277253963912),(1377,68917073707744516361486534),(1378,118760745910409),(1382,1085497266461343889),(1387,13208413754460270542886),(1389,136905372737650),(1390,15638012054),(1392,8892357587951122882713),(1393,13060772240176380764199),(1394,711631969956159518),(1395,1035913684591624253),(1396,1035951067315855456),(1397,792727002435534894),(1400,923324245609709708),(1401,136903694917813),(1402,2028404386284037923462673126735878),(1405,1035914786183626779),(1411,96217939001489),(1412,4722722293080878473238),(1413,1116994424628682904),(1415,132502963200105),(1416,1085469226834428073),(1417,14497112214),(1418,309521584107519482296520900664),(1419,8486511180284925698087),(1420,1121528813870399654),(1421,8486322025807343861928),(1422,120960574898330),(1424,113812742193233),(1426,9187505471139035340972),(1427,1085495068377850032),(1429,927828394320977935),(1430,644057631560024080),(1431,13872496542762679066649),(1432,1116979576859156510),(1433,3416435),(1434,9187491977384731058360),(1435,1080962878159519873),(1436,11585118260682304167978),(1438,68917073748277462763585693),(1439,91277847263391892178780174),(1440,1040445877024710791),(1441,86441110967250403264217105),(1442,55617118538808251510825103),(1443,127007553347789),(1444,1630414672786972770),(1445,13651153631026661179442),(1446,8892253978219175354504),(1447,11879669898),(1448,616563963442849776632230658182),(1449,12323397862743259406350),(1451,123314123386405014953541657),(1452,136904768463029),(1453,1121515066753458342),(1454,111225898279992691517685777),(1456,8892357580805304344770),(1457,100067236364351),(1459,13208332681418425950255),(1460,12322785372643577421855),(1461,113810125013127),(1462,13651707639209487368242),(1463,8264857500385557954656),(1464,38688541092472550863355921),(1465,72846488503903778604712080),(1466,1026944424595751106),(1467,1080992019109970070),(1468,927828395126538267),(1470,1666466560019808306),(1471,1080950782457413659),(1473,8264843959344266731547),(1475,11142477469355365228586),(1478,127007485771923),(1479,8412661165696778182803),(1481,13577312604388730871887),(1485,103915594293390),(1486,8486322025257252274310),(1487,8412728728487013326993),(1488,3416427),(1489,1116991675178483832),(1490,4722848421910810181674),(1491,4612208498113751007292),(1493,594258975374820855939447635982),(1494,13355924648406880313355),(1495,927808051544481870),(1496,12214329398),(1497,91282754466612317631332366),(1498,1085491220020134095),(1499,4612122911575868964893),(1500,14020088508102268911676),(1501,932341340804694163),(1503,8892357587952935248066),(1504,131956496605313),(1505,1026942225169875094),(1507,124806650757288),(1510,14496882823),(1512,1026944424662892738),(1514,98967590600762),(1517,8412526042313250930856),(1518,6288294709540321106910483858055195),(1520,1026944424931295426),(1521,12215238719),(1523,4722645736286467702806),(1524,4722884429266077171738),(1526,932356186829086879),(1528,1482928),(1529,9150269686871960772624),(1531,11437499272096421175318),(1532,779209057533853835),(1534,1116996073896181912),(1536,136904768684244),(1537,87421711687819),(1539,15101264077),(1540,59489240974920005169863324911066726422),(1541,113811198828691),(1543,74962256293718160435437736),(1544,1507501),(1545,15101296841),(1546,819754099772031039),(1547,10603716663),(1548,6715398548333900587023),(1550,123709823754385),(1553,118757323251847),(1554,136904298872982),(1555,11437526291494759424041),(1556,11585037196439035723823),(1557,13356005721448725102666),(1558,109412682498185),(1562,37783101309056311812931632),(1563,8117414164280441520267),(1565,684626314707550241),(1566,1080987069696835665),(1567,554644894892524003528089485334),(1568,16175112367),(1569,12349448337),(1571,13960241230),(1572,10671595662),(1573,100067303432255),(1574,72846488539944671661162690),(1575,12322933991431280402446),(1576,1000289707918863523600560095266),(1577,12349415569),(1579,1630361895557636173),(1581,12349464721),(1583,6789090952341408063623),(1585,12215107647),(1591,96217938968711),(1592,14497235079),(1593,114363102478471),(1596,1441849),(1597,79172958330896),(1606,1026942225639629000),(1607,13208413754460270772294),(1609,67705712670180088998838368),(1616,10671562899),(1617,127008089751687),(1619,810742502202261534),(1621,594278926414552331282430550159),(1627,127008090243279),(1630,10671538315),(1633,86441110967250403264249873),(1634,111225787599529900205940815),(1639,132505111461993),(1641,1486230763086635051),(1644,1441853),(1645,499761),(1646,2535600816102142132265419658395682),(1647,132506721845420),(1648,499769),(1649,466993),(1654,1666466560019808338),(1655,990907377078362251),(1659,10671472775),(1660,10671472663),(1661,2535581007851665260734022372622370),(1662,15200662114420969373776),(1663,1080965077316993168),(1664,1507389),(1669,101716571013289),(1673,113810125013137),(1676,711654511353274393),(1677,1765467133854670854),(1680,123615100291544634567647238),(1681,118761349963929),(1682,8597155617034575487126),(1685,8855148809893817745441),(1687,8892357587952868163778),(1688,8264992619920727711840),(1690,14020088512500852293692),(1693,136904701657289),(1695,132506722107537),(1696,1085495067505197165),(1698,13652112894998512156756),(1699,113810125045905),(1700,1026924630164873355),(1701,136904768422005),(1702,16174743697),(1706,127008089825415),(1707,132505044336841),(1708,10671595670),(1711,990911228590743706),(1716,1121521666105114818),(1719,16711549081),(1720,8412728721890614984857),(1721,136905372664009),(1723,136904768684185),(1724,8412728729037172129949),(1726,819754099772031030),(1727,113812742193227),(1729,10671595667),(1732,921139219441970303187357958226),(1733,108207753123015370616922210),(1735,14353233284987550974036),(1738,1085463728873414798),(1739,8412728728488557273282),(1740,932356186829086859),(1741,896312544523829383),(1742,96218408665226),(1744,936862535235526815),(1745,123709823770769),(1746,11812544665),(1747,11342651537),(1749,11611119761),(1750,12349513885),(1751,9150287705671201398812),(1752,851280396406726710),(1753,990895282651816076),(1755,1049465169229701254),(1756,127005338452137),(1758,66498447057536491931697290),(1760,101716369547318),(1762,6715263404610951700495),(1765,96768768712870),(1766,12349415561),(1768,11745353863),(1770,91819892392071),(1774,103365838463119),(1776,16711549097),(1778,15100256345),(1779,7969813177447140343862),(1780,15100223569),(1781,7969939295830436675730),(1782,1602473784304346536324238242103311),(1784,8412728724089973784721),(1788,12416573609),(1789,11745239101),(1791,96768768688143),(1792,1896078671618916402),(1796,8892357580805304238225),(1800,13355929156955920621615),(1807,5829855740962542395422),(1808,15101264029),(1810,9150233644879191466009),(1811,1121498023584841758),(1812,1080981022584717456),(1814,74962256293718159898493070),(1820,136903292166328),(1823,68916298863415429503811720),(1824,1085467577835462710),(1825,8855364996965891448886),(1826,819740897712529435),(1827,819754100107386934),(1828,1026944424931434690),(1829,1013429225384230936),(1830,716156463526002742),(1831,7600878300365559554063),(1833,87421443252359),(1834,13087727775),(1835,132502896500799),(1836,851277098341736590),(1837,16712007861),(1851,16175112368),(1852,16443400372),(1858,131949516464240),(1861,9150404784419448447030),(1862,103366442475689),(1866,1012654900665982928595003260938),(1869,8855148803289835233310),(1882,98967590600810),(1883,1026919682631098536),(1884,927840490828922958),(1885,8486430115490425069607),(1890,16712081577),(1891,1769667),(1893,96768767647783),(1896,100059182391339),(1897,1008905284121591904),(1898,702645114417979425),(1900,792729753228730503),(1903,1035926881885814886),(1905,13651108582381641228307),(1906,132506722099345),(1913,1000293334991506301463919132706),(1914,1035886192102858791),(1916,109412398870107956040917039),(1917,12617900177),(1919,12617883793),(1922,122408351372412926619615298),(1923,123315045737123898500644930),(1926,10847144907794660253719),(1927,123617129618052973334986786),(1929,63145794043468081231188187460934246448),(1930,1914089222441812010),(1934,117570471193471488694116358),(1937,123709555335313),(1940,11437733509854981972018),(1941,12147990681),(1944,117570471175457090184601610),(1954,16711647413),(1965,96768768704678),(1968,9187505493132220842129),(1971,1121528813870096557),(1972,5756032695184325312527),(1973,9187527987483609186358),(1976,136351119769643),(1978,1693423836756484184),(1979,1121528813870317752),(1983,927827845304074318),(1985,995412625906122888),(1989,1080962878159519856),(1990,132506721951920),(1992,702614872076328991),(1993,108203104088588605979025455),(1996,16712007833),(2002,131948911910955),(2005,927828388549615631),(2006,111227005084638763425333278),(2009,8855364976073895190575),(2011,7600770206280807202849),(2014,127558852591655),(2019,711654513232846881),(2022,1116976276981882938),(2024,127558852329543),(2025,810742502202146832),(2026,648550235332927503),(2027,1116976278793887833),(2028,1116978477548707933),(2030,1080949679992873053),(2033,16711491729),(2041,101166680875153),(2048,16174653597),(2053,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2260842 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd65a1809716a5 0x19a2014c0290e79 0x80c5a1403f8d56 0x5d633281f68223) (w 0x1d8c19284f10cd9 0x1f1c3e187c50d96 0xac4136864d0c82 0x28bc21980550042)) (q (w 0x1c7c5428aaf05b6 0x275c59986bd13de 0x7062e28ba508d6 0x1af44f787f1191d) (w 0x214c53b806d0d8a 0x218c2a3885910a2 0xaac41041e98a9e 0x1a3c358862b0686))) (q (q (w 0x13fc3f587fd0f7e 0x274c24881350d7a 0x18c433886bf1382 0x213c422837d10ca) (w 0x216c2e2886308ca 0xb34173810a849b 0x8e421784dd05e2 0x323c3148289055a)) (q (w 0x1efc0128ba50bce 0x19cc22887cb13de 0x7a409a86bd0cea 0x217c36285f913ea) (w 0x216c01485c5049a 0x218c2a6853510ae 0x1b45e884650a9e 0x2164428885314ee)))) (q (q (q (w 0x2b0a012c85d0a8e 0x29dc01284230a9a 0x216442888530a8e 0x217c3188c4c804b) (w 0x1a3c5d386b10bee 0xa20f4c85110b2 0x14d40f4824d8ce2 0x1fac2a788630a8e)) (q (w 0x217434381350ffa 0xbc45f8813283d3 0x217c23f8a0d1b66 0x109c40c8d2f0b7e) (w 0xedc1e08841035a 0x942a38bd103d2 0x2f84426868710ba 0x21942a6885910a2))) (q (q (w 0x9435f8864804b 0x280a012c54f10c6 0x19c45d341338782 0x97601285bc83d3) (w 0x216412e8a530f39 0x942e042ad804a 0xb0623d84cc8563 0x974160870117c1)) (q (w 0xab4012885110b2 0x16f212ec0250b82 0x216412e82b10a32 0x976156802510a2) (w 0x132426184d102c1 0x586156885110b2 0x214442c840516e9 0x3ca42f942b1804a))))) (q (q (q (q (w 0xb1e21d84451456 0x37c41638c0709cd 0xca438f874b0562 0x9442888590052) (w 0x218c362884d0d0e 0x584015884b04ba 0x29a20b0c2ad10be 0x942de885110b2)) (q (w 0x13bc5a588648563 0x213401483290f5e 0xac42588110fba 0x1a1c12e88630d8a) (w 0x94156885f02c2 0x58601285c10562 0x9765548ecb075d 0xab6194874b0dca))) (q (q (w 0x300c2478d83108d 0xb1e1498a268563 0xca418f83270b5d 0x1af41638a850f7e) (w 0xca401442f38e3e 0x2fc46fc8bda864b 0xb1c424830907ce 0xa4426885d0652)) (q (w 0x210c43286c31b56 0x215c42788450562 0xac425885510b2 0x10440b4885a8563) (w 0xdb424b82390486 0x277c194874b0f06 0xa4361884d0e3e 0x4dc42484b510ca)))) (q (q (q (w 0x3040fa871710a6 0x31240d88847011a 0x15dc40c8a05024a 0x1a1c42588550562) (w 0x49442342b18056 0x3f1c76a81fb091e 0x2152158c8550562 0x25c481432782c2)) (q (w 0x25c4b14357904a 0x81c4b94391907a 0x24e21eac8a9107a 0x67c7ea43dd8056) (w 0x20547b489e7102a 0x25f44a18298885f 0x10f64cc848112da 0x10f47b886bf13a9))) (q (q (w 0x1b044cf44458596 0x1b0c4ea4445888a 0x11c62228293123a 0x11de4a986bf129d) (w 0x120611a822f066d 0x20e2245c5dd0f39 0x243a266c83f0d82 0x137601589150d82)) (q (w 0x16443608299124d 0xa4c48c892113aa 0x1b0c46f4445888a 0x111423844df9da6) (w 0x254c3608946888b 0x22ac36088a488e3 0x25ac361899689e3 0x183c4df8f928a1f)))))) (q (q (q (q (q (w 0x241436189148a33 0x1b04432451d8056 0x1b8c27881fd1a56 0x15d609f81608abb) (w 0xd2c19ac02b0669 0x7fc0f9434b87c6 0x16362e586cc83e7 0xcd61a5834d0669)) (q (w 0xd2e48e86c31259 0x2ad43098f6709bd 0x16be7628ab4869b 0x29543078ce31551) (w 0xebc3ab875514e6 0xa42ddc2430652 0xd2c1db851d088a 0x18345ac834c8697))) (q (q (w 0xd2e55a834b0a1e 0x2ad21a6c02b0b19 0x137a287c34b1e8a 0x143c1a585af1576) (w 0x67c1d988e68697 0x2fc447683368767 0x137e2ef8da51ade 0xac1d38b0b1621)) (q (w 0x242448082988a1f 0x143c56d85bb0a3b 0xedc1a584450056 0x248414c450f86a6) (w 0xd2c28785911232 0x265226fc3e709be 0xa62287c9970d7e 0x1b342c6c979127e)))) (q (q (q (w 0x137c01585918b96 0x15aa2d7c2cb0696 0x133c0c945bb84a2 0x11dc01585ba8327) (w 0xf2c1e683368b77 0x143c3098e770b76 0xf941a584df0b5e 0x143e26784a489bf)) (q (w 0xb2c01585910695 0x1644121851c8b23 0x14722c8c02b0696 0x1a9c341451d8056) (w 0x17dc72d88df17aa 0x2b6c2e285190c56 0x1ae416a872b1742 0x164428e843d0b1a))) (q (q (w 0xb2c01585cb0d9a 0xbc418883170c92 0xb5622284df0696 0x11dc1a5827111a5) (w 0xb5426f83110902 0xb562fb8ee484e3 0xd2e4cf86c11331 0x153c2e082c10b79)) (q (w 0x137e47c8543087b 0x2cda28ccaf5075d 0x368a01ec7db007a 0x1e6228ec4d10672) (w 0x249c42f87e914ba 0x16360ef89a516fe 0x1b0443283b31259 0xedc1e686e30b1a))))) (q (q (q (q (w 0x37846b783e5166e 0x13742a1844517e2 0x5721d9c2710696 0x180404680a70a3a) (w 0xc3c3ed83e3076e 0x1ae40cf81f3099a 0x9c41a588f9088a 0x24b40aec3b305e2)) (q (w 0x57449341f3931a 0x9c40f986c11302 0x7ce10183da82bb 0xe941a5c7b919fd) (w 0x7cc42f83db8ac6 0x150c22282cb01ae 0xbc413888f909ba 0x10fc266451d8766))) (q (q (w 0x11c42a189810a3a 0x9c40ae86e311f2 0x1f6c6d68b36887f 0x14762a18fe3061e) (w 0x13340f983db10c9 0x1b8c21f86c10a3a 0xb2c1d982f102ba 0x23e426e8543088a)) (q (w 0xb2c2d6415d84e2 0x9c42a180d711f2 0xafc2ca87ac83e7 0x7cc3ed83cd07ca) (w 0x9c447c815d09e2 0x150c28288f882bb 0x2f0447c41f384e2 0x29a426f42bf84e2)))) (q (q (q (w 0x23e423882bf0b82 0x9c43ed823301ae 0xf3c1f141f383e6 0x33fc1168c1102ba) (w 0x35c165827103e6 0x8bc1198b3682bb 0xafc34f41f3846a 0x1f6c59b83e306b6)) (q (w 0x112a15fc2710a86 0xc3c1d282c30d6a 0x3d8415f8c111dfe 0x11c40ae84cd03e6) (w 0x3f8c13888f90a86 0x9c42a1815d099a 0x249c360892c82bb 0xafe2a7868084e3))) (q (q (w 0xec2161c3f907fe 0x30421d9c3b90646 0xcde0158337074e 0xee62de8c1d17a1) (w 0x12020e5c1cb11a5 0xc5c6d243db8466 0x111618c8acc887f 0x11dc01581cb0ad5)) (q (w 0xc2c55a8da507b6 0x1ae40ae810b0a86 0xc2c5f883368397 0x1ae40ae810b0a86) (w 0x11dc55a82510396 0x1a7c0e5c54307b6 0x23e219bc3e306b6 0xc2c1828301007a))))))) (q (q (q (q (q (q (w 0x72c35c815d0216 0x1ae40ae8aea807b 0x31405f857087b7 0x42c1f387db07b6) (w 0x112e23886b902ba 0x112c0fa811b1849 0xf6c06280bf044e 0x11c427883e70fb6)) (q (w 0x1ae40ae810b11f2 0x2c6a1edc03d0396 0xf947628b251ece 0x72c015844b87ce) (w 0x42c1ed803d1cee 0x112a01ec6b902ba 0x42c015830b1cee 0xf6e0e586b902ba))) (q (q (w 0x9c40cf84350ddd 0x15d454586e30aba 0xf9c6b7837f0fb6 0x72c35c815d0216) (w 0x137447c803d03be 0x153c47c403d87b6 0x10d60e583db04e3 0x1a7c579841507c5)) (q (w 0xc0459b87db086a 0x42c01e830507b6 0xf60e586b902ba 0xf9c18283370569) (w 0x57408582b70fb6 0x2a0c0f9803d0d72 0x7ce01e81cb03e6 0xf9c1f282b71649)))) (q (q (q (w 0xc2c73b803d0396 0xf635c815d0216 0xf4138415d83e6 0x1c5a01ec15d0396) (w 0x391c6e2415d8372 0x2e720e5c02b1206 0xc2441e41f3811a 0x80c6d2886284e3)) (q (w 0x188a15ac83d1152 0x29c0a643378ac6 0x2a2c072414d807a 0x83c42343db83be) (w 0x112e30c8ca6886b 0x249a238c3091add 0x24b4492891b186a 0x120601e8a0888ef))) (q (q (w 0x5ee23083c702f5 0xf941788b8703ed 0xca41698be6899b 0x137601e83d717d2) (w 0x8ec57a88c706bd 0x209c26fc293145e 0x2944188829106e 0x2341788099013e)) (q (w 0xf5c1878b2b054e 0x13c601e82310396 0x2cac04684df1235 0x25744ab892f07ae) (w 0xf4416808f0126 0xc3c15382f109e2 0x1372049c2310396 0x7dc0fc8199026e))))) (q (q (q (q (w 0x137e41381cb811a 0x202a278c1cb1235 0x21bc48a89050b0e 0x1b22282c903121e) (w 0x213443889270416 0x1414537891b123a 0x2d6434f85350572 0xe74116802b0f1a)) (q (w 0xf41ad83b70cb2 0xa404681f70332 0x2f8c18c839d07c6 0x24c215cc2cb0056) (w 0x2592282c897014e 0x393c7d583290e8e 0xca46808a0a8a3b 0xac1ce8fab1c9e))) (q (q (w 0x12cc1704543807a 0x9bc4218481066e 0xa2c5548223070a 0x22ac1e083af05a6) (w 0x219c2a181a10dae 0x229444e88951116 0x147404f80a5014e 0x1c7c52a86e50cb2)) (q (w 0x8d47d583291022 0x393c1658b630676 0xae401e85050056 0x27e01482f10632) (w 0x2092052c3c30d45 0x240a0d0c02b09be 0xac0d0809909e2 0x27e014809f1656)))) (q (q (q (w 0x16d20d0ce1f1151 0xf434942b9807a 0xcde01e868e85c3 0x194a1e1c03d0d21) (w 0xf432844df807a 0x141601e86b089e3 0x1aca28ec03d0b65 0xf432a4543807a)) (q (w 0x158e01e88148abb 0x1d122b5c03d1371 0xf409a4571807a 0x163601e89ce826b) (w 0x1c7a2c8c03d0c0d 0xf440845ad807a 0x16ce01e89d68b5f 0x1af22dac03d13bd))) (q (q (w 0xf44f245bb807a 0x173e01e89e68b93 0x278a0e1c03d0385 0xf44f845dd807a) (w 0x124601e84908bcf 0x1f32300c03d16b9 0xf42d04607807a 0x182601e8a0a8b43)) (q (w 0x289a307c03d1449 0xf45b84613807a 0x188e01e8a2e8c33 0x28ca320c03d1ee9) (w 0xf45844647807a 0x194601e8a348c9b 0x29ba329c03d1495 0xf42634655807a)))))) (q (q (q (q (q (w 0x199601e8aa0898f 0x2ac2341c03d11e5 0xf435d4687807a 0x1a3e01e89b68d1b) (w 0x2e92348c03d17d1 0xf40ab4693807a 0x1a6601e8c3e82af 0x276a067c03d019d)) (q (w 0xf439346a1807a 0xd7e01e835e8d4f 0xde208ec03d0239 0xf40ad4379807a) (w 0x1aae01e86e682b7 0x27b22d8c03d0b61 0xf40bc46ad807a 0x113601e844c82f3))) (q (q (w 0x3c4a0e0c03d0381 0xf416346b1807a 0xbce01e82f2858f 0x2e7a01ec03d085d) (w 0x2cac5d9442f91b2 0x5c0048b508d67 0x32c37046b5801e 0x1aee1158b108d73)) (q (w 0x10f235ecfd712e9 0x4d43fe46bf960e 0x1b0e5248a7c8d83 0x2a62362c3c10ca9) (w 0x32c3dd83a900de 0x1b8e194857080df 0x1b9e2dd85c51e29 0xc2c52c8db719bd)))) (q (q (q (w 0x1914377c0070056 0x1bde15d82a30542 0xe5432b8b5b181d 0x37c1768a450a4a) (w 0x172c12a878f022a 0xaec1508067001e 0x45654285ac81bf 0xebc12ac37f07a5)) (q (w 0x1d2c37283959552 0x2c6416e82fc87a7 0xace15985f085bb 0x3dc19483d30b59) (w 0xe5217ec92d122a 0x95428243958652 0x3a2c48982558786 0x1b944e487fd072a))) (q (q (w 0x16b42d781350e96 0x27243fe8254872b 0x24ac2d781350ce2 0x7dc12c4255872a) (w 0x296411c82fd04aa 0xb7415985f70cae 0xa24318864501be 0x19c03586f70b96)) (q (w 0xaec15182bb0542 0x179c49140df8052 0x27ac26f4255924a 0x3842159c8a51136) (w 0xaee45088a315ca 0xeba17ec5f9155d 0x9fc25743959a02 0x1ec2257c62107a7))))) (q (q (q (q (w 0x23459045258652 0x248c7c988fc8c43 0xec12c4645924a 0x195e2478c928077) (w 0x249c48e86c91235 0x1bfe36489028def 0x1c7e44082011145 0x29f2393c32906bd)) (q (w 0x20946c18c03091e 0x1cae102820f1122 0x245239cc20b0ad5 0x244c43788fd0266) (w 0x241239ecbb10afa 0x155c2a7884b0e72 0x2ec429a857d0e7a 0x82c397473990de))) (q (q (w 0x1d1629a856a8e7b 0x1d561048c1d1049 0xcdc2c4838b19b9 0x3a2c09989c10a0a) (w 0x14d447f88b10782 0x1fac4898bb110de 0x245447e81c30ffa 0x5842a38d2f121e)) (q (w 0x242439c854f0aa2 0x100c80541619202 0x1626364890e8717 0x2ec429a873d1229) (w 0x1ce64378161120a 0x24543abc5870265 0x1ce442585571226 0x21bc47e8161120a)))) (q (q (q (w 0x7ec53e41619762 0x209439cce531942 0x7ba3b1c8911096 0x3064325820302e6) (w 0x391c182890f104a 0x36c428283e71c82 0x212c1f183b70796 0x1ff454783370aa2)) (q (w 0x16d41bf86ed0fd6 0x14d433889c1026a 0x5ce631889102c2 0x24540b9854f1225) (w 0x103c23f88d682e7 0x304c2df85470c97 0x1544376c1b10b2a 0x5cc0b089091202))) (q (q (w 0x1d9610288da82e7 0x2ec40b987451209 0x391c3f147458afa 0x20940e883cb1b62) (w 0x81410387651096 0x5cc48281610e8a 0x242448089b31122 0xefc1dd874c83a3)) (q (w 0x2704501833704de 0x14d445889071d16 0x1d1610289151226 0x74409a856b0fd6) (w 0x5cc48285350afa 0x74647e88911762 0x241429a87450ad5 0x2ec409a87eb02e6)))))))) (q (q (q (q (q (q (q (w 0x1d3672083e68e8b 0x180c31f8323142d 0x243c66e89f503d2 0xedc1e585050e9a) (w 0x23fc458890707c6 0xcdc1bf826f1762 0x3a2c4e085830afe 0x58429a8745122a)) (q (w 0x1fac4898173120a 0x16bc3ee81350ffa 0x18fe47e88911762 0x392a3a2ca6d1209) (w 0x1d364378c070eaa 0x166c533818b1a45 0x82c42582311dfe 0x804448820d104a))) (q (q (w 0x2d141f3418b90de 0x46c087818b1b82 0x393453e81f503f2 0x2094105884b1ca6) (w 0x24141008891041a 0x2b43c6418b90de 0x209410088910316 0x2414105884b041a)) (q (w 0x24320c5c86f0e9a 0x4d43e587fd0d2a 0x62c2558e09121e 0x24141068587104a) (w 0x240448484090e9a 0x62e43789151762 0x212c10583b91209 0x21bc48089090e72)))) (q (q (q (w 0x212c07f89048773 0xee44128209041a 0x62c43789011212 0x24145cf882481ff) (w 0x7f410081ff1096 0x240448480ff1122 0x8043b140ff90de 0x21bc482820b041a)) (q (w 0x3bc6e081968317 0x153438040ef861e 0x3fc480890917c2 0x1e3442543b98316) (w 0x21bc1dc88250412 0x824435884a8b37 0x21bc0c583b9104a 0x5542b686d08e73))) (q (q (w 0x22cc0738abf0736 0x212c2cd87391366 0x24241dc88250412 0x62c43780ff1202) (w 0x244c09988fc81cf 0x146c07783e7074a 0x154401485c11be2 0x24545d889011212)) (q (w 0x7fc41280ff0afa 0x21bc0c581fd1096 0x38fa073c0e71122 0x391a077c9011212) (w 0x21407780ff825a 0x3be07380f301f2 0x3ce07381cd07bd 0x11fc48089091c7e))))) (q (q (q (q (w 0xf2c72340ed81da 0x24240cb89b30166 0x3c407f80e71202 0x2ce07380ef01da) (w 0x3b605980e907cd 0x194089802f14f9 0x39c1398a7c81df 0x3e6059818d005e)) (q (w 0x1940ea81d10051 0x65c07c80ad00f2 0x3ea056c0b301ce 0x391c05680ed01e6) (w 0x2b607380ad025a 0x391c6d8839f03b9 0x2404484839b0742 0x2140c4818501ce))) (q (q (w 0x39c4808909139a 0x20c6e040b3815a 0x74a076c0ad01ce 0x391c6d880f101de) (w 0x5fc073839b0742 0x3c2077c0ed015a 0x3b42898e470a76 0x38a079c0b301de)) (q (w 0x29f403380650592 0x36c407d80f101e6 0x49c1d08dc11c8e 0x3bc0c78513025e) (w 0x242405680b301da 0x39a033c0e71202 0x11603380451b62 0x11c48483c701cd)))) (q (q (q (w 0xf7a056c90100ce 0x39c09681871c8e 0x3ac6e083de8167 0x2cc05681dd0106) (w 0x1160738067008a 0x232c13e8e4d0319 0x81c3a240679b4a 0xf8c6d880671122)) (q (w 0x19e022882501ce 0x39c03380491b81 0x39c2ca84e88093 0x3702033c049008a) (w 0x139422381972002 0x114073806715c2 0x11ec48489011366 0x39046d240678092))) (q (q (w 0x39c79590011afa 0x31240608e4c8107 0x81c2238891031e 0x11ec073890509da) (w 0x242448089b30106 0x24240338b3d104a 0x12402280e71202 0x20e2ce8d7080cf)) (q (w 0x169c4118a9314f9 0x2ce0d786d0815b 0x20c48282071122 0x2404073804900ce) (w 0x38e02288251212 0x22440718e4d1ab1 0x19c0418905040e 0x39c48089090092)))))) (q (q (q (q (q (w 0x379a024c045104a 0x16f44878c3d0eea 0x6241788e411226 0x2ec41f183e5074a) (w 0x49c53e812d008a 0x7d402481c9038e 0x39c05980e71c9a 0x81c710890480cf)) (q (w 0x209407380671122 0x81c4828551008a 0x11441280671122 0x242448085e080cf) (w 0x19c0738049025e 0x24044848a770106 0x19c0738049025e 0x81c05688908107))) (q (q (w 0x49c0338083120a 0x39c02288250092 0x240448481ac808b 0x1bb4448404981ce) (w 0x11442588250406 0x124484890101ce 0x2412024c0e71c42 0x212c07380490e56)) (q (w 0x365c2de4045808a 0x35e42ce84428093 0x5cc01440498092 0x1df401a40679c42) (w 0x26432340839376 0x2ce0cf8654815b 0x3e0a071c0950c8d 0x39e28d81910502)))) (q (q (q (w 0x3ae1b48f0d06cd 0x42076c017053d 0x62077c39b0742 0x329a078ca61040e) (w 0x288412d40f38fee 0x55a07cc0070026 0x30ec48e40fb89ba 0x44e0af8b6e81ff)) (q (w 0x1e4a0c3cfc71135 0x62e0fd848f024a 0x6be24781fb0ea5 0x1b5411d82f905b1) (w 0xb5a0e4c1e51e62 0xeac1a183c9055e 0x171c1a2866883a3 0x7441d7860f0516))) (q (q (w 0x90436b87a50ebe 0x69c0f181a50486 0xca407d857106da 0x16b4372874b150a) (w 0x19a20e8c5af0fba 0xd0c1a38aa915c6 0xa4436b81c90f4a 0xd7c32a86910516)) (q (w 0x7440a2814303c2 0x16bc542874b0fba 0x242a0e8c3290b5a 0x3b4431986e714d6) (w 0x116c48a88e1121a 0x15ec0d98a7c83ab 0x13dc639852102f6 0x10242cc845b098a))))) (q (q (q (q (w 0x58448489010806 0x3a2c667833683c7 0x24244808d691226 0x78c2d789c90a6a) (w 0x1d9c3da859083c7 0x15fc4e48337086e 0x15ac2d785dd08da 0x177c36689131d16)) (q (w 0x14d402288ff120e 0x172c4878173120a 0x78c25585dc84b7 0x241429a8045121e) (w 0x334c31441e382e6 0x1b448587b10dce 0x24046b44281921a 0xd0c1c7429f9212))) (q (q (w 0x1d3c3da859103d2 0xcdc21b826f0ece 0x241c2bf8e8b1382 0x5cc482853511fe) (w 0x2092137c91308da 0xa7c31f42c99a7e 0x148c67786c2853f 0x360c62481f5140a)) (q (w 0x15ac2be829f0362 0x24140b080450a6a 0x9ba14fcbb102e6 0x35141c5816d0b8a) (w 0xcdc21b83fd0f12 0x241c2ee89131392 0x16bc3ee88ff08ca 0x2414745856b0afe)))) (q (q (q (w 0x5cc14f80450a6a 0x5cc1c587d7121a 0x9be48a88e1053e 0x12ac14f81d50dfd) (w 0x241429a80450bba 0x96c3d841d582e6 0x242a17cc1d5122a 0x1a24486825b08a6)) (q (w 0x16bc3ee872d04de 0x1ed417c85b31742 0x12c41fe87891e0a 0x17740ea81e31206) (w 0x14d42b5857f120e 0x24540b98905008a 0x2f8c47f829f08ca 0x17dc6628f6a83ab))) (q (q (w 0x2094186847c83c7 0x240c25984b5121e 0x6cc0da8a7c84b7 0x12ac5a3825a84df) (w 0x17dc6a5850484b7 0x1e6c3e88cc50c66 0x245217cc797151a 0x240c04e86d906f2)) (q (w 0x7ac00d83330272 0x241c0cc826f03da 0xa7c0b088ff1162 0x155c425889103aa) (w 0x5cc4828535008a 0x16d454781350f2a 0x28a407a41eb9762 0xc3418982a305d2))))))) (q (q (q (q (q (q (w 0x20944878085016a 0xccc481844d0d92 0x10242018901000e 0x1142ee84ab1096) (w 0xc3412f850a810b 0x116c4e340b5860e 0x2d448786c91206 0x357c25040b5808a)) (q (w 0x209425a890308b6 0x96c0f58085016a 0x155c2cc85dd0956 0x24140b080450a6a) (w 0x2ec40ea829f02e6 0x7546e880858c7e 0x29fc6c186c2816b 0x7540428161016a))) (q (q (w 0x240c2c48904810b 0xca412e40b5808a 0x106020818c81eb 0x150a0dbc1b70f09) (w 0x1b045dc41d58ffa 0x8bc11a8c1483d7 0x18cc373425b8466 0x176c2ec8a3884bb)) (q (w 0x15fc66e855c853f 0x7a4282838d0982 0x316c1db88331406 0x19c41c3838307c6) (w 0x23142e6837f1186 0x242419488df126e 0x24840e187fd0f96 0x30542d686e50052)))) (q (q (q (w 0x8bc11a802b0466 0x3c1477942e98596 0x17143ea828f0cd2 0x17344be863304ba) (w 0xca446f8937118a 0xa449081c30f96 0x8fc60a85af0fba 0x176411c85f11dbe)) (q (w 0x8d411782330bae 0x1b5a183c02b1212 0xa5c3368223020a 0x9742e28679077e) (w 0x23142e680d303d6 0xac4848329126e 0xc1c4be85af0fba 0x8e42f88edf047e))) (q (q (w 0x2aa401185d70bb2 0x1d2c48482e917ee 0xac60a80290b5a 0x8cc11788df1242) (w 0x93c5a54105846a 0xdb41bf88c315ae 0x277476f82431552 0x17642eb81050216)) (q (w 0x2424014832911be 0x1cb42d6874b1242 0x8cc60a85af0fba 0x41611782350056) (w 0x25409b81f9113d 0x90c323836d011a 0x42c4ee88331dbe 0x39dc62082f10632))))) (q (q (q (q (w 0x16b43a581051302 0x248460a80290652 0xac48485d90bae 0x41611a8233045e) (w 0x23142e682f31241 0xac12d8909126e 0x25a414f897d1302 0xbec071424f820a)) (q (w 0xdfc1db80f481c7 0x223417883e707ca 0x21f42ca85bf0956 0x16b43a586e50a3e) (w 0x42c01489210652 0x96c484897d049e 0x25a414f89810056 0xac3fc40f5820a))) (q (q (w 0xa7e2a88574849f 0x8cc11780f5194d 0x2fda07ac98d046a 0x191a174c65519c2) (w 0x72c55482fb99c6 0x96c2d6874b01ea 0xb2c1278edf0486 0x242411a822f0466)) (q (w 0xba20e5c9210056 0x66448485ad0e96 0x32c0fc8137148e 0xac12d81cb0216) (w 0x3d6014892101ea 0x8bc11a87ff074d 0x72e015810512d2 0x2b5c240848d0c8d)))) (q (q (q (w 0x90c4618a870bf2 0x42c48485af0e5a 0xac12d80f512b2 0x2b5c208888e849f) (w 0x72c1b58a4f026e 0x1d2c396824f06fe 0x242412185ad0b5e 0x4144b4825b0216)) (q (w 0x2b441941cb8056 0x197473b84e105e2 0xac48485db0bb2 0x3d44ac810512d2) (w 0x96c08581cb1302 0x27744bc40ad8056 0xac2eb85d9015a 0x15441d340ad845e))) (q (q (w 0x12ac7e985c118b6 0x10443c08497189e 0x31042f785bb1302 0x8cc11785d7046a) (w 0x2564015825b0bb2 0x25a43ff80ad01ea 0xa8c17241cb820a 0x93e05682330612)) (q (w 0x17043be853519f9 0x20cc27384b7189e 0x1c01c8033049e 0x102c20384110856) (w 0x1ffc4c485f90c92 0x72c76f810512d2 0x8bc11980f512b2 0x4d467e4033846a)))))) (q (q (q (q (q (w 0x139c25b85c10a6a 0x96c20584071066 0x25a43ff89890056 0x192407a8959020a) (w 0x2bc03082ea849f 0x53c0ac818314f2 0x316c18483a7111e 0x101c2fc8033049e)) (q (w 0xac49d840d0816 0x25a43ff8989015a 0x8cc0e58edf020a 0x2b2019c235045e) (w 0xcc4c040619882 0x7ac46f403380c2 0x16f477d857d076e 0x8d43c6855102c6))) (q (q (w 0xac12d8233045e 0x260405680f512b2 0x234082896900c2 0xa2030c97d0066) (w 0x24840cc80af8caa 0x316c1db816303ee 0x8d403083a717fa 0xac4848233045e)) (q (w 0x4144b487ff015a 0xcc04680f512b2 0xcc6b880d48067 0x2c450384a280c3) (w 0x3d604a8562815b 0x12a2056c0330159 0x3e4c41b4105811a 0x226a0b1c825106a)))) (q (q (q (w 0x2074452863d0982 0x3c43b441cb9146 0x8ce74d82b2845f 0x1dac2e289bd0cd9) (w 0x13bc01787a314fa 0x17dc3a14235822e 0x1f7411a84a8849f 0x1b413589fd0b5e)) (q (w 0xa42e5802b090e 0x93c45442358a4e 0x204c24085c50486 0x22944f58e9b1142) (w 0x2244451881d1136 0x1244095883c849f 0x58c2e282fd0bee 0x16bc39680e3106e))) (q (q (w 0x81c0f740e38486 0x4ae41c896f0c3e 0x1d2c1218a7501c5 0x81c07a40e38b5a) (w 0x158a07ac83512d6 0x3d407180451832 0x1f2c547824f0256 0x42c51881350b6a)) (q (w 0x8d400380ad1b32 0x4dc243806d09ee 0x148c01584ef07f2 0xa42e584f50a4e) (w 0x3802071c5730066 0x22dc2e285af0652 0x29f407ac7a30ed6 0x20dc179883e8257))))) (q (q (q (q (w 0x209c4148831103e 0x74c0bf83e2846b 0x7fc0248792849f 0x2f41a780190ac6) (w 0x121c036808d005e 0x38c08b83f9026e 0x4c4253425b8066 0x38c29383f904b6)) (q (w 0x15a425141318066 0xcc1fc84f514ee 0xbc79180cc84b7 0x149c291813104b6) (w 0x143453b40cd81c6 0xcc1fc85a90b82 0x334003816b0263 0x148c07181170056))) (q (q (w 0x28c2071c167019b 0x3340b2852717da 0x59e2e5857301c6 0x12a401780c10255) (w 0x121c03681670a4e 0x38c066811709de 0x14a2017c0290ae6 0x4c0bd841b0aaa)) (q (w 0x1c017816b0066 0x20457840cd8056 0x6d40198013139a 0xac003816b0302) (w 0x5ac0c18dcc81c7 0x352208bc02b000e 0x59e1f1812b8066 0x1c0b58183022e)))) (q (q (q (w 0x2fe407741178056 0x1c0b58117032e 0x45e01980e30056 0x172c07c81150d1d) (w 0x93a07cc0330216 0x20407c406380c6 0x3e615080708103 0xbc409780630102)) (q (w 0x4b4008830517c6 0xcc015817f07be 0x125c75d82d880c7 0x16d42d68783150a) (w 0x34459580628103 0xf441828be30216 0x3341ef8c110022 0x5ac08b812d02fe))) (q (q (w 0x18e019802b000e 0x9fc22784110101 0xf1208ac02b05e2 0x58c0c0c8ef059a) (w 0xa4359868f0396 0x2a142d7872d1656 0xa1c2fb82590b5a 0x1c0158261022a)) (q (w 0x9640858b2b0256 0x4562de8c3d09d2 0x4ac08a841f0c2d 0x3e208ac5bd09d2) (w 0x34408a840f08be 0x1fdc01983cd0026 0x5f40bf80e3019a 0xac003816b025e))))))))) (q (q (q (q (q (q (q (q (w 0x18c0e681cf0256 0x18c0958c53022e 0x1c0b5811702fe 0x6b2031c1b50056) (w 0x400407740cd8066 0x5ac031843f02ce 0x18e019802b000e 0x3460198a8b17b5)) (q (w 0x38e0ac8ec7044d 0x1ea07cc3191699 0xcc207407b8622 0x45e01989cc822b) (w 0x29da0b1c033171d 0xcc5e841678066 0x5fe01989fa82fb 0x520c1c0331401))) (q (q (w 0xcc00840158066 0x2e019800a8023 0x234a0cbc0331ad1 0xcc69741ad8066) (w 0x73601989b28397 0x1b820e7c033078d 0xcc55642278066 0x9660198a68849f)) (q (w 0x323212dc03316c1 0xcc5ed42618066 0x9fe0198a9484d7 0x3ada143c0331785) (w 0xcc27b42a18066 0xba60198be085cb 0x35e2183c0330fe9 0xcc3ce430d8066)))) (q (q (q (w 0xcce0198a3c8627 0x281a13dc03304f5 0xcc5df43378066 0xd1e019861c8687) (w 0x27da1a7c03313f1 0xcc1cc438b8066 0xdde0198376871b 0x1f9a19cc0330671)) (q (w 0xcc520438f8066 0xe7e019880e8733 0x9421dcc0330b51 0xcc14c42518066) (w 0xf1e01987208533 0x10ba1e4c0331ec1 0xcc0bd44078066 0x102e01986b482f7))) (q (q (w 0x192a206c0330d71 0xcc376440f8066 0x12601980488857 0x3ba076c03301d9) (w 0xcc72440ef8066 0x100c18681ca8067 0xa20e5c4010812 0x90428c42ad855a)) (q (w 0xb5c59f81a305ee 0x42c14980990b62 0x16b454286e5055a 0x96c26c8955105e) (w 0x3b4c1bf82a700f6 0x24d45f88da507ce 0x3dc4b689671266 0x102401589050782))))) (q (q (q (q (w 0xa9e192860e8347 0x25b40d1830b0216 0x241443c83c101ee 0xf0415341a38056) (w 0x17ca153c02b120a 0x8a45a080370cb6 0xc6439487ab03f2 0xa9e1538974806f)) (q (w 0x2644aa803710f2 0x8e458b82d7011a 0xa4c2d68623150a 0xc44085882f1da6) (w 0xbc418583170632 0xac07b896d126a 0xa9c0854037923a 0x6642d8409981ee))) (q (q (w 0x2644b642a7876e 0xf9c35d8ed28133 0x26443c900117e2 0xf9c6fc826a8133) (w 0xbde80082ad97e2 0x2a045b981a3074d 0x1bec0a980cb0172 0xf944ba8ed31736)) (q (w 0x37e404c802b17e2 0xdc48e809905ee 0x1d4a01bc03707ce 0xa8a04cc0bf018a) (w 0xdaa05fc2eb06e2 0x295434b823919f2 0x241448e80f70b5e 0x7da062c0990056)))) (q (q (q (w 0x1ac204cc0c50132 0xf9c1f182f1076e 0x1f2c3fe80c586fe 0x25d44b78429026a) (w 0x24720d1c09912e6 0xdc0d142f781ee 0x168c35241a385ee 0x17dc065835b1b42)) (q (w 0x13c461e8ed30956 0xc141848301111a 0x68c1f383e305e2 0x10a417b81350f96) (w 0xdfc4ba803712de 0x34c204cc96d0132 0x2a2c1f383e3060a 0x24740cf815a8347))) (q (q (w 0x3b4c54583db10f2 0xac1ce83a50746 0x2ce059891c82b7 0x68c1db88790052) (w 0x241460b815b07c6 0x56e04c889b0056 0xc2404685770ac5 0x25aa0d1c2e705de)) (q (w 0xbc416f88f51c5a 0x170c5f8897312de 0x10a40d182890c56 0x1f2c5d0836b0472) (w 0x16bc09a85b314aa 0x305c1cd8855027e 0x25b404c889b120a 0x68e1bf815b0056)))))) (q (q (q (q (q (w 0x25d40148cd903d1 0x305c0d18ed30602 0x25b44b789050132 0x37e40ad89730056) (w 0x25ac13c8c3c8347 0xbc418488f50dbe 0x172c0f483b707be 0x10a409a87cb0052)) (q (w 0x56c4b981a312ea 0x241460b896d12de 0x1ef20adc0990056 0x34443c819f064a) (w 0x26444d802b120a 0x8e448e837f076e 0x37e476982b705ce 0xc2c1f28bf107ce))) (q (q (w 0xd8c1e1409982b6 0x2a2c79580f282b7 0x27fc149869281e7 0x245c07b83f307de) (w 0xb7e54582ac8347 0xbde65b802f1459 0x1be206815f00dd 0x25444a685f707b1)) (q (w 0x9ac4398f6702a6 0xf9c5f882df06fe 0x2adc0c9809907ca 0xfac17b85350846) (w 0x804439426b8616 0x9ac0c9809905be 0xfac508806f112a 0x37fc24c406f8616)))) (q (q (q (w 0x16d434987830512 0xc2c037892f0327 0xfb448b80f70346 0x64a037c3f307de) (w 0x64e1f983ef07da 0xc2c3fb8f2b01a1 0x73c0d981d681a3 0x1be03789408347)) (q (w 0x90c2f589ef0b75 0xc3607b891684d7 0xc2c48b80f70325 0xc2c32f41939282) (w 0x179431485f70c62 0x16bc2dd872d0f7e 0xfbc1f6819300da 0x1bc49e894107e6))) (q (q (w 0x23941eb826a8327 0xfb4037893d0326 0x153c17b406f87e6 0x1efc61589508327) (w 0xfcc1f789410b76 0x1be186806f128a 0x1be037802b11fd 0x73617b81cd14d5)) (q (w 0x108c17b85470305 0x9ae20f81148307 0x4e603781391d29 0x12ea186c4f50229) (w 0xc321adcd83091e 0xa82143c2871546 0x30740be42a1856e 0x25d4066883e861b))))) (q (q (q (q (w 0x22ac68c82050406 0x15c798436392a6 0x30221cec06f029a 0xc0a1ebc145048e) (w 0x312a181ca711cae 0x180441343d98056 0x249c03682f10612 0x1f441f3830301ee)) (q (w 0x17e41c483c30fe6 0xc0c493892b0ce2 0x248c426802b11fa 0x145434043eb81ee) (w 0xfb620a840509ea 0x1a7c34e8553095d 0xec036848707da 0x161c105851c87db))) (q (q (w 0x1afc48e84b305f2 0x95c53d81b710e2 0x249c036848707da 0xec0158c630606) (w 0x29c41ec884d125a 0x172c07b8925076e 0x14d417485bc80db 0x2cbc170841f123a)) (q (w 0x200c2fb89c90bde 0x19c41c48505162a 0x18cc036892b07d6 0x249c1db89250b96) (w 0x246401588fd0606 0xf64426892d0076 0xec1f180f714e2 0xf04398403b8052)))) (q (q (q (w 0x12c468d406d8b0e 0x51424a84990d9e 0x1bc2da85630f06 0xec2da40f78076) (w 0xbdc2ab827884af 0xbe6015890e85c3 0xec45285cf027e 0x18241e089a48607)) (q (w 0x220c49381990652 0xa4015890f0366 0x25bc203883887b3 0x2294695820103fe) (w 0xb1c4d243eb9106 0x249c4bf88d1114a 0x29cc26643ed80de 0x266430783b70b76))) (q (q (w 0xfb401d810b07b2 0x3e94015890f0652 0x249c4cc80290216 0xf645dd43ed8076) (w 0x1b8c01443ef87da 0x49c42f813f124e 0xf6427c8335023e 0xfce01d83ef114a)) (q (w 0x268c23387df1f15 0x217c1f9837f0712 0xf6408f8129024e 0x47e1f6833509f2) (w 0x102c294849f1739 0xa8c2bd845b032e 0x268c71c8467039e 0x5c004885f0712))))))) (q (q (q (q (q (q (w 0xd841ec84f9001e 0xe62094c37f07da 0xdfc09483e30fee 0x47c09b86e307da) (w 0x47e01d89270052 0x186a094cb7f0605 0x1724547828903e6 0x172c170803b0b6a)) (q (w 0x220c493832906c2 0xfac5bf812910be 0x241f788a5023e 0xbe41f68029002e) (w 0x47e1db83ae8013 0x8142af8c5b0215 0x20e41bf80cd12de 0x239c08885711106))) (q (q (w 0x2a3c452885f027e 0xec48783290b6a 0x20e46fd810a8253 0x2dfc661814d0c12) (w 0x4a41b7812707d6 0x2a3c015890f0652 0x257c1ec80170b6a 0x229401489270012)) (q (w 0x49401d84f9066a 0x42e01d81348013 0x173a094c03b0ad5 0x53c29641358076) (w 0xb6601d82d883e7 0xb6a16bc03b05ad 0xec0f742db8076 0x7b601d81ec83df)))) (q (q (q (w 0xdaa17cc03b06d1 0xec1b343038076 0xd8601d836c866b 0xa521b3c03b0ac5) (w 0xec4e0429580de 0xdae01d857086d3 0x16b21b6c03b0b19 0xec2d7436f8076)) (q (w 0xfb601d85b287b3 0x1b4a1f7c03b0b75 0x1bc00243f380de 0x100e03786d6800b) (w 0xff2205c06f0db1 0x1bc54b43fd80de 0x1056037876e881b 0x1b2a217c06f0e29))) (q (q (w 0x1bc367443780de 0x113e01d8cc28887 0x3372229c06f19f5 0x1bc690445f80de) (w 0x11b601d85dc88cf 0x27ca1a0c06f0681 0xec2f3447d8076 0x124601d8606891b)) (q (w 0x27d224cc03b0b41 0x1bc3ad449f8076 0x1bc78344a18076 0x12be01d8a0c8947) (w 0x13a25dc03b1119 0x1bc309404f80de 0x26e037809a899b 0x2bd226cc06f1e61))))) (q (q (q (q (w 0x1bc78e44dd80de 0x13a601d861889cb 0x1602276c03b0c45 0x1bc0d544f180de) (w 0xcc603783308357 0x194a27bc06f1bd9 0xec40345058076 0x34e01d80d28a1b)) (q (w 0x15e2263c03b098d 0xec332451380de 0x146601d872e8a2b 0x2d0a28dc03b0d91) (w 0x1bc5ab451f8076 0x149e03786c68a47 0x66a2a1c03b1765 0xec4e9419b80de))) (q (q (w 0x151603785448abf 0x2eda2b1c03b0d25 0xec34c45698076 0x2ae03780aa8ad7) (w 0x1a82067c03b019d 0xec08e456d8076 0xde60378378823b 0x5e22b8c06f0d59)) (q (w 0xec47d41798076 0x120601d84808ae7 0x120a2bcc03b0c79 0xec22644838076) (w 0x3f601d80fc889b 0xbce037803b05e5 0xf22bfc03b1869 0xec0e0403d8076)))) (q (q (q (w 0xec23b41c180de 0x53601d814c88ef 0xd2283c06f0a0d 0xec08840358076) (w 0x7a601d81e88223 0x202163c06f058d 0xec3ab40818076 0x20e01d80828b03)) (q (w 0x4ca12ec03b04b9 0xec39e41338076 0x3d601d80f48b13 0x1bda2c6c03b0dc5) (w 0xec0f545918076 0x166e01d86e683d7 0x9522cec03b167d 0xec0e442558076))) (q (q (w 0xec07541c980de 0x2d601d80b481d7 0x1be037803b03a1 0xe720e8c03b0469) (w 0xec1eb42358076 0xe760158db08077 0x18a072c1df01c9 0x3940c34063801e)) (q (w 0x61e0158bfc81cb 0x87a1ebced91eb5 0x77c343421f8c92 0x5d600781748b43) (w 0x226c2b58b831239 0x23405885428ad7 0x168e115825e8a87 0x1eec003806b1739)))))) (q (q (q (q (q (w 0x1ae01580c308c2 0xac5ce829d0ddd 0x30c00384610f76 0x118418488e8853b) (w 0xc7443f45a98186 0x87c3e78a131246 0x12447ee8fd90aba 0x42c3e58abd0132)) (q (w 0x17ec2fe8396843f 0x270c35e84df0aba 0x124415c8503138a 0x3cac04c833b06ea) (w 0x95c52682f104fe 0x22410f810b0f96 0x13d42908aa5066e 0xa742d4857b005e))) (q (q (w 0x129425589b51b32 0x30c230806b0f76 0x59a10fc2f10026 0x26d400982e9163a) (w 0x1184061829d894a 0x87c31a8a58863b 0x1eec003806b063a 0x1ae01580c308c2)) (q (w 0xa1c09b84910ad5 0x20e40e8881c8187 0x2cc41e28e8483a3 0x87c1e289a2843f) (w 0x31ec41e421f9662 0x204c454421f843e 0xa1e452881d1142 0x228c74d89eb1f59)))) (q (q (q (w 0xa7218ec207114a 0x1494385429d88c2 0xa2410f86670ada 0x11fc54287dd00e2) (w 0x4541b783d90112 0x1eec27a824f04b6 0x26d4252806b13fe 0x4c015802908c2)) (q (w 0x2af4061407189de 0x15ec0bd857d08f6 0x1294255829d00e2 0x7dc0098461136a) (w 0x2472044c1fb00e3 0x10a44ba88790d06 0xfac35b871e8187 0x1ff406184910dd6))) (q (q (w 0xba425284ab0216 0x11842bd817b0afa 0x224009807109ae 0x129427a83368113) (w 0x224009807108c2 0x101420d80ac8113 0x1c423080130112 0x1c2e58a3080e3)) (q (w 0x3ba044c06b0056 0x2b60ec83e7079a 0x7442a1831d162d 0xbc405681cf071a) (w 0x42c54287cb0d1e 0x2af42cb808906de 0x1ac4ff80130aee 0x30402e80b1011a))))) (q (q (q (q (w 0x226015804500e2 0x165412c859300c1 0x16fc27a816680c3 0x4c04480610af6) (w 0x1c406080b108c2 0x90c316898e80c3 0x102c3bd828108ae 0x8e10982cd0046)) (q (w 0x8c2ce85e9131d 0xaec1b381ed0202 0x1cb412b8a8f0c8a 0x1a3c1f68ba107b2) (w 0x1f22011c36f150a 0x2c42a18e9b0302 0x119401140898182 0x104408a86310bee))) (q (q (w 0xb946ab86610cc6 0x1a3c178808904b6 0x172c518836f150a 0x4c003848709ea) (w 0x1ac4ff802b009a 0x18403880c1011a 0x224a011c4610052 0x19840f786310576)) (q (w 0x14a4296849d026e 0x1a3c17880890cfe 0xfb45478a851742 0x15ec0e6825706de) (w 0x118400980290046 0x23403589ff0056 0x8e03080710182 0x226c43385691155)))) (q (q (q (w 0x1f24246883480c3 0x2a3c0308573106e 0x1044255802904ae 0x12a42878abd094a) (w 0x664015846109ae 0x8c0dc8065036a 0x209a038c06b13fe 0x15cc60c88370e4e)) (q (w 0x27fc12b8a8f03da 0x66401580290113 0x2452058c06b0046 0x1b940da81990c9e) (w 0x27fc015802306de 0x1dcc24640c180d6 0x1914121840b0bf6 0x1c9c4938923116a))) (q (q (w 0x2ddc51d899c8187 0xedc25083d1184e 0x19541d982cf06fe 0x90c3488aa90652) (w 0x263c492888110ba 0x4fc06188cd12f6 0x7b400e80c10286 0x1d2c372872d026e)) (q (w 0xf6409a8a8f150a 0x2c4014825706de 0x6d40cc804d090e 0x8c038806b13fe) (w 0x1c9c01440b18056 0x228c0bdc8930183 0xcac1b041819122 0x249405082430186)))))))) (q (q (q (q (q (q (w 0x1d2c07d81571246 0x3ee1ec872d06de 0x220417a83b30391 0x1a3c466897b124a) (w 0x50c0a281e50186 0x2a14372872d01f6 0xfac014836f07b2 0x1c40c080b1008a)) (q (w 0xac0268013090e 0x6d40cc806b13fe 0x1943dd80230372 0x39e2011c4610046) (w 0x14b434f819106ba 0x2b5a035c557074a 0xfba038c50d115e 0x1702058caaf13de))) (q (q (w 0x2eb2061c5bd04b2 0x10d400c40fb88aa 0x258c1c488528303 0x7366ea83a88393) (w 0x5fe1ff83f502fd 0x4004795843f0895 0x22920f2c5a50aee 0x3f4a10fc839040e)) (q (w 0x9667958a8b0fee 0xa061e683cb1fa5 0xd8414ec1371545 0x22dc19483d914aa) (w 0x8741fa85f50472 0xac48042cf8442 0xb3e014821d059e 0x2a8c763855102d5)))) (q (q (q (w 0xcde0e0859a85cb 0xa763b4829d06cd 0xa742658a8b0545 0xa9449880bd100a) (w 0xfdc1fa84a9043a 0x24c4082821d1262 0x41610e83f707ea 0xd7615185a31b39)) (q (w 0xc2462d807505d9 0x20ac04680758056 0xa940828769012e 0xd721bac21d059e) (w 0xa941ba808d1caa 0x1e4a1bac21d059e 0x6640d886510782 0x4cc161894e871b))) (q (q (w 0xa42be85950f26 0xa2452f838d0af6 0xfe445b8105090e 0xb0e10e82cf07ee) (w 0xe344a38b0716e5 0x1e8c5a78a5f04ba 0x1004144802901be 0x22dc3b58105090e)) (q (w 0xb0c10e82cf054a 0x155c1ed829c8587 0x251c4ec8ec7057e 0x2d3c52f822b04ba) (w 0xa406f82a30f46 0x8741fc83ff0512 0x1dac0828487054a 0xb0c3b48375059e))))) (q (q (q (q (w 0x7dc1db8ddc81bf 0x1a441948199075e 0x178c48741058512 0x18344718cde843b) (w 0xdfc11c8334853b 0xedc14483e105ce 0x1d243ac8751076a 0x11a424842a38652)) (q (w 0x95c3c184ad092a 0x5262218148854b 0x195215fc13f0c99 0x3e4444942c3876e) (w 0x218c10288a8859f 0xe241b48362866b 0x684014802b008a 0xb1219ac205066a))) (q (q (w 0x150408e43758632 0x4721c6c83d18f6 0xd6c52f85410ce2 0x360c1c6848f1806) (w 0xcd4107802b008a 0xda444443358052 0xcd46d788870712 0xac022820b0052)) (q (w 0xd6e2c68028866b 0xe3600c83e916d5 0xe5e2bb8dab1c4d 0xca4554816f06c1) (w 0xe5c7f1880082df 0x16941cbc5771f8e 0xdaa1d4c335040a 0xed6194865519c2)))) (q (q (q (w 0x7dc09b81990052 0xe321e2c0bb1a26 0xe3676a8d8301c2 0xf140fb8a6310e1) (w 0xea41c680bb091e 0x82c107802b008a 0x19646d58bd48177 0xcd47f1820b10e2)) (q (w 0x27742fb8480871b 0x12fc32384b30fda 0x36ac5e3802b05e2 0xd6a1d4c9ff0cb2) (w 0x2341d483e706fe 0x7d40fb8b07026e 0x36ac75c81b11fc6 0x2ec01580450cb2))) (q (q (w 0x2ee19a838d1fc6 0x2ee05d820b0315 0x62e0fc872907d1 0xca43e4874b06c1) (w 0xa0407f87e106de 0x7d40c0813702ea 0x27fc0d88a050052 0x19646c1818b10da)) (q (w 0xac02280bb1daa 0xe5c19a820f0b4a 0x2ee2d28205066a 0x3fe18a83a307bd) (w 0x2ee2d280bb0561 0x29820bacd830cad 0x360c070811316d6 0xdc129896e81c3)))))) (q (q (q (q (q (w 0x5d4417891d12da 0x44c53f89ff12ea 0x3844aa81b103ea 0x6bc41740e18176) (w 0xc9c07088790412 0x1c9c3d140e18176 0x11409281b70052 0x44e247802b0332)) (q (w 0x1e7c074854f1669 0xdfc1c483e307ce 0x22dc014832906d6 0x7d40fb813702be) (w 0xc9c01580450226 0x7ec24780e10176 0x209c104887081d3 0x153c14c834a8227))) (q (q (w 0xca41b5837f17e6 0x6ec10481130052 0x2ec193802b008a 0x4dc00980e90596) (w 0x5d607081b903ea 0x1ee443f8f7719fd 0x5bc44382430a9e 0xdac3a5837f0712)) (q (w 0xb2c089832906de 0x235a0b7c02b008a 0x5bc7108547060e 0x2ec19381750052) (w 0x7d409b801301d2 0x6e40fb805d01c2 0xc5c535844880bb 0x15342a7837704c2)))) (q (q (q (w 0x133c52181ad03e2 0x20e4104888282df 0x2fcc286883482eb 0x14d42a78a6b107a) (w 0xccc2df85c108ea 0x59c2a380c28303 0x14320c0c1810317 0x29ac443887f0712)) (q (w 0x170423a85350a9e 0x8240c583330b7e 0x1140b781750302 0x38405d83270056) (w 0x94c440418181d2 0x44c43b881b1112 0x60405d832701d2 0x20fc099883c8317))) (q (q (w 0x17042be80290582 0xc6c53241af8b7a 0x6bc2a783dd058a 0xb2c324818b0412) (w 0xc9c074811301c2 0xf1a0c0c1810176 0x5d40d68033180e 0x38405d83270302)) (q (w 0x82443a418181d2 0x2ec19381811056 0xda44a9418181d2 0x14d42b783890052) (w 0xac02284011d8e 0x62e07080bb064e 0x249c33e867b0a25 0x84c2b8892d035f))))) (w 0x89467b808d05b2 0xb2c1f38cff05e2 0xdbc542810b0f96 0x3e3)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1252017190694215691),(1,12987016787981905428497),(2,1805962143481282566),(4,16107331696),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(17,1695883),(18,123709621993496),(20,114),(21,183),(23,14161666199),(25,123709890961602),(26,827030392408090240864179445777),(27,132506184835168),(29,7261870236196289693586831184224263),(30,5756032695184392445974),(31,111830250518345513156714546),(32,6789163011584847675527),(33,7969898747490334834823),(34,12214255649),(36,123708951249053),(37,123708548259985),(39,309515236545769524621889232925),(46,716155912964136993),(48,8264852999530279600158),(49,86871955923083),(51,123707273224246),(52,10551893420373096783894),(53,16711360662),(54,309521584070576445756839034909),(55,168799163937384777097687824325432559525916),(56,108204395423729108233158694),(57,126034796605192810220724249),(58,1035924131294593158),(59,13651113095330943262770),(61,132505111470253),(64,569514684465960249142689521678),(65,124829560228981707861385233),(66,119309226369078),(68,55012544907984848780779546),(69,66498447197157976588845200),(73,927838841627598863),(76,15033819232),(77,14942074387581001416719),(79,9187406389748275994639),(82,108208048306936699987476518),(85,193132550029904561722414415878),(86,66497414039868364532318347),(87,32989308706842),(88,517972787999858726),(89,67704089081934740248059933),(90,8855446074959027961910),(91,86441110935733452277014553),(93,10201341985),(95,96768768458890),(96,481917599413035034),(97,123709555335362),(98,114861530230044503286054969),(100,72845455409661261185933454),(102,123708078530705),(103,7600761199081552543776),(104,132502896484505),(105,563013732679901276),(106,711654513233231905),(110,69520060742900351029821599),(111,94018043199622),(112,123155973865505),(113,7969772646700835553418),(114,1008893188419813409),(115,547234787217611050929297162374),(116,716155913366790177),(117,767611684168065468537604784168),(118,918820645915222152),(119,101716369547403),(120,67705232996282978609143839),(121,788216806745776158),(122,69518621698681124309057591),(123,138851324195685375636296540695680367312906),(124,1085480220675416200),(125,13355924648407215857675),(126,4612194978516896579613),(127,136901815509137),(130,94907133970377143730266167),(133,413),(136,10551893411576533925905),(137,702640710599581721),(138,116561924391106),(139,119310703411353),(140,13892837511),(142,544999332492271641),(143,1414234190802993194),(145,65289816381322892860866696),(146,1302675),(148,53332488683552),(149,103915124400267),(152,1013428677575827609),(153,4612231017210392829981),(154,17594266632214),(156,15089589791725851959306),(158,96216798019623),(163,12987016787981637378080),(164,16321753051493542756696070),(165,75264524642109966758838415),(166,355810211233259546),(168,87421443186823),(169,16175136941),(171,247715023680618510),(173,113643491678315715204800535),(174,11745353867),(176,977381185167450166),(177,945868085222645907),(179,1013426478418354370),(180,15503769766),(183,132506252337346),(185,1013429225384730678),(186,8855139796094808236057),(188,436899746691670033),(189,5829653042692071079962),(190,123709622419650),(191,1117024664487215299),(192,716158112859807777),(193,127008694198414),(195,136352059785368),(197,107213055262753),(201,136904701649103),(203,136903761952962),(205,1012721392360838498943123038222),(208,9150296712870456139806),(209,7379571431176160837779),(213,17530678889124769464139782),(214,132506252443842),(215,7464520983146068200532680234106914),(219,87421577379898),(223,95669055742111),(224,168799163856272483143475468774585410043938),(225,3383355),(226,96768768565387),(228,9150512885651294593079),(229,132506252320925),(230,62568368277671416878448778),(231,121509458231453),(232,8855148803290237886480),(234,1855551773738762300),(241,61149538703032508463458321038026858550),(242,8892042298590455668769),(244,4612231017211802509372),(245,563012083009683516),(246,1288047087694594062),(247,1288047087694561294),(248,1471340904074928045246570410577821831604248874635284045850),(249,118761349914771),(253,10671497355),(264,80273610948643),(267,203417369329699),(269,873790146729820294),(270,1080963973845483571),(271,8855148803294063501345),(272,124804368777350),(273,14905419600110310195234),(274,873791246241448070),(275,127007485771918),(276,873797843311214726),(279,67705675727151245697269793),(281,911196412728069753011326803998),(282,7890052946971171092316472484290583),(283,107214464712872),(292,10847144907794660253702),(293,13893132430),(294,8389599349),(295,119311173279886),(296,132506252230809),(298,1035891140911906854),(299,428),(300,788216256721453072),(301,1085484072456282306),(302,4612203994514123972650),(303,1035927981128999046),(309,1040448075846967490),(311,819741454247182390),(312,1116990026111975440),(313,828748653367812232),(315,810742502202245148),(316,1117024664487215311),(317,12617941163),(319,98967926202510),(320,851272699087028240),(322,128102769434758),(323,7464540824947335655428507786666014),(330,264949393471234821048244518918),(332,136905372737730),(333,10994736874783114616842),(334,1121528813870055600),(335,1013429216861216791),(336,103915929821352),(337,129361556740872428124037146),(338,436892599731879950),(339,851265548905308207),(342,11812593836),(345,911196412728069753011326812190),(346,74959894831216162702819361),(348,1585320401054597152),(349,896338107506932260831465168926),(351,2914833287466285522969),(353,851243555451494426),(354,136351254282392),(355,2535566149850188328264132368547871),(356,8892375593002977378320),(359,711654509541539873),(360,511845831598309714870363812961930837426223),(362,132505043869801),(363,1360113478899417102),(364,1360113478899384334),(365,1360112928808026126),(366,9187564043226314039467),(367,11812593821),(368,1080990919330226329),(370,8301913135162797998214),(372,123709890822338),(377,2535581007247792588184223685558303),(379,15503917263),(380,1396146674501828630),(381,463902101391925262),(382,108203325485551235583762470),(385,1396146674501730326),(387,1013431426757443741),(390,1013430877001629841),(393,123709890953416),(398,911196410293036459044265795601),(402,3959873587),(403,10201333784),(407,11289920813158069854226),(408,34456525915544701768908806),(409,123709018439874),(411,20605366676720917908702815054700265506),(412,1013431426153570446),(416,255045873156951779398740230154),(417,1085491220087185602),(418,1819518574713471015),(419,8523413692131724148910),(420,127243722429311588778786836),(422,136905372786862),(423,8744711567872341065870),(424,309519165923789306371334471709),(427,7600878292668978028559),(430,69519950030907960386994310),(431,481917599077490714),(432,1396146124410372118),(433,86869740363801),(435,17594266599438),(436,563016481593032760),(437,30790016974870),(438,66528238829624),(439,432),(440,11745468558),(441,8264956583426120613921),(442,1117025209209258129),(444,1010265462141132823407404638240),(445,1080917242319331386),(446,9150670557827942711496),(453,101716369547399),(455,9187564043223227007144),(456,9150512881256066441231),(457,69823288434587174737920102),(458,1414231442023923754),(460,103915124400275),(462,103915124400182),(463,1013424278791012509),(471,1414163272303001642),(472,1414163272303001626),(473,11585073224685896048666),(474,517946396431826966),(476,1013430876330541209),(481,1693419988130267192),(484,1121520017038917777),(488,103365435662481),(489,15637799081),(490,9150593953747551846433),(491,96768768704647),(492,420),(494,9150666027836277719184),(501,8855310940580183146529),(502,416),(504,2028471242300489109506482273075206),(505,1787947744971800582),(510,1805998431794724936),(513,1823976541990764550),(515,123708078497937),(517,1841990940500246534),(518,1747451636638908488),(519,4462655062553778140784560132276376),(521,16711819465),(522,1837523629186318408),(523,1468216364308684806),(524,1468229558448218118),(526,1121523315976560841),(528,684613670927802423),(531,1013422628717961364),(533,8302012220951737114776),(535,1769969634775760968),(539,1751918947952836614),(542,1121528263711768720),(543,16174620825),(544,896308694488260742),(545,1769933346462318598),(546,132506990534801),(550,436897547668365329),(551,10551893412126692425745),(553,309519165997517732022256468002),(555,1486230763086635018),(556,1486246156249423882),(558,55616786497414924738887814),(559,309521583996843522005055995938),(561,990905181410615443),(563,15089702383366206349318),(566,53332220182560),(567,4125806661722910743014263376384913609589063714),(568,136900942962833),(569,1013431425616298014),(571,1080977166776614960),(574,563012083009781840),(576,62129386946608),(577,9150287690829002579996),(578,8892141386029535010846),(581,1121520017106206920),(582,517972787932479526),(583,10671497351),(584,53332488618016),(585,100957481266335730660638790),(586,1504246261309063182),(587,1504246261309030414),(588,29319845686869884500394006),(589,14093590551),(591,544999334170386520),(593,15053106169082507141192),(599,4612194984014454849553),(604,30226244894692669781499910),(605,563012083009585200),(607,98967925956720),(611,508963937799495697),(613,878288799226003489),(614,2535548806298001085418097323819039),(620,14351814606019314769930),(622,247605841542286926641138581510),(625,11437814574651831443511),(626,14351832620417824284678),(628,355801964828901393),(629,12987016787981905813536),(630,26391433527334),(632,15052993577442286829597),(633,185823102918674),(635,195612056885992719552767737871),(638,136904768684201),(642,355801964828868625),(643,16617317561419300461217300369379508230),(644,1666466566462398514),(645,1085481871218172070),(646,544997684231733304),(648,13577366650333239771216),(650,66527433523256),(652,563003285641101341),(653,508960090113040416),(654,1585320401323032608),(655,10551893412126692392977),(657,15052993577442018426905),(659,263428181326936634102202956220395304184451595774312454),(661,118760544583827),(669,14496686215),(674,36271464338120168576712728),(684,87421443252330),(685,12323321301549594304543),(687,563016481593196636),(689,58830449360938),(690,711647914283884559),(691,107214598815896),(692,563003285104230429),(694,63779392602162),(695,123709622419576),(698,1013393482733314071),(699,1008893188151312417),(700,8855148782952561377310),(703,4612194984015663063088),(704,4612231017210728374301),(706,702640713820807199),(708,563003285641076761),(709,8301845566324644954248),(710,517946396499173398),(712,8855446074952719482912),(717,517973337956999210),(718,11142315338119445266446),(719,12987052816778052313120),(720,7600761145750876053526),(723,113810125037703),(728,481918149437284378),(731,13651113095330338922551),(732,554651545608169671683456901151),(739,194620672491619),(740,32438948806682),(741,227),(767,132506655137993),(768,13577312602188029493265),(772,32989308665882),(773,9150670554527931392200),(775,481918149437308975),(776,132506654998697),(778,136904701575337),(781,10551803340134145040398),(784,113812741693455),(786,9150666051479267508390),(787,11142315338119512449038),(800,206716307021912),(801,1116980128896860280),(802,108207347177501578609770543),(803,463901001410535438),(806,355810211233259542),(808,32989308600346),(810,517946946456313882),(832,1035946675645563080),(834,1049465171511754958),(838,463901001343385614),(840,517946396431958042),(842,114861530230040104836759632),(843,96218408771726),(851,14020088509751536082989),(853,3800385095994014294027),(855,13356005721448724906026),(866,4612203964823819755546),(870,9187564043226314096814),(872,10671571097),(874,14315123789751604543522),(877,15089887040847405711394),(878,1008903085098336352),(882,3547451),(885,1008893188419584033),(888,1117025214175879373),(889,1612345298024603689),(890,3318039),(892,1035926882221416550),(894,3318043),(896,123709555286161),(897,103915527168159),(898,9187577558973267247304),(899,10551974491763392094230),(901,126451555524666),(902,3547423),(903,14499591230488700059682),(904,14647165183078376472610),(905,8597178146578054185105),(907,96217939001483),(910,3350823),(911,711654510145839137),(915,4243233054552609906714),(918,3449191),(921,1080943079298834479),(927,3219787),(928,1035943376841785478),(931,94908277609961269970452530),(933,3547447),(942,13208413748962376736809),(944,80273610948709),(948,711649014735487006),(949,1035908187906162790),(955,1080944184179867760),(958,3383631),(960,3481935),(961,3514703),(963,3187027),(966,10671562894),(969,702641815480746012),(975,1116972981198831736),(977,80273610948714),(980,1080950780377014302),(984,1035927977571672118),(985,7379494858986439647366),(988,16711876777),(1004,103916265373852),(1006,3449203),(1019,11745435801),(1021,1085463728604979342),(1026,113812541137055),(1030,8855364983771751915550),(1095,123708346933398),(1110,74960116147105199498666038),(1115,80273610948666),(1116,14462468055461750177808),(1119,927821796849270862),(1127,11812577437),(1135,98967590600828),(1141,851272699154243614),(1144,96218408689806),(1221,96768768434215),(1238,8264925050529462878257),(1239,136353267228750),(1240,309521584070553912365539541018),(1249,9150621011629736509529),(1252,3449209),(1253,10551803340134145040406),(1256,13872496542763753201752),(1264,13960339651),(1268,100953275647418391828496463),(1269,8855148803293056737310),(1278,127008761307302),(1279,1425454),(1282,10671595655),(1290,127008089776263),(1292,91280319559469721832374286),(1293,932354533937168400),(1295,4612194984015730008106),(1315,113811198828698),(1318,3514721),(1320,788217356300206138),(1322,3449143),(1323,91282385702865980080119822),(1324,96768768655499),(1327,80273610948732),(1328,1008886590141939808),(1331,12349505692),(1334,15101296793),(1342,819735405792378934),(1343,96217939026059),(1344,616566985941785177053134708909),(1346,3547439),(1349,11745468573),(1351,3514655),(1352,136905573728409),(1357,87421711753363),(1361,1597590),(1364,11437499272096421175334),(1367,13208386729564038815782),(1374,1008893188419747873),(1378,118760745910409),(1390,15638012054),(1394,711631969956159518),(1395,1035913684591624253),(1396,1035951067315855456),(1405,1035914786183626779),(1415,132502963200105),(1417,14497112214),(1419,8486511180284925698087),(1421,8486322025807343861928),(1427,1085495068377850032),(1429,927828394320977935),(1430,644057631560024080),(1431,13872496542762679066649),(1432,1116979576859156510),(1433,3416435),(1436,11585118260682304167978),(1442,55617118538808251510825103),(1443,127007553347789),(1444,1630414672786972770),(1445,13651153631026661179442),(1449,12323397862743259406350),(1459,13208332681418425950255),(1460,12322785372643577421855),(1462,13651707639209487368242),(1467,1080992019109970070),(1468,927828395126538267),(1470,1666466560019808306),(1478,127007485771923),(1481,13577312604388730871887),(1486,8486322025257252274310),(1488,3416427),(1489,1116991675178483832),(1493,594258975374820855939447635982),(1495,927808051544481870),(1498,1085491220020134095),(1500,14020088508102268911676),(1510,14496882823),(1514,98967590600762),(1518,6288294709540321106910483858055195),(1528,1482928),(1529,9150269686871960772624),(1531,11437499272096421175318),(1536,136904768684244),(1539,15101264077),(1541,113811198828691),(1544,1507501),(1545,15101296841),(1548,6715398548333900587023),(1550,123709823754385),(1553,118757323251847),(1555,11437526291494759424041),(1556,11585037196439035723823),(1557,13356005721448725102666),(1558,109412682498185),(1563,8117414164280441520267),(1566,1080987069696835665),(1569,12349448337),(1571,13960241230),(1575,12322933991431280402446),(1576,1000289707918863523600560095266),(1577,12349415569),(1579,1630361895557636173),(1581,12349464721),(1583,6789090952341408063623),(1591,96217938968711),(1592,14497235079),(1593,114363102478471),(1596,1441849),(1597,79172958330896),(1616,10671562899),(1617,127008089751687),(1619,810742502202261534),(1621,594278926414552331282430550159),(1630,10671538315),(1634,111225787599529900205940815),(1645,499761),(1654,1666466560019808338),(1669,101716571013289),(1681,118761349963929),(1682,8597155617034575487126),(1685,8855148809893817745441),(1690,14020088512500852293692),(1693,136904701657289),(1695,132506722107537),(1696,1085495067505197165),(1698,13652112894998512156756),(1699,113810125045905),(1702,16174743697),(1706,127008089825415),(1708,10671595670),(1719,16711549081),(1721,136905372664009),(1723,136904768684185),(1727,113812742193227),(1729,10671595667),(1732,921139219441970303187357958226),(1733,108207753123015370616922210),(1735,14353233284987550974036),(1738,1085463728873414798),(1741,896312544523829383),(1742,96218408665226),(1745,123709823770769),(1746,11812544665),(1747,11342651537),(1749,11611119761),(1755,1049465169229701254),(1756,127005338452137),(1758,66498447057536491931697290),(1765,96768768712870),(1766,12349415561),(1768,11745353863),(1776,16711549097),(1778,15100256345),(1780,15100223569),(1781,7969939295830436675730),(1788,12416573609),(1800,13355929156955920621615),(1808,15101264029),(1810,9150233644879191466009),(1811,1121498023584841758),(1812,1080981022584717456),(1825,8855364996965891448886),(1826,819740897712529435),(1831,7600878300365559554063),(1836,851277098341736590),(1837,16712007861),(1862,103366442475689),(1869,8855148803289835233310),(1882,98967590600810),(1884,927840490828922958),(1885,8486430115490425069607),(1890,16712081577),(1891,1769667),(1896,100059182391339),(1897,1008905284121591904),(1905,13651108582381641228307),(1906,132506722099345),(1914,1035886192102858791),(1916,109412398870107956040917039),(1917,12617900177),(1919,12617883793),(1927,123617129618052973334986786),(1941,12147990681),(1965,96768768704678),(1973,9187527987483609186358),(1979,1121528813870317752),(1983,927827845304074318),(1990,132506721951920),(1996,16712007833),(2005,927828388549615631),(2009,8855364976073895190575),(2011,7600770206280807202849),(2014,127558852591655),(2022,1116976276981882938),(2024,127558852329543),(2025,810742502202146832),(2041,101166680875153),(2048,16174653597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2260842 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1944145829109b9 0x8161b786e50762 0x24b445a8733035d 0x98c112801b040a) (w 0x190408e81f1074e 0xb2c1ee83b70056 0x6be08587eb0f96 0x2e8c00d82630409)) (q (w 0x6bc3cf892b130e 0x6641db83cb079a 0x72c255840f07ba 0x153c0be8307073e) (w 0xb2c29a85470a9a 0x6040c58e211b06 0xc9c015804500ba 0x17607480e10176))) (q (q (w 0x3a641f82091111 0x121c0b784cf188d 0x221c104883c82df 0x10042b78ec68303) (w 0xc2405c82ea835f 0x4c00b800d01be 0xf9c17884ae83e3 0x641d388df1d6a)) (q (w 0x1ddc45f8229044a 0x153c0be81cb1ba2 0x29fc0248d830056 0x122a0e5ce211516) (w 0x4cc24142058826 0x604162830b02ea 0x44c01480e9040a 0x1744ff818b0396)))) (q (q (q (w 0x15f42e080bb064e 0x16fa089c0e10b7a 0x3840c581130066 0x20dc10488808067) (w 0x3a416282f10976 0xcc25584d502ea 0x72c089854f02fa 0x27fc07080bb064e)) (q (w 0x1f62019c18b00ba 0xc2405c80cd1cb2 0xcc074cc5b1df6 0x38402e89ff0316) (w 0xf2438083128067 0xc24162805d8a9e 0x342c1d340e1819a 0x5c0d780df0d12))) (q (q (w 0xd4c070800d0026 0x44e0158c5b1df6 0x5d644b82031055 0xf9c13a8a8b1eb5) (w 0x22a0c0c281060a 0x22e1aa84270b2a 0xf941f183051fa6 0xc9c54582030302)) (q (w 0xcc08980d50176 0xc140458ca68303 0x22e54583e507c6 0xa41b481710b19) (w 0x37841f382b506fe 0x22ac4758893060a 0x44c06a81810116 0x2ec193802b008a))))) (q (q (q (q (w 0x22e05d80990066 0x44e05d8dab0db9 0x25d41798f8d12dd 0xa0c1d18187123a) (w 0x226c4b388c113fe 0x1141f3896d045a 0x22c01980bb0056 0x5c17241138226)) (q (w 0xac08980cd001a 0x159c06641138066 0xbcc4ba41718056 0x25bc4b388c112da) (w 0xc640b8889b123a 0x2ec01580450226 0x44e04589ff0066 0x15340be84731839))) (q (q (w 0x1c042394171912e 0x21c20b8c1710b7a 0x21a4022836305e6 0xac04589ff10f6) (w 0x3940b881fd1102 0x44c05d83270066 0x61e18685bc8303 0x13841998713164d)) (q (w 0x61c0c08d2b0632 0x3940b881fd10ea 0xcc05d83270226 0x15dc2ca80d481cb) (w 0x22a2089c03301ca 0x110c3b841819c4a 0x90420c8059030f 0x125c24a850d0c06)))) (q (q (q (w 0x20e417c8303020e 0x4fc0ab881f105a 0x1e0c1c485150406 0x62e1b7874b04ae) (w 0xb642088fbd1141 0x3a6c44c8c4f0a1a 0x2a140c5881d114a 0x95c1b785f70f06)) (q (w 0x6041c48b2b0a2a 0x6b429a854f0956 0x12408985bd0b7e 0x39406a857702ea) (w 0xc9c019808b13fe 0xce01580450176 0x220a045c5511c41 0x161205dc8890906))) (q (q (w 0x20f441f8c7b01a6 0x4cc44940d383fe 0x2ec06988a91156 0x15f42e083eb040a) (w 0x22c2a885bd0996 0xd0c2e040d38066 0x16f4069808b0996 0x34e01480330aa2)) (q (w 0x12c2a883130b79 0x8da025c03301a6 0x3b1c0c28ff31e56 0x3b1c0c28c531546) (w 0x18c11240d39546 0x13640ab40e582b2 0x5d66d380328227 0x6061e583cd11bd)))))) (q (q (q (q (q (w 0xdfc1d283691745 0x3b4c01485ab07ce 0xf941e583cd0302 0x6160ba804b0066) (w 0x7843a58c7917ed 0x2e8c69a89b11012 0x2f5401483291ade 0xf2c1e688eb0302)) (q (w 0xac0228033076e 0x6061f2818502ea 0x68a0c2c15918bd 0x11e0968273008e) (w 0x8a403c81b503a5 0xe6c0968185008e 0x1bc17987a2808f 0x6ec01580450052))) (q (q (w 0x44108876117aa 0x329c037c00b002a 0xcc0698047097e 0xc244ff830f02ea) (w 0x1bc25f40478302 0x27fc02383cb11d6 0x5d40c08309061e 0x329c1008ed2808f)) (q (w 0x126c5fb406f84ee 0x4dc181407986d2 0x1ba038c24300e2 0x12c01983d11dfe) (w 0x160401440d3808e 0xe9445486eb059e 0x219c025889b0066 0x606621812d808e)))) (q (q (q (w 0x4b40c08c53194d 0x11c0ba806e825b 0x1c7c4b6406f8096 0xb9c11c836082eb) (w 0xdbc4ff81e10e96 0x21ec19482c70c12 0x11410082cf10d2 0x2cc43c41818056)) (q (w 0xac02281750302 0xadc187812d076e 0x1bc023804b0dd6 0x3532037c02901a6) (w 0x2ce019806f0736 0x34e45282011105 0x25ba096cbf100dd 0xbcc38f40d381a6))) (q (q (w 0x34c01580450dd6 0xc244ff804b0166 0x21ec43482cf025a 0x2ba059c0470402) (w 0x24740cf86eb0782 0xac02280b310f2 0x229a057c04b008e 0x752059c8a90b02)) (q (w 0x2cc548866f0386 0xcc1cd83c10b0e 0x224c375804b1136 0x11c03780af10ce) (w 0x139408940478096 0xa2c11d82410daa 0x2a1416b82d90522 0x11c1b9406f86de))))) (q (q (q (q (w 0x225a057c0330096 0x34009801701e2 0xe2c020800a8167 0x18c117404182b2) (w 0x11c55e8033029e 0x16e447540d38096 0x3c655e83cd0742 0x21c08b8c23031d)) (q (w 0xf7a089c1590082 0x4b61d0818d04fa 0x21c076844102c5 0x8bc08d812d002a) (w 0x77402f811301a6 0x2cc55e803303ae 0x56057804b008e 0x541cc83a11b99))) (q (q (w 0xcc0258047157a 0x4ac0778dcc80bf 0xf34020805f045e 0x12c0238abd002a) (w 0x63202fc033015e 0x104069805f01e2 0x2af40198015079a 0x56057804b008e)) (q (w 0x1062aa81590085 0x1040698ac5031d 0x2af401981cf0aaa 0x5402580470166) (w 0xc440f28ed2802b 0x8ba020c317157a 0x3694005c00b0022 0xcc00a81270082)))) (q (q (q (w 0x2bc0258047157a 0x2af40578041119e 0x22aa008c04b008e 0x1064ba883f040e) (w 0x35dc1d280e51a49 0xb414240438aae 0x38a016c1950a62 0x10c005802d00c6)) (q (w 0x2cc2ab83a51aee 0xcc00a8127015e 0xb60258047157a 0x10e019815901a5) (w 0xc7c33e83bb0691 0x247403783d90706 0x17e46089671136 0x540938c110015))) (q (q (w 0x12c0238abd015e 0x25402f406f8066 0x21e18e81d080bf 0x21c44d805f105d) (w 0xf54178810b0f96 0xb4015804507ce 0x12c02380150242 0xcc03787f713fe)) (q (w 0x81c143405f8022 0x8ba043c83500df 0x34e52c82ed0a76 0x2043c184971f65) (w 0x109461e8b2b04ae 0xac02580111946 0x6242988411008e 0x10c019801500be))))))) (q (q (q (q (q (q (w 0x125c7bf81d88103 0x38e61e8b2b0b32 0x38c17b806f1435 0x1e0c3a5872d00e2) (w 0x95c1b783d90f96 0x2cc55e81150216 0x1be208821f07aa 0x1cb43e582d1010d)) (q (w 0x125c3bf877d1392 0x107c61e8b2b1f6e 0x1fc037842d0836 0x14c40408411045e) (w 0xf54097802b008a 0x3c41bf8043005a 0x27fc008821f0312 0x17c1d0800b1516))) (q (q (w 0x2bc0198015024e 0xb60258047157a 0x2a2c4d684bb12d9 0xe84005802d12de) (w 0x2af400880af024e 0x5402f804b008e 0xc04069406f8066 0x25ac12f864713fe)) (q (w 0x36406d82f7084a 0x20bc0158045187a 0xe84005802d0a62 0x2af400880af024e) (w 0x17c0c4804b008e 0x1bc0218033002a 0x2e02580470082 0x461f181c708b9)))) (q (q (q (w 0x6342aa81510f65 0x2fc41f183590322 0x8b400581550f1a 0x4b200ac0330736) (w 0x89454d810f079e 0x1e3403281550456 0x71c5a2402d8da2 0x2a8c01683cf0022)) (q (w 0xf8c1f382bd0f1a 0x2a008c6d102aa 0x29b4530402d824a 0xf044d8857d0b0e) (w 0x6643c981b70652 0x10e29a83688083 0x1e7c52f8d590081 0xa400a8011074a))) (q (q (w 0x194016802b008a 0x2c0aa86d10f1a 0x10c29d40118066 0x1b14443402d86fe) (w 0x299c0cc802d1256 0x8346ac8888805b 0x162c247883f12ea 0x543c68011004e)) (q (w 0xcc00586d102aa 0x106381827a804f 0x6c453383a50059 0x44013878d0da2) (w 0xcc0058029002a 0x7a2005c02b008a 0x6cc2bd4011876e 0x10ac2de401589f2))))) (q (q (q (q (w 0x16542bd83f7004f 0xce0cc82c2805b 0x10e298824f0a65 0x169c65080230f45) (w 0x2c23684b512ba 0x1e8a023c559106e 0x1b4429d80650236 0x11c29a878d1a46)) (q (w 0x1e8c0318880808f 0x31c409b814f1396 0xca42b684ef0a5a 0xa412b8a8f124a) (w 0x155c1d28a910cde 0x228c015890d0016 0x18c3d1404b808e 0x17e2968c71029e))) (q (q (w 0x17c2778b4b133d 0x249419483ed1666 0xa6a02fc02b121a 0x100c36a8725184e) (w 0xecc02983bd09b2 0x5140a186910caa 0xca4383861b033e 0x19402f888080cb)) (q (w 0x2c4bd88cd124a 0x11c451802b121a 0xdbc372874b0e1a 0xf0a02fc04b133a) (w 0x1b44cf4065870e 0x267400580d11102 0x1b602f85350096 0x5141f9877908b1)))) (q (q (q (w 0x19340d281a701ee 0xd1c4ae814d014e 0x2c466806d13fe 0x11c451802b121a) (w 0x45c232854b0b96 0x11e2ef894300be 0x2664170851b12b9 0x2492037c5cb0016)) (q (w 0x17c29a806f008e 0x10fc5f88eb4808f 0x12d403d88370632 0x2c4ae846d0956) (w 0xdb404682fa80df 0x182c4ff8671069e 0x1314036837d133e 0x45c29a804b133a))) (q (q (w 0x17c2a585551286 0x24344928047131e 0x45c29a806f0056 0x267a036c94300be) (w 0x1b44cc849f0ce2 0x12c4ce8047131e 0x11e014805f0a6a 0x14b2025c3a11d19)) (q (w 0x367202fc4f902be 0x1e0038bcd0a76 0x1054036c0a308cd 0x25742328367026a) (w 0x1e8c56e8023022a 0x37ac27a8c0102d6 0x24944a1897b119a 0x217448688a3027e)))))) (q (q (q (q (q (w 0x23409e836080df 0x1c61b783670e96 0x228c09f806f001e 0xca429f85390016) (w 0xac4868029124a 0x21742a0899d000e 0x1e8a007c535008e 0x1c007805f02ba)) (q (w 0x52c175400f8a6a 0xb7a037c30b05ba 0x220441b807b8612 0x2c23685190982) (w 0x1fe007899f1332 0xc2c28c82df1101 0x3c005899f00fe 0x36dc27e825e801f))) (q (q (w 0xd1a03fc02b179a 0xac17b85490b96 0x10440524081801e 0xbc181852906fe) (w 0x10943d1402f826e 0x8c296853109f2 0x1d2c396802e810f 0xbe043836f07b2)) (q (w 0x15f463980150f45 0x162409484ab1102 0x14d40cb845b08da 0x21740058943005e) (w 0x2044c78243008e 0xac486800f13fe 0x267a017c99f0046 0x4ec0bb840b06f2)))) (q (q (q (w 0xca455483610282 0x263c01482430d56 0x2434005897b119a 0x2574023885d0056) (w 0x1d2c0858795124a 0x3c4ff802f06de 0x114c17a846e8103 0x1a8c2fb8b930902)) (q (w 0x2fdc1bf83850702 0x27a401481370652 0x17c6aa87a30372 0x12cc29a85390a7e) (w 0x177c1a68999028e 0x1d2c05b88a30102 0x1f2c54787831666 0x95c1f6836f0f2a))) (q (q (w 0x2c4bd88cd0216 0x11c42e802b121a 0x27fc017895d0d12 0x2cba007c925001e) (w 0x267c08587eb049a 0x3c4ce802b121a 0x1232007c04710ba 0x158a010c01f0042)) (q (w 0x1c6a017c05700b2 0x55a023c2490806 0x1c64221809d034e 0x2fdc1b083870492) (w 0x17e1b7874b0652 0x2c2040c4bd08d9 0xa2411c859b161e 0x85410982da810f))))) (q (q (q (q (w 0x24341a8890e814b 0x2be48188fd10de 0x261a058c40b0f4d 0x14d401a40b38c82) (w 0x2de0668826806b 0x26e197809b0e75 0x2caa069c21b13f9 0x21417b40cd819a)) (q (w 0x12b42c1851c81b3 0x1c343c1803481b7 0x12d41b7825708da 0x17442e98b92806b) (w 0x105429b837881c7 0x3aa072c0db0b3e 0x3c3c1e18aa904d2 0x1a9c16380e50e3a))) (q (q (w 0x27fa075c3290ce2 0x5140f740ed858e 0xd9c036813481e3 0x43e1d6836080db) (w 0x77c0f780cd0b41 0x18aa066c257151e 0x2fda089c28f0c76 0x70c3e541158aea)) (q (w 0x28c0f740e381c6 0x45e0d384670272 0x124a08dc37b1235 0x10bc21884390a22) (w 0x28c07841218e7e 0x1c345a981ee81e3 0x49e3ca877d0f42 0x1a02095c57d0af5)))) (q (q (q (w 0x35ca096c4f50a92 0x14d428d412f8aa6 0x1a1434d413b9d8e 0x3b1c2ab816a827b) (w 0x50600680171546 0x1a0438284ef19d9 0x233450f88dc828f 0xba20a5c2150432)) (q (w 0x15d444785bd083e 0x11a0a7cec7026e 0x694023c2670426 0x4d45fb8361013a) (w 0x3b1c0a780cd06ce 0xf6452a83290bbe 0x54612b8a8f01e2 0xdfc4ff8c5b17e5))) (q (q (w 0x15d408a82bf0222 0x2a3c0a88551004a 0x961ec8a5504ae 0x53c09a8e2116f1) (w 0x72408a411183be 0x295401281110aa2 0x101c070402587b2 0xd9c4ff8097104e)) (q (w 0x33648d8919019a 0x332070c025029e 0x9407085510aea 0x16f438082e8804b) (w 0x2a3c30d835701c3 0x240447e825710de 0x9408ac06702e6 0x332012c0290056)))))))) (q (q (q (q (q (q (q (w 0x153c0a7811102a2 0xa408a8029004a 0x183416440258056 0x240c2558e43096a) (w 0x3b44b640cd8056 0xca44b388c10132 0x9448e80ed92ea 0x159441880ea8223)) (q (w 0x1c8c184829b0722 0x14c04683f305d6 0x7b410a82890556 0x50c0ef86910caa) (w 0x1ff43f58795028a 0x295412b8a8f0386 0x26aa029c9ff07b2 0x12c420686730cee))) (q (q (w 0x19ac24b84e50baa 0x14c42778411042e 0x1f7412b87830a5a 0x34442240eb87b2) (w 0x26aa08ac8d110d2 0x128c20a866b0ce6 0x12c408a846707e2 0x146c23681290166)) (q (w 0x67c15280eb0a6a 0x27fc02981a703ce 0x4fc0a281370bbe 0x70c3f580350652) (w 0x163a029c3d90fba 0xbcc28d84eb0a06 0x8ec15782ff01c6 0x1164307859d0c4e)))) (q (q (q (w 0x1dec3c8873501ee 0x186c23384e5034e 0x29c052814d054a 0x2a3c5428053014b) (w 0x95c1b780350f2a 0x50c2ef83290386 0x3444384053828a 0x7b4293819b0236)) (q (w 0x24b4072840b013a 0x29e2cf88b5123e 0x34fc16d85f702b5 0x102c255811b00ae) (w 0x247c07286710a4e 0x534496859f116a 0x209c05389ff1f56 0x1fac5478783150a))) (q (q (w 0x95c1b780350f2a 0x5140a181df0216 0x444029884d1256 0x13d41354053827e) (w 0x9c202bc52d0a62 0x8e410982ed00be 0x28c0d289ff06c2 0x193452a808d012e)) (q (w 0xca41ec8367026a 0x394496405f8bbe 0x8e41b0832b0816 0x27fc413830905da) (w 0x23404e80970146 0xd9c326879514aa 0x22d448f810b07b2 0x444029805f1256))))) (q (q (q (q (w 0x11b462d8c3c80a7 0x1e4296837f0a6a 0x1d1c5a580d109de 0xca44aa896312ca) (w 0xf643ee8a551236 0x2c202fc36f0dca 0x133433485c70522 0x255c4b289af058e)) (q (w 0xf643ee8329117a 0x214c02f89ff00f3 0x4dc0a18145027e 0x246c01285df03be) (w 0x1e4124405f80a6 0xe1c00f84430e32 0xdac1b08051034a 0x295402f8367026a))) (q (q (w 0x246c45e832907b2 0xa42ef805312c6 0x2a44284852c80a7 0xca402fc3a50aae) (w 0x206203cc91d10aa 0x210203dc07b04b2 0x219442b8845009e 0x27fa027c07b00d6)) (q (w 0x177c194804f014a 0xdbc542810b0f2a 0xd412b8a8f01e2 0x27fc08d855a809f) (w 0x155c2388f770a62 0x13c4268827074a 0x50c09f8079006a 0x95c3c18025026e)))) (q (q (q (w 0x13e02983d90fba 0x2fdc0d2804706c1 0x3f427b40478652 0xdfc195829d043a) (w 0xbb411c830306c2 0x22d4413892d0612 0x2744ff8099008e 0x4d4326851f011a)) (q (w 0xac078804f06ce 0x95c54780250bbe 0x13e02983d914aa 0x4dc09f805f10a5) (w 0x3ae202fc91b0652 0xedc1ef80ff013e 0x2cac1698ff3075e 0x2de41bf801f008e))) (q (q (w 0x4d45fb836100a2 0x246c194805f06ce 0x29543ee86e5009e 0x177c0ef83d906de) (w 0x212a027c02900a6 0x21bc09c8599015a 0x24540e2858101ca 0xac45889070612)) (q (w 0x30b2029c07d009a 0xc6407c8599015a 0x12ac721886f0c22 0x5345b4861b0332) (w 0x1f402989ff1c9e 0x209420884f914fa 0xd402b85310a5a 0x240c48081df1946)))))) (q (q (q (q (q (w 0x42c3ca8913010a 0xac12b8783151e 0x9448288fd026e 0x245201ac04f0056) (w 0x1e5401a806d01ca 0x9448289130216 0x22c447e89071206 0x209201ac02b009e)) (q (w 0x29643e583090106 0x17dc7b585ed198a 0xac4868c01122a 0x78c48a40538bbe) (w 0x1df43e58c01121a 0x29f402989ff16d2 0x14b4204841109f2 0x177c65180570a62))) (q (q (w 0x33401589031202 0xd4042813700a7 0x13c0158025120a 0x17e1ce8efa80af) (w 0x1ae0cf85870931 0x54231847903b5 0x73c0318a7d021a 0x1ac437826f073a)) (q (w 0x172c00389151a76 0x33447e890103be 0x1e01580850c2a 0x5b420c801b02d5) (w 0x10bc2a284f90ee2 0x104421884690a52 0x1e042818b69092a 0x49c384851d0572)))) (q (q (q (w 0x1c4ff8e4f00d2 0x240c2ef81df00a6 0x3343448085120e 0xac0128905006a) (w 0x1e0148057009e 0x5a200ac22101a5 0x8c5c680150062 0x4dc2118aa3044e)) (q (w 0x12ac2364015800e 0x60c25380990037 0x14d42118367011a 0x134c13c402585ee) (w 0x60c253882f0b96 0xd9c211808d012a 0xd9c310846c8063 0x14d401289ff0062))) (q (q (w 0x5400382f70846 0x1e400d8b46802b 0x50429a854f032e 0xac09b813f05ee) (w 0xf643ee800703be 0x15241c9401b802a 0x107412585df05ee 0x6c1b3808d0b96)) (q (w 0xac06c8007002a 0x15841744007800e 0x1e0038028802b 0x267200dc2b71eb5) (w 0xfec0bf40258842 0x172c03786cc8063 0x134419c40358056 0x14e05e804f9b46))))) (q (q (q (q (w 0xbc4166811f07bd 0x8e42fb8fd080af 0x209c16c8601189e 0x139a031c9270e66) (w 0x1a034c5bf1826 0x287c48a40078016 0x1ec4486890f1da2 0x3e007896c80d7)) (q (w 0x90c4bb82c7132d 0xca43938bdd0426 0x2954149806b00db 0xac1b78a8507b2) (w 0x27fc014800f000e 0x2ee4277812a80d7 0xeb41d584510cda 0x242c3d8825d1856))) (q (q (w 0x243c00780290332 0xf643ee810b0ffa 0x245400383ed1742 0x366c5ce406f8056) (w 0x35bc48940798952 0x141c18485f91096 0x2d41ab8cc501b6 0xa5c22880791206)) (q (w 0x1ec412e8c2b0512 0x242c0358099001e 0xac48788b1120e 0x2e8408587cb0f2a) (w 0x74046800707da 0x1bc09a81ed0052 0xac12b8a8f122a 0xb7c79586f880df)))) (q (q (q (w 0x1c0ef8afb10b6 0x19a428084f280f3 0x1e42e2807b8cda 0x51409f84670f16) (w 0xca40d283d90fba 0xa3c2cd40798296 0x171433483450c6e 0xd8400f8403008e)) (q (w 0x52c03c836717ee 0xf643ee8a550596 0x7e19481a5034e 0x13cc3c4803b0009) (w 0x19b4334866f0a02 0x26444688b6d0b8a 0x1cb452a8329003e 0x69c00383d90fba))) (q (q (w 0x1ac0078029034a 0x2ddc7cc401f80de 0x1814032403b932a 0x1b54025803b0ce2) (w 0x25dc4cb885b0776 0x1ec2e28991076e 0xa5c21b80050f12 0xca434882ab042a)) (q (w 0x42c3f580290caa 0x51409f83d90fba 0x7c09a81370286 0x1c037806b001e) (w 0xee2358456803f 0xd8200fc00b003d 0x202023c64d1d76 0x43c346404b8a7a))))))) (q (q (q (q (q (q (w 0x34442d40658486 0x1e2c03d85c515f6 0x51409f811508ce 0xca4003864903be) (w 0xd82035c1a5033e 0x1f7403580711316 0xca418583d914aa 0x1be00f800f00d7)) (q (w 0xbac03cc2890b91 0xa8c54781ed011a 0x7c185832900de 0x113408b852280df) (w 0x241c4818357054a 0x95c54788251162 0x166c01d856280fb 0x1dec3c5807b075a))) (q (q (w 0x69c1ec87dd0272 0x35fc2b1403b834a 0xbb41ae82890072 0xec1b3808d05d6) (w 0x212c03e84870046 0xc2c0cf886f01a2 0xac3d888b11216 0x10cc25c4039800e)) (q (w 0x123455784fb08d6 0x8e412d859b0ac6 0xbac17680c90512 0x113c046801d06ae) (w 0x1cb401c813503da 0x209412b83d9151e 0x242c48089070f62 0x3c003802b00de)))) (q (q (q (w 0xe6014801f0616 0x7b404680791b29 0xca403582a3151e 0x37e402f403b8616) (w 0x2c3c2cd405f9a9a 0x1fec0438d9480d7 0x17c437861b011a 0xec4858257151e)) (q (w 0xa418580070056 0xe6007801f0072 0xf6452a829300d9 0xa4003836f150a) (w 0x1044021403b93fe 0xc8c1dd860e8087 0x393c16a8c1880bf 0x77c015859d155e))) (q (q (w 0x141c0a4406d93fe 0x115c48a864d06f2 0x69c0d284670ef6 0x70c3ca88b1120e) (w 0xa4c485859b08d6 0x240a037c0070056 0x1bc0a68089088a 0x1cb4542806d048a)) (q (w 0xf641b785630c62 0x27fc14987b10b36 0xac003803b1216 0x26c0f6403b8052) (w 0x4d45478103067e 0x1b612b835f0b62 0x7c00780390075 0xac0768904803f))))) (q (q (q (q (w 0x7e0058029003e 0x6ac24b843109e1 0x246c08d859109d6 0x42c3ca891d123e) (w 0x79c49382570f06 0x23f40a181450816 0x22d4492870b005e 0x2abc21984168073)) (q (w 0xee492892304aa 0x121c01d836500f5 0x110c3c487710072 0x22d40a28143000a) (w 0xf643ee872d11fa 0x16492870b005e 0x48415485fd1171 0x24b423b825d198a))) (q (q (w 0x42c3e58925123e 0x246c49382570f06 0x14142818c570236 0x247448d859109d6) (w 0xfb45d0810b0f2a 0x248c492870b124e 0x13c201cc007003e 0x95455780030866)) (q (w 0x8e4055840b0356 0x8c0388d9d0656 0x42c3ca88b5123e 0xbc16583d90e5a) (w 0xd9c010808d0e16 0xe42438923124a 0xac48e88fd000a 0xb2c00f8927000e)))) (q (q (q (w 0x167c49540038052 0x315c26c8471081a 0x13ac04e88270a06 0x247c48d859109d2) (w 0x1e54492891d116a 0x249c1f68ba10216 0x213412b8a8f03da 0x23f40018135027e)) (q (w 0x7c003870b0056 0x860218254800b 0xcec2cd840318a1 0x367413f8289009a) (w 0x8e411f82ed05de 0x22d448f80050042 0x4dc49389251246 0x23f409a8143028a))) (q (q (w 0x2a3c00181ed011a 0x1c015801f04ae 0x61c20b40038052 0xcda002c1450286) (w 0xc8414a402184ba 0xd9c1b080a10656 0x213201cc3d914aa 0x8401c813f1f32)) (q (w 0xbf42fb85fd1256 0x22d448f864504aa 0x90c1ec872d124a 0x1c491802b11fa) (w 0x249c00189ff0052 0x222001c00b003e 0x121c7728005005e 0xb2c3858925116a)))))) (q (q (q (q (q (w 0x90c12a84330bee 0x1cb4322892311fa 0x16003802b07b2 0x1cd417f84f102f1) (w 0x8d413681ab0816 0x1a34323802f051a 0x1448d8fab029a 0x90c32282550866)) (q (w 0x248c45a891f03be 0xf643968925123a 0xa438580030c92 0x23f40a18145000e) (w 0x24b2002c02b003e 0x8628584ab0ad2 0x18a4278805b0815 0x12ac31884910b36))) (q (q (w 0x10cc2fb86630cbe 0x8411c8255155e 0x27fc18580d110e2 0x4fc0a1884d000a) (w 0x248c45a891f028a 0x1cb4492891d11fa 0xac1f68ba107b2 0x1c014870b0006)) (q (w 0x3b944134005803e 0x19147d580950bee 0x8600381df0056 0x8e4144806b155d) (w 0x27fc18582ed05d6 0x141b3808d0042 0x1cb449289230052 0xc003801f07b2)))) (q (q (q (w 0x109407340038016 0x15d42a880c2800b 0x23f448c801f8006 0x1429740218056) (w 0x4c458984c902ce 0x14c2a885c10b7a 0x1609b80030aea 0x111c21d852b0245)) (q (w 0x17046038e2909ce 0x101c01cc5510116 0xee09b80030aea 0x8e417782890729) (w 0xca45fb836106fe 0xdbc37283d914aa 0x209a021c367011a 0x36f2026c53501c2))) (q (q (w 0x130c28b81350332 0x59c0118053000a 0xc2ca85bf0b7a 0xec28f80b680a7) (w 0x95c54780531236 0x16e01588fd0006 0x88c25486371691 0x1c2c12a86f30822)) (q (w 0x209c04884030662 0xc0c1bf833d18b6 0x6740468d9d0472 0x1c409a8367020e) (w 0xdbc3a58023000a 0xfb45d083d90e5a 0x1c49188b5123e 0x1ae492802b11fa))))) (q (q (q (q (w 0xc2403a837107ad 0xd9c413808d00df 0x1ac48d803b0a3e 0x23f4493805b10e2) (w 0xac0038257151e 0xec021802880b7 0xc03380530087 0x1c2029c05b0056)) (q (w 0x160118005064a 0x8e403f82fd1225 0x2340148d9d010a 0x2434487886f0c36) (w 0x2a3c01180051216 0x1c1ec872d04ae 0x16029805b0056 0x10e002804300b5))) (q (q (w 0x186c046806f06ad 0x14c002804310de 0x1c12b8a8f00b6 0xa002c00b0056) (w 0x23402740438092 0xf60018367007a 0x21bc0b9819f00d9 0x8400f88b1121a)) (q (w 0xac00180c3007a 0x2c00289ff0086 0x11c1928faa803f 0x1d2c0ef803b06ce) (w 0x27fc003802b06de 0x532003c01f000a 0x19c481886f033e 0xac001800711fa)))) (q (q (q (w 0x2c00f800513fe 0x1e001816f000b 0xc00285950359 0x8618582c4803f) (w 0x2cac2ba8e4503d9 0xdd401089ff0b42 0x1412881df0532 0xac0038257151e)) (q (w 0xdd2003c01f0006 0x7c00380d50532 0xc0ef800504a2 0x21d42ca857a800b) (w 0xfdc1fc8199033e 0x4dc14f8b12800f 0x2c48c8007026a 0xac00180051202))) (q (q (w 0x2a422186e88007 0x2cb40fb4005803a 0x2fa003c0031126 0x1200ec0bd0612) (w 0x1aba002c0510202 0x1cdc20182ff00b2 0x22ac59c870f0446 0x9041b28c29055e)) (q (w 0x1450c859d04ca 0x1b9454284870202 0x35c1f68ba106de 0xa4c001888b113a) (w 0xdfc02b400593fe 0x7e1b786e506d6 0x2a1450c859d064a 0x864ff800306de))))))))) (q (q (q (q (q (q (q (w 0x90438786e90151 0x30a41b083bf0476 0x1b941498b390e96 0x22ac0108051064a) (w 0x351c445889d06de 0x66400389ff0006 0x74002848701ae 0x121c06b80070046)) (q (w 0x6646a380031146 0x22ac1a687a8800b 0x14001817a800f 0x8c00e89ff001e) (w 0x30424781b68043 0x8c00e89ff001e 0x1600280211a8e 0xc2c28582e31635))) (q (q (w 0x12ac4f587b91b16 0xac09484910a6a 0x22844ff83d90e5a 0x2d242bd401d8006) (w 0x13bc00e857d0d52 0x1714334866d1662 0x2e841ec87dd1142 0x7600188ab07da)) (q (w 0x2cbc43380f31085 0x22ac4548b310b02 0xee17882de8043 0x27ac3d482b300c2) (w 0x27fc00e8021006a 0x226c08587eb0f96 0x22ac4498329001e 0x171401f401d8006)))) (q (q (q (w 0x7a01ec8a10576 0x23c50c859d0002 0x42437a86fd0352 0x309c5a58b2f0446) (w 0x1d2c54288a91662 0xf643ee810b0fd6 0x17c165888b113a 0xca461483bf0782)) (q (w 0x22ac449836f0dca 0x1c11940018006 0x30a401e8001006a 0xca4455801d0596) (w 0x42c3e5836f0dca 0xfb45d083d90fba 0xc40e889b1126 0x140148199001e))) (q (q (w 0xc0471380208003 0x27fc1db83e507c6 0x42c3f587270caa 0x226c00780010052) (w 0x1a5a000c0031126 0x291c0658c0b039a 0x1e08c81b6800b 0x7dc0638125116d)) (q (w 0xf8a003c023000e 0x6641db81f509c6 0x7619487271852 0xdbc372874b000e) (w 0x8c00289ff001e 0x2d9a000c0010052 0xcc0fa40078382 0xd841bf813707c6))))) (q (q (q (q (w 0xf9200fc3291552 0x23417881f7054e 0xdbc542859d09da 0x36401440338526) (w 0x16c466d8a56807f 0x1de422b805900aa 0x44c31787110c72 0x241c3d8805f0b36)) (q (w 0x2e841b78a851162 0xa4015890b07da 0x121c485823d122a 0x144ff80331da2) (w 0xc44888fd0046 0x4007803f0056 0x31bc3cf403f8056 0x14d429d40438c86))) (q (q (w 0x59424781f9019e 0x3cac2424047940a 0x2cbc43388432002 0x1fac4548b310b02) (w 0x6fa024c8ab0386 0x1642020c0410462 0x2e4478404f9f9a 0x7d463781b680a3)) (q (w 0x54c72d838e80a7 0x7ca02acec50c1a 0x18dc36d405789f2 0x140c5c984150cea) (w 0x12c3ae8c570cd2 0x2b9428d84eb0bf2 0x228445288a90652 0x227444588931132)))) (q (q (q (w 0x42c3e58257149a 0x2e841ec87dd0e5a 0x14c4ff404b87da 0x13c17e81550486) (w 0x14e49189271256 0x1c5c09b81990769 0x2ebc03b4059997a 0x331202dc95b12c6)) (q (w 0x10c52f876b0bf2 0x744ff406b9ba2 0x1b943a5806b00db 0x16c08587cb06de) (w 0x1ae1ec87dd0652 0x2344e180650e4d 0x7dc368813713fe 0x1ac0dc8cbd02ba))) (q (q (w 0xca45b6805b0a36 0xdbc3a5812500a6 0x12c1ec87dd0e5a 0x12e01f8003001e) (w 0x19b433784ef0279 0x146c57285350cd2 0x226445088a50652 0x14e1ec87dd1126)) (q (w 0xed425e802f07e1 0x4dc236812908ca 0x4f43a08535032e 0x19b46e8866f09de) (w 0x17144ff82470cd2 0x257c194801d003e 0x246c4ad8957117a 0x1f741b786e50e96)))))) (q (q (q (q (q (w 0xbe001805307b2 0x13bc2fb847d1b11 0x16e344813d0d36 0x1f9402d866f1a89) (w 0x10b420683fd0f0e 0x14d42818c57028e 0x1c2c2c8811b09d6 0x95c526891f124e)) (q (w 0xfb45d083d90fba 0x17145be813c80b7 0x57407a876b09de 0x146c29a8dd1024a) (w 0xc02983d90fba 0x2402c877680cb 0x744ff8dd100ca 0x1d2c017805b0652))) (q (q (w 0x12c029836f0dca 0x26001803f001e 0xa4c77c80071c21 0x25ac57489ff162e) (w 0x2474460896f0132 0x1cb4007802b12ce 0x241f68ba107b2 0x1b4450a81b6800f)) (q (w 0x224c2c8804f0a6a 0x30dc07740098006 0x6f40cc83e310ce 0x27fc6148727076e) (w 0x1b9402b87690042 0xca408587eb06de 0x14d40d08a150afa 0x2264452851b09d6)))) (q (q (q (w 0x1892010c257149a 0x27fc11c85f107a6 0x1d2c2e5801d003e 0xc010836f0dca) (w 0xfc00780070012 0x23403189fe8013 0x22dc0fb8a5103f6 0x1e0c6aa8125036e)) (q (w 0x1f2c1b78a8504ae 0x164429a891b0216 0x15fa010c0031126 0xc45580610076) (w 0x24c5d5402f801e 0xf941f182f11c4e 0xbc4ff8c29076e 0xca41b786e5001e))) (q (q (w 0x2264452880d0042 0x11f44b2402f8006 0x1a5c0fb403b92be 0x30f401d8497011a) (w 0x17d402885f70822 0x7c4ff82390be2 0x1e0c2e5800f003a 0xdbc372874b04ae)) (q (w 0xfc0048021005e 0x2640364007800e 0x1b94003889b123a 0x3c001836f0e96) (w 0x2618582ac800f 0xc44980491135 0x29446e881b68043 0x363c206402f824a))))) (q (q (q (q (w 0x1244281868b18ae 0x2e841ec87dd08da 0xc646a0403b87da 0x12d424488270c52) (w 0x2d9c2fb803b0956 0xac01789ff0c8a 0xfb45d083d90e5a 0x167c3858923123e)) (q (w 0xf9a01dc257149a 0x126015830b01ba 0x8401b803b001d 0xf9201dc92b1236) (w 0x8e418580490036 0xec00e801f13fe 0x1b943a5800f0042 0x2a04713401b86de))) (q (q (w 0xc2c1f383e51f1a 0xf4614403b8056 0x22ac194803b13fe 0xf9201dc0031126) (w 0xc2c0248bf10542 0x21342268826807b 0x300436881fb0a6a 0x49409681b7116e)) (q (w 0x17dc097891b008e 0x27fc396802b0c8a 0xfb45d0803b007a 0xdbc37283d90fba) (w 0xf44ff801d1d8a 0x6c762803b006e 0x1d2c37287dd1742 0x3c1b783d907da)))) (q (q (q (w 0x11c0db86d08037 0x24b43388b2f109a 0x15401080371256 0xde08587eb0036) (w 0x8e41858dcb0011 0x2600e801f13fe 0xdbc3a586e5006e 0x6c02a8021001e)) (q (w 0xa4003803f0037 0x861218032800f 0xe740fa83a31159 0xbc41f383e50362) (w 0x243c481857f016a 0x2414057802b120a 0xfc00780031122 0xde0158007122a))) (q (q (w 0xdfc25a8d4d1049 0x7d4456836908da 0x244c2c0886f0362 0x3b8c1af403b8056) (w 0xcc02f8341065a 0x1ec44ff811301f6 0x3b1402a803d1216 0xf643ee802b120e)) (q (w 0xdc01d83ed1742 0x240c48288fd122a 0x1c00780031122 0x1e014802b007e) (w 0xffc4f08cab0495 0x4ec498400f8802 0xc44b8935001e 0x400d8007128e))))))) (q (q (q (q (q (w 0x3bd400f40018052 0xdbc372874b003a 0x24ac2fc8644801f 0xac00789271246) (w 0x2742007c3d90e5a 0x17e433884c7009a 0x248c495891b13fe 0x6e493802f125a)) (q (w 0x1452017c1550071 0x2cc42db40339bd2 0xde44988a115ca 0xdc002800f13fd) (w 0xde1ec87dd0006 0xa200ac0150771 0x207201bc023006e 0x15e425b803982e2))) (q (q (w 0x22a445188990bf2 0x11f201dc8a51142 0x101c017403d896e 0xc01b803b005f) (w 0x22fc01e87a2807f 0x37442fc801914be 0x2db40ae80e90086 0x6c007832913fe)) (q (w 0x42c3f58029024a 0xdc01d83d90fba 0x6c4016400f8006 0x7a45a58ae709de) (w 0x265c01489230652 0x3c4c88995131e 0xec1ec87dd007e 0xca007c003006e)))) (q (q (q (w 0x17e4319847d018a 0x253c49f89531286 0x1f2c3fe800f128e 0x30a007c0010216) (w 0x165401340198a9e 0x17400c843c8037 0x15f425b8694804f 0x7c449880691056)) (q (w 0x250c01089ff100a 0x24644a3893f12a6 0x1ff40138401112e 0xc007810b0f96) (w 0x136c189400f8002 0x6b4378833302fa 0x250a013c00f0002 0x37c02489ff0042))) (q (q (w 0x5c44b8919127e 0x9c006c00d0026 0xa62009c00f0006 0xc0078013001a) (w 0xda4014400d8002 0x14d400a88430712 0x3e00180c31156 0xbc4014801107c9)) (q (w 0x22644558039095e 0x228c45488a5001e 0x414020400f8006 0x4e6dc89fe8023) (w 0x2002c00513fd 0x11400340018016 0x601580011202 0x225c0008193001d))))) (q (q (q (q (w 0x47445440078006 0x14d401480351662 0x17fc42182e9176a 0xc44b800704a2) (w 0xda44ce40078002 0x6429a8015004a 0x564cf89430186 0x246400c816f04f1)) (q (w 0x1d2c3728015003a 0xa400285cb06de 0x340008023000e 0x2c00640058016) (w 0x2e0078000800f 0xda2006c0130c49 0xa4007c55f1bca 0x42c3e587fd018a))) (q (q (w 0x24ac49289270c66 0x117a009c001125a 0x3c27f83c300e6 0x2ec42e80250266) (w 0x1fac1f6802f0036 0x2d2c4cc82130216 0x19c41ec87dd0652 0x3400e899d133e)) (q (w 0x1b942e5801f0472 0x14008836f0e96 0x1c005836f0dca 0x2e01480130002) (w 0x1c2ff82e90359 0x22005c0010016 0xa41b786e50e96 0x246444b89430062)))) (q (q (q (w 0xe00180070016 0x1740028001087a 0x414c80010006 0xc34481af0006) (w 0x4cc48a40038002 0x21bc0b085bd0afa 0x244c014802b00ce 0xac001800111fa)) (q (w 0x16f42be81ea800b 0xa4015806702c2 0x19c43788fd0782 0xc486890f122a) (w 0x1414c80010056 0x401580031202 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h61 h80 h95 h96 h107 h109 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2260842 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,Z781,(R u98 Z1731 98),Z2656⟩,⟨⟨Z282,(R Z3956 u117 117),Z282,Z282⟩,(R u82 Z1010 82),(R u98 Z1948 98),Z3007⟩,⟨⟨(R u1 Z417 1),Z4037,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1210 96),(R u34 Z2125 34),Z3458⟩,⟨⟨Z595,Z4146,Z595,Z595⟩,Z1397,Z2342,Z3684⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3899,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z866 65) 82),(R u107 Z1781 107),Z2696⟩,⟨⟨Z317,Z3975,Z317,Z317⟩,(R (R Z1071 u93 93) u117 117),(R (R Z2005 u111 111) u119 119),(R Z3121 u123 123)⟩,⟨⟨Z459,(R Z4058 u93 93),Z459,Z459⟩,Z1239,(R u107 Z2198 107),Z3517⟩,⟨⟨Z624,(R Z4162 u121 121),Z624,Z624⟩,(R u96 Z1437 96),(R u63 Z2392 63),Z3764⟩⟩,⟨⟨⟨Z175,Z3918,Z175,Z175⟩,Z934,(R u98 Z1829 98),Z2779⟩,⟨⟨Z341,Z3999,Z341,Z341⟩,(R u82 Z1115 82),Z2031,(R u63 Z3266 63)⟩,⟨⟨Z520,(R Z4093 u117 117),Z520,Z520⟩,(R u18 Z1297 18),Z2242,Z3572⟩,⟨Z694,Z1510,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3809⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3937 u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,Z969,(R u109 Z1893 109),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z379,Z4017,Z379,Z379⟩,Z1161,Z2057,Z3335⟩,⟨⟨(R u107 Z554 107),(R Z4111 u121 121),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1341,Z2267,Z3613⟩,⟨Z725,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2597,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,(R u98 Z1739 98),Z2671⟩,⟨⟨(R Z294 u66 66),(R Z3960 u126 126),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1023,Z1959,Z3071⟩,⟨⟨(R u1 Z424 1),Z4043,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1216 96),(R u34 Z2137 34),Z3464⟩,⟨⟨Z607,Z4150,Z607,Z607⟩,Z1404,Z2348,Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3904,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z903 82),(R u107 Z1792 107),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z322,Z3979,Z322,Z322⟩,(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z3194⟩,⟨⟨Z491,(R (R Z4062 u93 93) u121 121),Z491,Z491⟩,Z1248,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3536⟩,⟨⟨(R Z640 u45 45),(R (R Z4166 u121 121) u126 126),(R Z640 u45 45),(R Z640 u45 45)⟩,Z1452,Z2446,Z3784⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3922,(R Z190 u66 66),(R Z190 u66 66)⟩,Z940,(R u98 Z1839 98),Z2859⟩,⟨⟨Z345,Z4004,Z345,Z345⟩,Z1126,Z2042,(R u63 Z3272 63)⟩,⟨⟨(R Z536 u43 43),(R Z4097 u121 121),(R Z536 u43 43),(R Z536 u43 43)⟩,Z1311,(R u107 Z2252 107),Z3578⟩,⟨Z704,(R Z1526 u32 32),Z2512,Z3823⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3941,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z974 18),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z389,Z4022,Z389,Z389⟩,(R Z1178 u119 119),Z2061,Z3384⟩,⟨⟨(R u107 Z558 107),Z4134,(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z1364 u59 59),(R u109 Z2307 109),Z3635⟩,⟨Z745,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2619 u55 55) u59 59),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,Z830,Z1746,Z2680⟩,⟨⟨Z305,Z3964,Z305,Z305⟩,Z1037,Z1971,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z440 65),(R Z4047 u121 121),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1223 96),(R u98 Z2152 98),Z3489⟩,⟨⟨(R Z614 u80 80),Z4154,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u96 Z1421 96),(R u109 Z2356 109),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z910 82),(R u34 Z1801 34),Z2753⟩,⟨⟨Z330,Z3983,Z330,Z330⟩,(R u18 Z1089 18),Z2016,(R Z3199 u61 61)⟩,⟨⟨(R Z506 u66 66),Z4080,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1260,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3542⟩,⟨(R u109 Z648 109),(R Z1470 u61 61),Z2458,Z3792⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3927,(R u1 Z205 1),(R u1 Z205 1)⟩,Z952,Z1852,(R Z2881 u55 55)⟩,⟨⟨Z350,Z4009,Z350,Z350⟩,Z1140,Z2046,Z3320⟩,⟨⟨Z543,(R Z4101 u126 126),Z543,Z543⟩,(R u82 Z1323 82),(R u107 Z2256 107),Z3589⟩,⟨Z717,(R u63 Z1566 63),(R u34 (R u18 Z2557 18) 34),Z3829⟩⟩,⟨⟨⟨Z244,(R Z3945 u93 93),Z244,Z244⟩,Z995,(R u34 Z1922 34),Z2966⟩,⟨⟨(R Z400 u80 80),Z4028,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1182,Z2074,Z3399⟩,⟨⟨Z572,(R Z4138 u121 121),Z572,Z572⟩,Z1375,(R u125 (R u109 Z2312 109) 125),Z3644⟩,⟨Z750,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3895,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 (R u1 Z840 1) 18),(R Z1770 u43 43),Z2690⟩,⟨⟨Z310,Z3969,Z310,Z310⟩,Z1044,(R Z1984 u55 55),Z3117⟩,⟨⟨(R u65 Z449 65),(R Z4052 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1228 96),(R u98 Z2160 98),Z3500⟩,⟨⟨Z618,(R Z4158 u117 117),Z618,Z618⟩,(R u96 Z1427 96),(R u109 Z2364 109),Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,Z917,(R u34 Z1813 34),Z2761⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,(R u82 Z1108 82),Z2025,(R u63 Z3236 63)⟩,⟨⟨Z513,Z4089,Z513,Z513⟩,(R (R Z1287 u93 93) u121 121),Z2236,Z3547⟩,⟨(R u109 Z659 109),Z1506,Z2472,Z3801⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3933,(R u1 Z212 1),(R u1 Z212 1)⟩,Z963,(R Z1877 u45 45),Z2901⟩,⟨⟨Z362,Z4013,Z362,Z362⟩,(R Z1154 u55 55),Z2053,Z3327⟩,⟨⟨(R u107 Z547 107),Z4107,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1331 82),Z2261,Z3595⟩,⟨(R Z721 u80 80),(R u63 Z1572 63),(R u98 (R u82 Z2583 82) 98),Z3833⟩⟩,⟨⟨⟨Z275,Z3952,Z275,Z275⟩,(R u82 Z1000 82),(R u98 Z1938 98),Z2972⟩,⟨⟨(R Z404 u80 80),Z4032,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1189,(R u109 (R u107 Z2103 107) 109),Z3439⟩,⟨⟨Z587,Z4142,Z587,Z587⟩,(R (R Z1390 u95 95) u123 123),(R u125 (R u109 Z2322 109) 125),Z3665⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),Z2652,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,Z782,(R u98 Z1735 98),Z2664⟩,⟨⟨Z287,Z3957,Z287,Z287⟩,(R u82 Z1011 82),(R u98 Z1949 98),(R (R Z3012 u121 121) u126 126)⟩,⟨⟨(R u1 Z420 1),Z4038,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1212,(R u34 Z2128 34),Z3460⟩,⟨⟨Z599,(R Z4147 u121 121),Z599,Z599⟩,Z1398,Z2343,Z3686⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3900,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R Z900 u2 2) 18),(R u107 Z1789 107),Z2697⟩,⟨⟨Z318,(R Z3976 u117 117),Z318,Z318⟩,(R (R Z1074 u93 93) u117 117),(R Z2006 u111 111),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z471,(R Z4059 u93 93),Z471,Z471⟩,Z1242,(R u107 Z2200 107),Z3521⟩,⟨⟨Z626,Z4163,Z626,Z626⟩,(R u96 Z1438 96),(R u63 Z2402 63),Z3765⟩⟩,⟨⟨⟨Z176,Z3919,Z176,Z176⟩,Z935,(R u98 Z1836 98),Z2795⟩,⟨⟨Z342,Z4000,Z342,Z342⟩,(R u82 Z1119 82),Z2039,(R u63 Z3267 63)⟩,⟨⟨Z524,(R Z4094 u117 117),Z524,Z524⟩,(R u18 Z1299 18),Z2243,Z3574⟩,⟨Z695,Z1519,Z2488,Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3938,(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,(R Z1901 u117 117),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z382,(R Z4018 u93 93),Z382,Z382⟩,Z1167,Z2058,Z3337⟩,⟨⟨Z555,Z4112,Z555,Z555⟩,Z1349,Z2268,Z3620⟩,⟨Z726,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2604,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,(R u98 Z1740 98),Z2673⟩,⟨⟨(R Z296 u66 66),Z3961,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1025,Z1962,Z3085⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1217 96),(R u98 Z2145 98),Z3465⟩,⟨⟨Z611,(R Z4151 u126 126),Z611,Z611⟩,Z1410,Z2349,Z3706⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3905,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z906 82),Z1795,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z323,(R Z3980 u126 126),Z323,Z323⟩,(R u18 Z1081 18),Z2011,Z3195⟩,⟨⟨Z492,(R Z4063 u93 93),Z492,Z492⟩,Z1251,(R (R u107 Z2218 107) u111 111),Z3538⟩,⟨⟨(R Z643 u45 45),(R Z4167 u126 126),(R Z643 u45 45),(R Z643 u45 45)⟩,Z1455,Z2448,Z3786⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3923,(R Z191 u66 66),(R Z191 u66 66)⟩,Z948,(R u98 Z1840 98),Z2871⟩,⟨⟨Z346,Z4006,Z346,Z346⟩,Z1129,Z2043,Z3317⟩,⟨⟨Z539,(R Z4098 u121 121),Z539,Z539⟩,(R u82 Z1316 82),(R u107 Z2253 107),Z3579⟩,⟨Z705,(R u96 Z1538 96),(R (R Z2539 u117 117) u121 121),Z3826⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3942,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z981 18),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z391,Z4025,Z391,Z391⟩,(R (R Z1179 u95 95) u119 119),Z2062,Z3385⟩,⟨⟨Z559,Z4135,Z559,Z559⟩,(R Z1366 u59 59),(R u125 (R u109 Z2308 109) 125),Z3637⟩,⟨Z747,Z1659,(R (R Z2620 u55 55) u59 59),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R u1 Z833 1) 18),Z1752,Z2681⟩,⟨⟨Z306,(R Z3965 u93 93),Z306,Z306⟩,Z1038,(R Z1979 u55 55),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,(R u98 Z2154 98),Z3491⟩,⟨⟨Z615,(R Z4155 u121 121),Z615,Z615⟩,Z1424,(R u109 Z2357 109),Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3911,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z912 82),(R u34 Z1802 34),Z2755⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,(R u18 Z1094 18),Z2019,(R Z3200 u61 61)⟩,⟨⟨(R Z509 u66 66),Z4085,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1264,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3543⟩,⟨(R u109 Z651 109),(R Z1471 u61 61),Z2459,Z3794⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3928,(R u1 Z206 1),(R u1 Z206 1)⟩,Z960,Z1855,(R Z2883 u55 55)⟩,⟨⟨Z351,Z4010,Z351,Z351⟩,Z1141,Z2047,Z3321⟩,⟨⟨Z544,(R Z4102 u126 126),Z544,Z544⟩,(R u82 Z1325 82),(R u107 Z2257 107),Z3591⟩,⟨(R Z718 u80 80),(R u63 Z1568 63),(R u34 (R u18 Z2560 18) 34),Z3830⟩⟩,⟨⟨⟨Z247,Z3947,Z247,Z247⟩,(R u82 Z997 82),(R u98 Z1932 98),Z2968⟩,⟨⟨(R Z401 u80 80),(R Z4029 u117 117),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1185,(R (R Z2086 u43 43) u45 45),Z3424⟩,⟨⟨Z573,Z4139,Z573,Z573⟩,Z1381,(R u125 (R u109 Z2319 109) 125),Z3651⟩,⟨Z761,(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3862⟩⟩⟩,⟨⟨⟨⟨Z88,Z3896,Z88,Z88⟩,(R u82 (R u65 Z859 65) 82),(R u107 Z1777 107),Z2691⟩,⟨⟨Z314,Z3972,Z314,Z314⟩,Z1046,Z1985,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4053 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1231,(R u98 Z2161 98),Z3505⟩,⟨⟨Z619,(R (R Z4159 u117 117) u121 121),Z619,Z619⟩,(R u96 Z1432 96),Z2368,Z3761⟩⟩,⟨⟨⟨Z146,(R Z3915 u121 121),Z146,Z146⟩,Z922,(R u98 Z1826 98),Z2762⟩,⟨⟨Z335,Z3992,Z335,Z335⟩,(R u82 Z1109 82),Z2027,(R u63 Z3246 63)⟩,⟨⟨Z515,Z4090,Z515,Z515⟩,Z1288,Z2239,Z3560⟩,⟨Z671,Z1507,(R (R Z2482 u111 111) u128 128),Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3934,(R u1 Z213 1),(R u1 Z213 1)⟩,Z964,(R u109 Z1880 109),Z2904⟩,⟨⟨Z373,Z4014,Z373,Z373⟩,(R Z1155 u55 55),Z2054,Z3328⟩,⟨⟨(R u107 Z548 107),Z4108,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u82 Z1332 82),Z2262,Z3596⟩,⟨Z722,(R u63 Z1573 63),(R u98 (R u82 Z2586 82) 98),Z3835⟩⟩,⟨⟨⟨Z276,Z3953,Z276,Z276⟩,(R u82 Z1007 82),(R u98 Z1942 98),Z2977⟩,⟨⟨(R Z405 u80 80),(R Z4033 u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1192,Z2117,Z3445⟩,⟨⟨Z588,(R Z4143 u117 117),Z588,Z588⟩,(R (R Z1392 u95 95) u123 123),(R (R u109 Z2324 109) u111 111),Z3670⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2653,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3877,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z784,(R u98 Z1736 98),Z2665⟩,⟨⟨Z288,(R Z3958 u121 121),Z288,Z288⟩,(R u82 Z1012 82),Z1955,(R (R Z3013 u121 121) u126 126)⟩,⟨⟨(R u1 Z421 1),Z4041,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1213 96),(R u34 Z2131 34),Z3462⟩,⟨⟨Z601,(R Z4148 u121 121),Z601,Z601⟩,Z1402,Z2344,Z3688⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3901,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z901 82),(R u107 Z1790 107),Z2699⟩,⟨⟨Z319,Z3977,Z319,Z319⟩,(R (R Z1075 u93 93) u117 117),(R (R Z2008 u111 111) u119 119),(R Z3123 u128 128)⟩,⟨⟨Z478,(R (R Z4060 u93 93) u117 117),Z478,Z478⟩,Z1245,(R u107 Z2205 107),Z3524⟩,⟨⟨Z630,(R Z4164 u126 126),Z630,Z630⟩,(R u96 Z1439 96),Z2435,Z3773⟩⟩,⟨⟨⟨Z184,Z3920,Z184,Z184⟩,Z936,(R u98 Z1837 98),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z343,Z4002,Z343,Z343⟩,(R u82 Z1120 82),Z2040,(R u63 Z3269 63)⟩,⟨⟨Z529,Z4095,Z529,Z529⟩,(R u18 Z1303 18),(R Z2247 u43 43),Z3575⟩,⟨Z702,Z1520,Z2499,Z3813⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3939 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),Z1905,(R Z2911 u128 128)⟩,⟨⟨Z385,Z4020,Z385,Z385⟩,(R Z1176 u95 95),Z2059,Z3339⟩,⟨⟨(R u107 Z556 107),(R Z4113 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1355,Z2269,Z3632⟩,⟨Z729,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2615 u55 55) u59 59),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,Z792,(R u98 Z1742 98),Z2678⟩,⟨⟨Z300,Z3962,Z300,Z300⟩,Z1027,Z1965,Z3086⟩,⟨⟨(R u65 Z434 65),(R Z4045 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R u98 Z2148 98),Z3467⟩,⟨⟨(R Z612 u80 80),(R Z4152 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1414,(R Z2351 u45 45),Z3726⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3906,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z907 82),Z1799,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z328,Z3981,Z328,Z328⟩,(R u18 Z1083 18),Z2013,Z3197⟩,⟨⟨Z497,(R (R Z4064 u93 93) u126 126),Z497,Z497⟩,Z1254,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3539⟩,⟨Z645,Z1464,Z2450,Z3787⟩⟩,⟨⟨⟨Z194,(R Z3924 u93 93),Z194,Z194⟩,Z950,(R u98 Z1841 98),Z2872⟩,⟨⟨Z347,(R Z4007 u117 117),Z347,Z347⟩,Z1130,Z2044,Z3318⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,(R u82 Z1319 82),(R u107 Z2254 107),Z3582⟩,⟨Z714,(R u96 Z1540 96),Z2541,Z3827⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3943,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z983 18),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z395,Z4026,Z395,Z395⟩,(R (R Z1180 u95 95) u119 119),Z2063,Z3392⟩,⟨⟨Z565,(R Z4136 u117 117),Z565,Z565⟩,(R Z1367 u59 59),(R u109 Z2309 109),Z3639⟩,⟨Z748,(R u34 (R u1 Z1663 1) 34),Z2630,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),Z1765,Z2682⟩,⟨⟨Z308,Z3967,Z308,Z308⟩,Z1039,(R Z1982 u55 55),(R Z3096 u59 59)⟩,⟨⟨(R u65 Z446 65),(R Z4049 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1225 96),(R u98 Z2157 98),Z3495⟩,⟨⟨(R Z616 u80 80),Z4156,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u96 Z1425 96),(R u109 Z2359 109),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3912,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z914 82),(R u34 Z1810 34),Z2756⟩,⟨⟨Z332,(R Z3985 u93 93),Z332,Z332⟩,(R u82 Z1103 82),Z2020,(R Z3201 u61 61)⟩,⟨⟨(R Z510 u66 66),Z4086,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1283 u93 93) u121 121),Z2223,Z3545⟩,⟨(R u109 Z653 109),(R Z1473 u61 61),Z2460,Z3799⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3931,(R u1 Z207 1),(R u1 Z207 1)⟩,Z961,Z1868,(R Z2884 u55 55)⟩,⟨⟨Z352,(R Z4011 u121 121),Z352,Z352⟩,(R Z1151 u55 55),Z2051,Z3323⟩,⟨⟨(R u107 Z545 107),Z4105,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u82 Z1328 82),(R u107 Z2258 107),Z3593⟩,⟨(R Z719 u80 80),(R u63 Z1569 63),(R u34 (R u18 Z2561 18) 34),Z3831⟩⟩,⟨⟨⟨Z249,Z3948,Z249,Z249⟩,(R u82 Z998 82),(R u98 Z1936 98),Z2969⟩,⟨⟨Z402,Z4030,Z402,Z402⟩,Z1186,(R u109 (R u107 Z2091 107) 109),Z3428⟩,⟨⟨Z574,(R Z4140 u126 126),Z574,Z574⟩,(R Z1388 u95 95),(R u109 Z2320 109),Z3661⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),(R (R Z2646 u119 119) u123 123),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3897,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z862 65) 82),Z1778,Z2692⟩,⟨⟨Z315,Z3973,Z315,Z315⟩,Z1052,Z1991,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4056 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1235,(R u98 Z2163 98),Z3506⟩,⟨⟨Z620,(R Z4160 u117 117),Z620,Z620⟩,(R u96 Z1433 96),Z2370,Z3762⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,Z924,(R u98 Z1827 98),Z2767⟩,⟨⟨Z336,Z3993,Z336,Z336⟩,(R u82 Z1113 82),Z2028,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z517,Z4091,Z517,Z517⟩,(R u18 Z1290 18),Z2240,Z3564⟩,⟨Z681,Z1508,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3805⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3935 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,Z966,Z1882,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z377,(R Z4015 u126 126),Z377,Z377⟩,Z1156,Z2055,Z3331⟩,⟨⟨Z550,(R Z4109 u117 117),Z550,Z550⟩,(R u82 Z1334 82),Z2265,Z3601⟩,⟨(R Z723 u80 80),(R u96 Z1643 96),(R u98 (R u82 Z2587 82) 98),Z3837⟩⟩,⟨⟨⟨Z277,Z3954,Z277,Z277⟩,(R u82 Z1008 82),(R u98 Z1943 98),Z2978⟩,⟨⟨Z406,(R Z4034 u93 93),Z406,Z406⟩,(R Z1203 u32 32),(R u34 Z2119 34),Z3447⟩,⟨⟨Z593,(R Z4144 u117 117),Z593,Z593⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3680⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z2654,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,Z786,(R u98 Z1737 98),Z2670⟩,⟨⟨Z293,Z3959,Z293,Z293⟩,Z1021,Z1958,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1215,(R u34 Z2134 34),Z3463⟩,⟨⟨Z605,Z4149,Z605,Z605⟩,Z1403,Z2345,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3902 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z902 82),Z1791,Z2706⟩,⟨⟨Z320,(R Z3978 u121 121),Z320,Z320⟩,Z1076,(R (R Z2009 u111 111) u119 119),Z3188⟩,⟨⟨Z486,(R Z4061 u93 93),Z486,Z486⟩,Z1247,(R u107 Z2211 107),Z3525⟩,⟨⟨Z632,(R Z4165 u121 121),Z632,Z632⟩,Z1444,Z2440,Z3774⟩⟩,⟨⟨⟨Z185,Z3921,Z185,Z185⟩,Z937,(R u98 Z1838 98),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z344,Z4003,Z344,Z344⟩,(R u82 Z1121 82),Z2041,(R u63 Z3270 63)⟩,⟨⟨(R Z534 u43 43),Z4096,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u18 Z1306 18),(R u107 Z2250 107),Z3577⟩,⟨Z703,(R Z1521 u32 32),Z2511,Z3817⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3940,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z386,Z4021,Z386,Z386⟩,(R (R Z1177 u95 95) u119 119),Z2060,Z3341⟩,⟨⟨(R u107 Z557 107),Z4133,(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1363 u59 59),Z2275,Z3633⟩,⟨Z735,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2616 u55 55) u59 59),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,Z795,(R u98 (R Z1745 u66 66) 98),Z2679⟩,⟨⟨Z303,Z3963,Z303,Z303⟩,Z1032,Z1969,(R Z3092 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4046,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1222 96),(R u98 Z2151 98),Z3488⟩,⟨⟨(R Z613 u80 80),(R Z4153 u117 117),(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1415 u32 32),(R Z2354 u45 45),Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3909,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z909 82),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z329,Z3982,Z329,Z329⟩,(R u18 Z1087 18),Z2014,(R Z3198 u61 61)⟩,⟨⟨Z498,Z4079,Z498,Z498⟩,Z1259,(R (R u107 Z2220 107) u123 123),Z3540⟩,⟨Z646,(R Z1469 u61 61),Z2456,Z3789⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3926,(R u1 Z195 1),(R u1 Z195 1)⟩,Z951,Z1850,(R Z2880 u55 55)⟩,⟨⟨Z349,(R Z4008 u117 117),Z349,Z349⟩,Z1132,Z2045,Z3319⟩,⟨⟨(R u107 Z542 107),Z4100,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1322 82),(R u107 Z2255 107),Z3586⟩,⟨Z716,(R (R Z1551 u93 93) u126 126),(R u34 (R u18 Z2551 18) 34),Z3828⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3944,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z985 18),(R u34 Z1918 34),Z2965⟩,⟨⟨Z398,Z4027,Z398,Z398⟩,(R (R Z1181 u95 95) u119 119),Z2064,Z3395⟩,⟨⟨Z571,Z4137,Z571,Z571⟩,Z1370,(R u125 (R u109 Z2310 109) 125),Z3641⟩,⟨Z749,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 (R u1 Z838 1) 18),(R Z1768 u43 43),Z2683⟩,⟨⟨Z309,Z3968,Z309,Z309⟩,Z1043,(R Z1983 u55 55),Z3112⟩,⟨⟨(R u65 Z447 65),(R Z4051 u93 93),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1226 96),(R u98 Z2158 98),Z3496⟩,⟨⟨(R Z617 u80 80),(R Z4157 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u96 Z1426 96),(R u109 Z2362 109),Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3913 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2757⟩,⟨⟨Z333,(R Z3986 u93 93),Z333,Z333⟩,(R u82 Z1107 82),Z2021,(R u63 Z3235 63)⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,(R (R Z1286 u93 93) u121 121),Z2235,Z3546⟩,⟨(R u109 Z657 109),Z1500,Z2461,Z3800⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3932,(R u1 Z211 1),(R u1 Z211 1)⟩,Z962,(R Z1874 u45 45),Z2898⟩,⟨⟨Z353,(R Z4012 u121 121),Z353,Z353⟩,(R Z1153 u55 55),Z2052,Z3325⟩,⟨⟨Z546,Z4106,Z546,Z546⟩,(R u82 Z1329 82),(R u107 Z2259 107),Z3594⟩,⟨(R Z720 u80 80),(R u63 Z1571 63),(R u98 (R u82 Z2577 82) 98),Z3832⟩⟩,⟨⟨⟨Z261,Z3949,Z261,Z261⟩,(R u82 Z999 82),(R u98 Z1937 98),Z2971⟩,⟨⟨(R Z403 u80 80),(R Z4031 u121 121),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1188,(R u107 Z2094 107),Z3434⟩,⟨⟨Z575,Z4141,Z575,Z575⟩,(R (R Z1389 u95 95) u123 123),(R u125 (R u109 Z2321 109) 125),Z3663⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),Z2647,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3898,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z864 65) 82),(R u107 Z1780 107),Z2695⟩,⟨⟨Z316,Z3974,Z316,Z316⟩,(R Z1070 u93 93),Z1997,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z455,(R Z4057 u93 93),Z455,Z455⟩,Z1236,Z2166,Z3515⟩,⟨⟨Z621,(R (R Z4161 u117 117) u126 126),Z621,Z621⟩,Z1436,(R u63 Z2390 63),Z3763⟩⟩,⟨⟨⟨Z172,(R Z3917 u126 126),Z172,Z172⟩,Z926,(R u98 Z1828 98),Z2768⟩,⟨⟨Z340,Z3994,Z340,Z340⟩,(R u82 Z1114 82),Z2029,(R u63 Z3265 63)⟩,⟨⟨Z518,Z4092,Z518,Z518⟩,(R u18 Z1293 18),Z2241,Z3566⟩,⟨Z688,Z1509,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3806⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3936,(R u65 Z225 65),(R u65 Z225 65)⟩,Z967,(R u109 Z1887 109),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z378,(R Z4016 u126 126),Z378,Z378⟩,Z1158,Z2056,Z3333⟩,⟨⟨(R u107 Z551 107),Z4110,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1337,Z2266,Z3603⟩,⟨Z724,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2594,Z3839⟩⟩,⟨⟨⟨Z281,Z3955,Z281,Z281⟩,(R u82 Z1009 82),(R u98 Z1944 98),Z2991⟩,⟨⟨(R u1 Z408 1),Z4036,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1208 u32 32),(R u34 Z2122 34),Z3456⟩,⟨⟨Z594,Z4145,Z594,Z594⟩,Z1394,Z2341,Z3683⟩,⟨Z779,(R u98 Z1730 98),Z2655,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
