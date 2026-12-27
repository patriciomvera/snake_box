import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 66524816023577) (lf 16175177963) (lf 128655746220096)) (node (lf 10403111059) (lf 581699) (lf 7986798647) (lf 10403111059)) (node (lf 1319055) (lf 132505178579089) (lf 3293443) (lf 1319055)) (node (lf 1433647) (lf 121510263619740) (lf 10469531676) (lf 1433647))) (node (node (lf 10134610055) (lf 103916399648923) (lf 7449927727) (lf 16107044931)) (node (lf 12282175639) (lf 1745101) (lf 136904768684216) (lf 12282175639)) (node (lf 12953329821) (lf 16443416787) (lf 3309923) (lf 12953329821)) (node (lf 35737416622121) (lf 133056612294850) (lf 737315) (lf 35737416622121))) (node (node (lf 11476885643) (lf 106115557187741) (lf 1990771) (lf 827478)) (node (lf 7969822190145161560200) (lf 14027399305) (lf 4722929499900524331068) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 5973401685) (lf 13087408144) (lf 127005875364007)) (node (lf 1466419) (lf 127558852591782) (lf 102266795671606) (lf 1466419))) (node (node (lf 11745239183) (lf 1581121) (lf 139104933028083) (lf 133056342933606)) (node (lf 121506572230805) (lf 15906611405) (lf 974959) (lf 121506572230805)) (node (lf 15771984011) (lf 549489738181656650) (lf 10201096216) (lf 15771984011)) (node (lf 4353710854812276670486) (lf 4501501009324950503466) (lf 13087752250) (lf 4353710854812276670486)))) (node (node (node (lf 1204359) (lf 136901614297241) (lf 139104396091597) (lf 138551351017536)) (node (lf 14161240211) (lf 1630403) (lf 66528440164409) (lf 14161240211)) (node (lf 87971266216078) (lf 1728595) (lf 3195173) (lf 87971266216078)) (node (lf 4058562945784431853582) (lf 50583441113120) (lf 10469720092) (lf 4058562945784431853582))) (node (node (lf 13355901063) (lf 103366643826858) (lf 4722875450107926216784) (lf 16644595832)) (node (lf 1253401) (lf 56630687948871) (lf 8389615675) (lf 1253401)) (node (lf 88521223381137) (lf 14564368533) (lf 3342701) (lf 88521223381137)) (node (lf 62126769446929) (lf 958565) (lf 11677491246) (lf 62126769446929))) (node (node (lf 86321394720907) (lf 139100906021021) (lf 4501537041969656250418) (lf 16241279062)) (node (lf 50031738707979) (lf 1663051) (lf 139104597410012) (lf 50031738707979)) (node (lf 126455515504774) (lf 66526426882073) (lf 126453501706256) (lf 126455515504774)) (node (lf 133602945163411) (lf 108807456308923179341512744) (lf 12214452278) (lf 133602945163411))) (node (node (lf 88520417992845) (lf 4722659250934311682080) (lf 138555110105330) (lf 133056611369066)) (node (lf 121508719763613) (lf 495439944778072134) (lf 8658067577) (lf 121508719763613)) (node (lf 129205167022219) (lf 1810525) (lf 10201284632) (lf 129205167022219)) (node (lf 100617327796375) (lf 129207851638955) (lf 126456320278586) (lf 100617327796375)))) (node (node (node (lf 1597587) (lf 136351858475160) (lf 7584211051) (lf 1597526)) (node (lf 117108525703317) (lf 598083) (lf 4722911483302723125304) (lf 117108525703317)) (node (lf 35736342732817) (lf 50033618214931) (lf 3350935) (lf 35736342732817)) (node (lf 97318524510351) (lf 576511335744536608) (lf 133051376877596) (lf 97318524510351))) (node (node (lf 109960827576454) (lf 1548349) (lf 132507057856721) (lf 737358)) (node (lf 119307817394325) (lf 1646665) (lf 8255266907) (lf 119307817394325)) (node (lf 864779649611399312) (lf 48934106587207) (lf 3219847) (lf 864779649611399312)) (node (lf 106114751783057) (lf 4353927054535982366758) (lf 11677679662) (lf 106114751783057))) (node (node (lf 918820095555379338) (lf 16980091037) (lf 133605898215603) (lf 15435874394)) (node (lf 102814874558611) (lf 112163810721930) (lf 1139544861982818492) (lf 102814874558611)) (node (lf 7046897705) (lf 136354006204616) (lf 136349106503696) (lf 7046897705)) (node (lf 133053122240658) (lf 136904835915977) (lf 126456051843126) (lf 133053122240658))) (node (node (lf 7674638256168252850316) (lf 106115557171361) (lf 8121147507) (lf 136355548954736)) (node (lf 8117414157133615939724) (lf 1712209) (lf 8658034801) (lf 8117414157133615939724)) (node (lf 1941675) (lf 6241869853) (lf 131951596797976) (lf 1941675)) (node (lf 100617260679318) (lf 129758144315562) (lf 136351925076026) (lf 100617260679318)))) (node (node (node (lf 4764852231) (lf 4501284810151336230938) (lf 7449960551) (lf 15435874371)) (node (lf 47832447000599) (lf 1679555) (lf 136904835801273) (lf 47832447000599)) (node (lf 4362346521) (lf 1744981) (lf 3293509) (lf 4362346521)) (node (lf 96768768688270) (lf 106994141370980030466244642) (lf 12214255651) (lf 96768768688270))) (node (node (lf 10403029131) (lf 68723570860061) (lf 132506990739632) (lf 16241279054)) (node (lf 7969714099905612644488) (lf 15638012103) (lf 68727732084797) (lf 7969714099905612644488)) (node (lf 1368103) (lf 531473140380483606) (lf 100065222246416) (lf 1368103)) (node (lf 16174817457) (lf 128108608413863) (lf 131953073193006) (lf 16174817457))) (node (node (lf 9731956875) (lf 4362592303) (lf 133605831098546) (lf 16643981402)) (node (lf 837755303000948874) (lf 14832738507) (lf 1056831) (lf 837755303000948874)) (node (lf 11745452171) (lf 67626206978131) (lf 95667712540696) (lf 11745452171)) (node (lf 65424633258023) (lf 136355549880520) (lf 136351656640566) (lf 65424633258023))) (node (node (lf 10134659219) (lf 106115490054304) (lf 7986896999) (lf 138555109113976)) (node (lf 10805797007) (lf 5436465169) (lf 8657969217) (lf 10805797007)) (node (lf 1548429) (lf 8389369885) (lf 95667980976156) (lf 1548429)) (node (lf 66524816023607) (lf 13429734148749317144652) (lf 12885540928) (lf 66524816023607))))) (node (node (node (node (lf 548875) (lf 94300641405253634983526424) (lf 139104127639757) (lf 131954281152576)) (node (lf 12013723795) (lf 614467) (lf 7986667575) (lf 12013723795)) (node (lf 1269911) (lf 132505178546321) (lf 3326211) (lf 1269911)) (node (lf 61026184060971) (lf 6241853473) (lf 13087506460) (lf 61026184060971))) (node (node (lf 11208351879) (lf 103916399583387) (lf 7449731119) (lf 16107724912)) (node (lf 100615582834823) (lf 116561924391106) (lf 8389615731) (lf 100615582834823)) (node (lf 10805780625) (lf 14295916693) (lf 3211625) (lf 10805780625)) (node (lf 35737416622097) (lf 827491) (lf 100067235512366) (lf 35737416622097))) (node (node (lf 13624369291) (lf 139101174472891) (lf 4501537042520553046098) (lf 15435874390)) (node (lf 1269787) (lf 15638143177) (lf 139104664527069) (lf 1269787)) (node (lf 127005338427527) (lf 5973401673) (lf 9664315408) (lf 127005338427527)) (node (lf 63225878470707) (lf 127008761233574) (lf 105565330604086) (lf 63225878470707))) (node (node (lf 11745222795) (lf 35738221944865) (lf 136905641320661) (lf 136354877866086)) (node (lf 103914386186381) (lf 14832738445) (lf 974911) (lf 103914386186381)) (node (lf 102816082649227) (lf 549489738181656602) (lf 13087473688) (lf 102816082649227)) (node (lf 101717107957927) (lf 4501501008774590709802) (lf 12482887738) (lf 101717107957927)))) (node (node (node (lf 1597575) (lf 136902151184537) (lf 16980517101) (lf 639043)) (node (lf 14161436819) (lf 1663171) (lf 4722911483303528562776) (lf 14161436819)) (node (lf 1318945) (lf 50033618231379) (lf 3326245) (lf 1318945)) (node (lf 4058562945784431820814) (lf 70374918914080) (lf 126454307012636) (lf 4058562945784431820814))) (node (node (lf 13356032135) (lf 103366643826842) (lf 4722875450107926216752) (lf 16912449603)) (node (lf 84122774184073) (lf 47834057990151) (lf 8255332459) (lf 84122774184073)) (node (lf 106113677893785) (lf 16443482325) (lf 3309941) (lf 106113677893785)) (node (lf 12953460911) (lf 1892455) (lf 13087653934) (lf 12953460911))) (node (node (lf 9731940491) (lf 12953559197) (lf 134706483716307) (lf 16643981398)) (node (lf 10537361555) (lf 58829979639883) (lf 139104597409980) (lf 10537361555)) (node (lf 126456052375686) (lf 8120901657) (lf 128652524994576) (lf 126456052375686)) (node (lf 133603213598867) (lf 108807751488355205353373736) (lf 12214517814) (lf 133603213598867))) (node (node (lf 114908697059465) (lf 4722659250934043246624) (lf 136355885498580) (lf 136355146301546)) (node (lf 6936696433977169445004) (lf 495439944778072078) (lf 8658067569) (lf 6936696433977169445004)) (node (lf 1450155) (lf 6241869909) (lf 10201374744) (lf 1450155)) (node (lf 101167352135846) (lf 129758144512202) (lf 128655343566906) (lf 101167352135846)))) (node (node (node (lf 106662426919046) (lf 136352328261784) (lf 7584211047) (lf 737347)) (node (lf 116558434312338) (lf 630851) (lf 136905641238745) (lf 116558434312338)) (node (lf 2214830097) (lf 102158438020455122562727954) (lf 3178821) (lf 2214830097)) (node (lf 97318524477583) (lf 1859683) (lf 136349911810076) (lf 97318524477583))) (node (node (lf 109961364447366) (lf 35738222026805) (lf 132507057660081) (lf 15435874382)) (node (lf 101715094446217) (lf 5973352521) (lf 8255266875) (lf 101715094446217)) (node (lf 319523) (lf 65426915254343) (lf 83572547584016) (lf 319523)) (node (lf 132504104607919) (lf 4353927053985891008550) (lf 11677769774) (lf 132504104607919))) (node (node (lf 1171471) (lf 1135012671898730652) (lf 134156727894226) (lf 15704342618)) (node (lf 102814874558603) (lf 1679437) (lf 1056891) (lf 102814874558603)) (node (lf 1400875) (lf 119311240331416) (lf 138548129792016) (lf 1400875)) (node (lf 133053390676114) (lf 136905372803273) (lf 128655075131446) (lf 133053390676114))) (node (node (lf 7674638256168252850312) (lf 106115288670369) (lf 8121147495) (lf 138554572243056)) (node (lf 8117414155484147122316) (lf 5436465229) (lf 1056889) (lf 8117414155484147122316)) (node (lf 1548465) (lf 68725718605853) (lf 133051108442136) (lf 1548465)) (node (lf 1515577) (lf 129207784521898) (lf 138550948364346) (lf 1515577)))) (node (node (node (lf 9597689991) (lf 4501284810151336165402) (lf 7449960527) (lf 15436636262)) (node (lf 10268893331) (lf 1745091) (lf 136905574121688) (lf 10268893331)) (node (lf 4362346513) (lf 7852466261) (lf 3293511) (lf 4362346513)) (node (lf 96768768655502) (lf 133606435250403) (lf 12885426211) (lf 96768768655502))) (node (node (lf 10403045515) (lf 35738221977629) (lf 132506990543024) (lf 16643981390)) (node (lf 7969822190145161576596) (lf 13490512009) (lf 4722929499901061333084) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 531473140380385302) (lf 102264245534736) (lf 56628540203047)) (node (lf 16174686353) (lf 127008828350631) (lf 133052584837166) (lf 16174686353))) (node (node (lf 96216999387275) (lf 4228341815) (lf 2007157) (lf 16912449626)) (node (lf 1286173) (lf 15906480331) (lf 1007735) (lf 1286173)) (node (lf 15772016811) (lf 51133398278171) (lf 100065759117336) (lf 15772016811)) (node (lf 4353710855362368127014) (lf 1925227) (lf 138550679928886) (lf 4353710855362368127014))) (node (node (lf 10403094675) (lf 106115489988768) (lf 7986896983) (lf 10403094675)) (node (lf 1319067) (lf 62127843434513) (lf 1056833) (lf 1319067)) (node (lf 1941693) (lf 139103053717661) (lf 100066027552796) (lf 1941693)) (node (lf 31339772715033) (lf 13429788193594314358860) (lf 12885606464) (lf 31339772715033))))) (node (node (node (node (lf 9518817198302440800262) (lf 106115288719513) (lf 16980484331) (lf 133053792796736)) (node (lf 14161207443) (lf 680003) (lf 2039929) (lf 14161207443)) (node (lf 1269903) (lf 131955422757064) (lf 3350935) (lf 1269903)) (node (lf 61026184060967) (lf 5973352481) (lf 10469621788) (lf 61026184060967))) (node (node (lf 13355835527) (lf 102816351084699) (lf 1974385) (lf 16241942642)) (node (lf 12282159251) (lf 1630279) (lf 8389615723) (lf 12282159251)) (node (lf 12953329817) (lf 14832836821) (lf 3309929) (lf 12953329817)) (node (lf 62126769446959) (lf 860261) (lf 102266258800686) (lf 62126769446959))) (node (node (lf 13624500363) (lf 12685107357) (lf 4501537042520553046066) (lf 15704342614)) (node (lf 50031738724379) (lf 14564270217) (lf 139104664527037) (lf 50031738724379)) (node (lf 127005875298439) (lf 8120901719) (lf 9664380944) (lf 127005875298439)) (node (lf 102816619585683) (lf 1908841) (lf 12214362166) (lf 102816619585683))) (node (node (lf 11745222791) (lf 4722659250934311747632) (lf 139104664576213) (lf 138553901154406)) (node (lf 121506572230797) (lf 61028331806795) (lf 909375) (lf 121506572230797)) (node (lf 129205167055019) (lf 549489738181591066) (lf 10201186328) (lf 129205167055019)) (node (lf 101717107957911) (lf 130307900334283) (lf 12482953274) (lf 101717107957911)))) (node (node (node (lf 1204363) (lf 105565532897432) (lf 16175177933) (lf 1597518)) (node (lf 7748434236364146507923) (lf 1728707) (lf 4722911483303528562744) (lf 7748434236364146507923)) (node (lf 35736342732825) (lf 63228026200147) (lf 3162407) (lf 35736342732825)) (node (lf 4058562945234340462606) (lf 70374918848544) (lf 128653330300956) (lf 4058562945234340462606))) (node (node (lf 84122371432583) (lf 103366643761306) (lf 4722875450107926020144) (lf 16913031292)) (node (lf 101715094462613) (lf 98531217821732469624815622) (lf 8255332443) (lf 101715094462613)) (node (lf 106113677893777) (lf 14832803989) (lf 3252619) (lf 106113677893777)) (node (lf 11879702673) (lf 4353927054535982596166) (lf 11677581358) (lf 11879702673))) (node (node (lf 10537246859) (lf 16980123837) (lf 134706483716275) (lf 16912449622)) (node (lf 10537361547) (lf 129206375243915) (lf 139104597278908) (lf 10537361547)) (node (lf 3825541159) (lf 136903762026649) (lf 131951059927056) (lf 3825541159)) (node (lf 102266796662930) (lf 136905372803303) (lf 12214550582) (lf 102266796662930))) (node (node (lf 6493974569610265067656) (lf 4722659249834531618848) (lf 138554908754132) (lf 138554169589866)) (node (lf 8117288054694580748428) (lf 495439944778039310) (lf 1056893) (lf 8117288054694580748428)) (node (lf 1548459) (lf 6241869901) (lf 126454038577176) (lf 1548459)) (node (lf 101167352135830) (lf 129758144512170) (lf 131953878499386) (lf 101167352135830)))) (node (node (node (lf 1543626759) (lf 1531963) (lf 7584211023) (lf 1597530)) (node (lf 116558702747794) (lf 11953940565911115726914) (lf 136905641238713) (lf 116558702747794)) (node (lf 4362346525) (lf 133055135768770) (lf 3195205) (lf 4362346525)) (node (lf 96218744414351) (lf 63229100089443) (lf 138548935098396) (lf 96218744414351))) (node (node (lf 5033287691) (lf 35738222026781) (lf 132506789224625) (lf 15704342606)) (node (lf 119309428007049) (lf 14027399367) (lf 8255135803) (lf 119309428007049)) (node (lf 811043) (lf 65426781003847) (lf 85771570872336) (lf 811043)) (node (lf 132503030849681) (lf 128108608643271) (lf 126455514972206) (lf 132503030849681))) (node (node (lf 43433863553039) (lf 4362592315) (lf 134156727894194) (lf 16107044954)) (node (lf 12550627475) (lf 7315497035) (lf 1056887) (lf 12550627475)) (node (lf 58827831894059) (lf 136354006204568) (lf 85772107743256) (lf 58827831894059)) (node (lf 7852236853) (lf 131957033582792) (lf 131953610063926) (lf 7852236853))) (node (node (lf 7674638256168252833928) (lf 869298094524989600) (lf 8121147479) (lf 136355683172466)) (node (lf 8117414157133615890572) (lf 5436465225) (lf 8658034753) (lf 8117414157133615890572)) (node (lf 1450125) (lf 8389369941) (lf 136349643374616) (lf 1450125)) (node (lf 31339772813337) (lf 1941613) (lf 12885450816) (lf 31339772813337)))) (node (node (node (lf 11208302727) (lf 4501284809600976371738) (lf 7449960495) (lf 15704342595)) (node (lf 100615582834835) (lf 1679561) (lf 136905574121656) (lf 100615582834835)) (node (lf 10805813401) (lf 14564368595) (lf 3342675) (lf 10805813401)) (node (lf 96218677297294) (lf 128658297348290) (lf 548899) (lf 96218677297294))) (node (node (lf 11476787339) (lf 68723839311901) (lf 132506722107568) (lf 16912449614)) (node (lf 7969822186296669536392) (lf 14564335817) (lf 4722929499901061333052) (lf 7969822186296669536392)) (node (lf 88859811120682653817520134) (lf 531472590289027094) (lf 105562780467216) (lf 88859811120682653817520134)) (node (lf 132504104607889) (lf 127558852821190) (lf 136351119769646) (lf 132504104607889))) (node (node (lf 9731956871) (lf 4228341807) (lf 68727597867123) (lf 128658296356966)) (node (lf 121506840682651) (lf 14832771277) (lf 1007727) (lf 121506840682651)) (node (lf 12550758539) (lf 67626206978123) (lf 102264782405656) (lf 12550758539)) (node (lf 4353710855362368126998) (lf 4501501009324950700106) (lf 105565599039546) (lf 4353710855362368126998))) (node (node (lf 12013707411) (lf 106115221553312) (lf 7986896951) (lf 12013707411)) (node (lf 10805764239) (lf 7583965261) (lf 3162371) (lf 10805764239)) (node (lf 1941645) (lf 139103053652125) (lf 102265050841116) (lf 1941645)) (node (lf 66524279136281) (lf 139104396091627) (lf 12885639232) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 15906726093) (lf 136352327729216)) (node (lf 12013756563) (lf 811075) (lf 66528440393785) (lf 12013756563)) (node (lf 1237135) (lf 114912656949392) (lf 3178789) (lf 1237135)) (node (lf 4058562945784431853606) (lf 70374918914128) (lf 10469687324) (lf 4058562945784431853606))) (node (node (lf 11208417415) (lf 846779546229620890) (lf 62129856716849) (lf 16643981379)) (node (lf 12282159239) (lf 47834058006599) (lf 8389615707) (lf 12282159239)) (node (lf 12953329809) (lf 16443449557) (lf 3244397) (lf 12953329809)) (node (lf 62125695688721) (lf 893029) (lf 105564793733166) (lf 62125695688721))) (node (node (lf 7453250302387237781643) (lf 16980091067) (lf 4501537042520552914994) (lf 16107044950)) (node (lf 50031738707987) (lf 15638012041) (lf 139104664395965) (lf 50031738707987)) (node (lf 100067236438150) (lf 5973401625) (lf 9664413712) (lf 100067236438150)) (node (lf 133603213631667) (lf 66528037642343) (lf 13087719478) (lf 133603213631667))) (node (node (lf 1187857) (lf 4722659250934311747616) (lf 139104933028053) (lf 131957099724906)) (node (lf 121506840682637) (lf 61028331806791) (lf 576527830432464958) (lf 121506840682637)) (node (lf 129204361715851) (lf 549489187821797402) (lf 10201251864) (lf 129204361715851)) (node (lf 101717107859607) (lf 130307900334251) (lf 12482986042) (lf 101717107859607)))) (node (node (node (lf 1597579) (lf 136352328261814) (lf 16980484301) (lf 704579)) (node (lf 86321931657363) (lf 1859779) (lf 4722911483303528431672) (lf 86321931657363)) (node (lf 2214830105) (lf 63228026216531) (lf 3211577) (lf 2214830105)) (node (lf 97318524510375) (lf 70374650413088) (lf 131951865233436) (lf 97318524510375))) (node (node (lf 110511187435657) (lf 102816283967642) (lf 4722875450107657584688) (lf 704590)) (node (lf 101715094462601) (lf 109964519030918) (lf 8255332411) (lf 101715094462601)) (node (lf 106113677861009) (lf 16443416725) (lf 3187075) (lf 106113677861009)) (node (lf 16174686383) (lf 4353927054535982596134) (lf 11677646894) (lf 16174686383))) (node (node (lf 10537279629) (lf 139101174472861) (lf 134706483585203) (lf 827482)) (node (lf 12550643867) (lf 128656552321218) (lf 139104060407996) (lf 12550643867)) (node (lf 7046766631) (lf 136903761928345) (lf 133050571571216) (lf 7046766631)) (node (lf 133053390700723) (lf 132506789404873) (lf 12214640694) (lf 133053390700723))) (node (node (lf 7674566190327676371080) (lf 106115557171377) (lf 138555110105300) (lf 133057014022256)) (node (lf 8117414157133615939732) (lf 495439394686681102) (lf 8658067521) (lf 8117414157133615939732)) (node (lf 1400973) (lf 8389369947) (lf 128653061865496) (lf 1400973)) (node (lf 101167352037526) (lf 1062978719843958954) (lf 133053390143546) (lf 101167352037526)))) (node (node (node (lf 2617368583) (lf 4501284810151336230954) (lf 7584210991) (lf 827459)) (node (lf 1237015) (lf 1646787) (lf 136905641107641) (lf 1237015)) (node (lf 2214797329) (lf 116562394103954) (lf 3227973) (lf 2214797329)) (node (lf 96768768688294) (lf 106994141352965631956762658) (lf 11677319203) (lf 96768768688294))) (node (node (lf 9597722763) (lf 68723839311931) (lf 132506990739664) (lf 16107044942)) (node (lf 6789122479188201341064) (lf 14564270279) (lf 2072701) (lf 6789122479188201341064)) (node (lf 1315106070263562274) (lf 531473140380483654) (lf 95667175669776) (lf 1315106070263562274)) (node (lf 12953460881) (lf 128108608643239) (lf 128654538260526) (lf 12953460881))) (node (node (lf 43433863536647) (lf 4362592311) (lf 134156727763122) (lf 16241279066)) (node (lf 12550627467) (lf 14027432139) (lf 1056879) (lf 12550627467)) (node (lf 12550791339) (lf 136354006106264) (lf 10200834072) (lf 12550791339)) (node (lf 1499191) (lf 136355080093896) (lf 133053121708086) (lf 1499191))) (node (node (lf 5570224147) (lf 106115490054320) (lf 8121147447) (lf 138554706460786)) (node (lf 10805797015) (lf 7583965263) (lf 1056881) (lf 10805797015)) (node (lf 1941681) (lf 8389369933) (lf 138548666662936) (lf 1941681)) (node (lf 35737953558553) (lf 68727060930667) (lf 13087801408) (lf 35737953558553)))) (node (node (node (lf 13355786375) (lf 103916399648939) (lf 7449927759) (lf 15705071722)) (node (lf 10268893319) (lf 1745097) (lf 136905573990584) (lf 10268893319)) (node (lf 10805813393) (lf 14832804051) (lf 3318163) (lf 10805813393)) (node (lf 1450033) (lf 133056343859394) (lf 704547) (lf 1450033))) (node (node (lf 13624270987) (lf 12953559227) (lf 1085497268139327664) (lf 737366)) (node (lf 7969822190145161576584) (lf 15638077641) (lf 4722929499901061201980) (lf 7969822190145161576584)) (node (lf 100617059360903) (lf 1777753) (lf 9664225296) (lf 100617059360903)) (node (lf 1080969475564880016) (lf 127558852821158) (lf 138550143057966) (lf 1080969475564880016))) (node (node (lf 96216999387271) (lf 4228309039) (lf 112434528969722038816768052) (lf 131956831289446)) (node (lf 86322065875085) (lf 15906513101) (lf 1007679) (lf 86322065875085)) (node (lf 15772115115) (lf 50033349713947) (lf 105563317338136) (lf 15772115115)) (node (lf 4353710855362368028694) (lf 4501501009324950700074) (lf 12482797626) (lf 4353710855362368028694))) (node (node (lf 14161191059) (lf 1597507) (lf 7986798679) (lf 14161191059)) (node (lf 1319063) (lf 7583965201) (lf 3187075) (lf 1319063)) (node (lf 1062952877965000844) (lf 138553297895628) (lf 105563585773596) (lf 1062952877965000844)) (node (lf 66524816023593) (lf 132507057873101) (lf 126456722931776) (lf 66524816023593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee0d381a90b4d 0x19ec29b81a50a79 0xbdc20a82e88cf7 0x104c20a86328cfb) (w 0x1a0615e82a28cff 0x16d2341c4730759 0x16e2342c65f082e 0x1a1634284130842)) (q (w 0xeca343c1a304d5 0xe6c1de46898276 0xf1c239848a8d17 0x96412b85a28d1b) (w 0xf1c0d4842e8d1f 0x1a4e25a84e68d23 0x76a34ac41309cd 0xfaa34bc25703f2))) (q (q (w 0x7b234cc28b051e 0xb5c340469b83e6 0x1a7e08d838e8d3b 0x61a350c1650339) (w 0x71c0f646a38276 0x28c09f81ee8d4b 0x1aa60d2826a8d4f 0x1aae32a83710b1d)) (q (w 0x7b2356c2350b1d 0x4e40f846af812e 0x45c1c746b18766 0x169a35ac2ff0d67) (w 0x12cc2f346b784ba 0x95c2e046b98962 0x11d432146bb84aa 0x11fc32546bd88e6)))) (q (q (q (w 0x16ba35fc6bd0cc6 0x1762360c5bd08ea 0x172a361c4750906 0x1b16361864b08ee) (w 0x1b1e23984770ba1 0x1b1c2ec84810cc5 0x1b260aa81888d8f 0x1b2e12c82550b49)) (q (w 0x161a366c345071d 0x18fc2b38371023a 0xe3c1c683450696 0x72c00946cf8216) (w 0x1b4e11b82648da3 0x124236ac01d0065 0xfc1f846d7878e 0x132a36dc1990db3))) (q (q (w 0x99a36ec16d02e2 0xff421b46df846e 0x1b8e23084568dc3 0x1b9630482410be5) (w 0x1b9412782490bb9 0x1b9e30880128dcb 0x171c374c0630025 0x1ba42df46eb8b46)) (q (w 0x95413446e98c5a 0x179c25385f28ddb 0x1bc627d85fc8ddf 0x4a379c6150025) (w 0x17dc00946f58c5a 0x1be62f080128def 0x1bee13c817304f9 0x133c37ec17704f5))))) (q (q (q (q (w 0x5040cb46ff849a 0x1c0e0e082188e03 0x1c1632684750cf1 0x1c1e2fd84830b85) (w 0x9ea384c5c70025 0x1c36126870b8356 0x17ec2e581f90c95 0x1c4624185da8e1f)) (q (w 0x1762389c14103e1 0x142238ac5cb068a 0x142609b850f0a62 0x1702287c20903d9) (w 0x6ac2d24717847e 0x12fa38cc5c104be 0x144c14a471b8946 0x1c7e126827a8e3b))) (q (q (w 0x17c2390c7190be6 0x17e2391c5e508ea 0x1c9e3018725882a 0x141609b85050a15) (w 0x4c285c03b0339 0x8b4114808703c6 0x118424f472982ae 0x1cb6121822a8e57)) (q (w 0x1cbe11580410451 0x16b2398c24304f1 0x354379473380c6 0x97c2d3473581ae) (w 0x17e412b85c88e6f 0x1cee0b283f08e73 0x1cf630384710c09 0x1cfe2e184770c0d)))) (q (q (q (w 0x1d062fd847b0c09 0x11523a1c1b304ed 0xe6c1f6474588c2 0x19941e686728e8f) (w 0x1d2e230849a8e93 0x1d3632383cd0c85 0x181a3a7c4090875 0x17623a8c4fb09e6)) (q (w 0xf342dc475389e6 0x6e413d47558b6a 0x194a3acc24d0eaf 0x1ae635c85eb096a) (w 0x1d6e30d84130c45 0x16523aec1410339 0x139a3afc237046a 0x108c2fc47618946))) (q (q (w 0xa3c1e147638b4e 0x142410147658512 0x58c285822c8407 0x142e2d580128a13) (w 0x1ec19680e10129 0x18bc20f86428ecf 0x1dae30680128ed3 0xf5a3b6c4f30cc5)) (q (w 0x1dbe21d8439057e 0x1dc623f84790c91 0x1dce27b84f30ce1 0x2743bac1c503d9) (w 0xaf4161843c8eef 0x199c20e85b88ef3 0x105c20885b68ef7 0xfc41d0477b8ef6)))))) (q (q (q (q (q (w 0x16f23bec00f0086 0xfc23bfc5af068a 0x123a3c0c16d02f6 0x8f4133478388ba) (w 0x8e40aa821a8f0b 0x1e260e182188f0f 0x1a1a3c5c00901b1 0x704114478d8236)) (q (w 0x1e460e084448f1f 0x6323c9c1c303c1 0x14bc27e479582aa 0x1e6619480948f2f) (w 0x2dc05d82c50061 0x13fc27e8004858b 0x13fe1fb84c089fb 0x99a3cdc45b0979))) (q (q (w 0x67c134479d8e1e 0x1e8609c81de8f3f 0x15d23d1c19f04d5 0xf8a3d2c1f703f2) (w 0x5542de47a7872a 0x7e42d347a98be2 0xde425f47ab8b46 0x10402183f28f5b)) (q (w 0x10ec15f83068f5f 0xfc1f947b18872 0x7e413547b3807a 0x1ede1fe83ec8f6b) (w 0xe023dcc23504cd 0x70c0ed47bb8656 0xf1c17f842e8f7b 0x1f061fe84c88f7f)))) (q (q (q (w 0x6623e1c13b0315 0x10da3e2c16d02e6 0xbfc1c847c7879e 0x1f2611882688723) (w 0x7723e5c32b099d 0x117431e47cd8132 0x16e40d1854c8f9f 0x1f4e0c081a50fa3)) (q (w 0x181a3e8c67b0fa1 0x25c0f047d583fa 0x1f661fb842c8faf 0x12323edc2390afd) (w 0xc9415147dd878e 0x1f861eb84368fbf 0x126a3f1c31f0545 0x70c22347e588da))) (q (q (w 0x1fa61ea849a8fcf 0x7c23f5c1670339 0x158c00947ed8292 0x1fc622d848e8fdf) (w 0x1e5c28947f388ae 0x11ba289c295000a 0x84413c4797898e 0x1fde0e381f08feb)) (q (w 0x1fe62a281a70315 0x8b23fdc1c7045d 0x116c25f47fd847e 0x200619384c88fff) (w 0x200e31f80c50b0d 0x201627684fb0c11 0xe3a403c2b7055d 0xcac229480985fe))))) (q (q (q (q (w 0x203611a86ec9017 0x134c407c3470715 0x204e26685be9023 0x195240ac4b50ca9) (w 0x71c22c48178962 0x206e23884e69033 0xd8a40ec4ed09cd 0x208625a881f861e)) (q (w 0x208e15f82b50781 0x1e12412c17b0991 0x13d4133478589de 0x20a627c84e6904f) (w 0x116c245482b8d1e 0x173418785ca905b 0x105417b82ea905f 0x10441fb83dc9063))) (q (q (w 0xf3421e43dd894a 0xc4418585129067 0x10f40bb84368617 0x144e16583e28623) (w 0x50c41ac1590025 0x10e420682a2906f 0xd2c24848398ef2 0xdbc1b2483b878e)) (q (w 0x108c273483d894e 0x210623984e6907f 0x1284421c40508dd 0x114c22c814703c6) (w 0xa7c15c8317077e 0xe6c1f682af100e 0x211e20083d8908b 0x127c423484988c6)))) (q (q (q (w 0x114c22a831d03c6 0x10a2423c2a31092 0x16ac18b484b85ee 0x21344218452909b) (w 0x51c423829f07a2 0xe6c2d583bd0786 0xdbc25384ba9087 0xb344228842908f)) (q (w 0xe6c2d583f307da 0x5a40e642cd801a 0x341cd82cd08b2 0x211620085b89087) (w 0x1e0413c484d85ee 0x214604c833a909f 0x48c08448538ab2 0xcea42bc05910ab))) (q (q (w 0x1e0437e4859812e 0xaa41a488508dfb 0x210c2da85590b5e 0xc1242dc5a308ee) (w 0x10ce036806f0866 0x169a42ec2f905d5 0x42c08d86fd8dfa 0x215c29b82f9071e)) (q (w 0x16bc154877f10b2 0x16b442185b510b6 0x216e2d18477090a 0x1fa242fc3fd0b7d) (w 0x120419d48618802 0x2642ac48638b46 0x16bc1548863069a 0x168c2318861067e))))))) (q (q (q (q (q (q (w 0x16e2432c5b510c7 0x13c4274885f90be 0x21942de885b10cf 0x217a42dc8430b5a) (w 0x214a434c4f709da 0x118c430833f069a 0x214e2d185b50902 0x15e4435c3710715)) (q (w 0x1bf2436c0cd0b62 0x42c0668579022a 0x43c06685788dfb 0x1dfc37e886c90df) (w 0x129c1e3885e8dfb 0x16fa42fc4e70d06 0x214c37e4871894e 0x16b442d85af0552))) (q (q (w 0x16f237ec8430b6a 0x16b437e886710c6 0x1fea37ec8430b6a 0x584166484382d2) (w 0x216e1b7838a90a7 0x81c24e83c50759 0x11fc27386cb0b4e 0x169425a82a9083e)) (q (w 0xe4c439c5b110c7 0x16bc2da846308a6 0x1bf442985ad1086 0x164093810890eb) (w 0x21e617c838e90ef 0xcec04b88770a6e 0x12d427386cb0b4e 0xaa420f85a508fe)))) (q (q (q (w 0x16c443dc5af0b5a 0x5240f7487d8efe 0x14dc08b8559040a 0xcc219487790ee) (w 0x43c29b85790092 0x2840838559022e 0x139c36585a710ee 0x107c2d2847f096a)) (q (w 0x42c2da85af0b5a 0x21f415085b10867 0x214c2da884310ea 0x93c13c48758dfa) (w 0x115c0e3887290ef 0x214e42985b508c6 0x213a436c77f10d9 0x15e408a85a7040a))) (q (q (w 0x42c4378559019a 0xe4c2d6885310da 0x16bc43a804107e6 0x12f237ec8690dfa) (w 0x12f60e6822d0462 0xa843bf843310f5 0x210c2de88670b6a 0x16fc43384a7097a)) (q (w 0x116c23184650b7a 0x16c4166845308b2 0x1bf4022804307ca 0xcea166c3f5001a) (w 0x2642d684338552 0x16d419f834d0ab2 0x16bc1cd88610906 0x8ba25ec46308a6))))) (q (q (q (q (w 0x1bf6368845907ce 0x16b420f86930b61 0x16ac37e85a504b6 0x1bf62da85bd08ee) (w 0xe2a421c36f0975 0x211c2d8484f86f2 0x115c22d84650b7e 0xfd437e8087108f)) (q (w 0x12f42d582cd0026 0x1bf60b883f2897b 0x12f42d181c9108d 0xfd437e839b10d2) (w 0x12f62d582cd0026 0x16d437ec41f09cd 0xb3416884bc908f 0x15e2166c2a10b56))) (q (q (w 0xdbc1b885bf0492 0x204e1b78813097b 0x16c42d688630b5d 0x114c1c98457038e) (w 0x16d423185ad10ca 0x119442185be90a7 0x1194438884388b6 0x204e1b4881290c7)) (q (w 0x71c1f387810451 0xf1c42248659032 0x114c1c98473075a 0x21942d284b51086) (w 0xaa420f83f50b62 0x210e2d185ad0b5e 0xe1a422c4a909cd 0xfd44318813109a)))) (q (q (q (w 0x169412d885e9027 0x218c22983931026 0x107c23983f50b62 0x210c2d685af0552) (w 0x16d442985bd0efe 0x210e2d582d09027 0xb3400388130542 0x213601583be9027)) (q (w 0xe6c2298849077a 0x212443488129093 0x1a342dc42cd859a 0x1a0e1e386828d1b) (w 0x1b2409c5b90d0a 0x204c2da4849815e 0x214e08c82669027 0xbc41c6485f846e))) (q (q (w 0x21961b7838690c7 0x1b42433c4a709cd 0xe4c409486982d2 0x1a3634685b490db) (w 0x772437c2a905d1 0x31410c487183fa 0x4641c548738472 0x21ee178838690eb)) (q (w 0x123243ec209093d 0x4541c5487f83e6 0x220e1b983649103 0x2216015802903dd) (w 0x522443c2f70859 0x22260f581ed004e 0x16ac16684070545 0x212e27b884a859b)))))) (q (q (q (q (q (w 0x16b4445c2a9066d 0x223e1648360911b 0x22462da847f0b5d 0x16f41e3884b0b59) (w 0xa8c18e83210fd2 0xb341fa85ab080e 0x224e34285b90b6a 0x169c44ac34710e9)) (q (w 0xc7443048978ab2 0x224c1ff82a30642 0x2232430c2cd0b56 0x11fc18488610efe) (w 0x21862da82cd0b5e 0x16b2446c77f0715 0xbdc1c34893883e 0xdbc44dc5ad1133))) (q (q (w 0x5c416483f2913b 0x2094266489f86c2 0x1184151831f104b 0x145c14a48a18806) (w 0xe6c184889e8a2f 0x16fc1b784a710c2 0x16c42d582cd1142 0xefc01582ae913f)) (q (w 0xf641de48a1877a 0x1b043bf83369147 0xa9416683090b5e 0x21841cd889f1146) (w 0x21861e6849a859b 0xd82166c4010599 0xda41c3489f86de 0x229e23084c8914b)))) (q (q (q (w 0x14da454c2c907e1 0xf5425048ab8236 0x22b2457c20b115b 0x11fc41548b18412) (w 0x156445785a71162 0xdbc44c833f068e 0x16bc34285b90b6a 0x13dc342c5ad094e)) (q (w 0x226a415c5b10b72 0x229c3f48369067e 0x13dc41585bf08c2 0xa52415c5b9059a) (w 0xdbc2d8489b8a32 0x22c62378452915f 0x13c41c9882d08a5 0x16e42da83c708e6))) (q (q (w 0x204e2d682a91026 0xf1c23984f10915 0x16d43bf8812905b 0x204e41585af0b7a) (w 0xf2a415c3010875 0x53e1d683b3029e 0x229c26582d90f01 0x6ec29b43cb88c2)) (q (w 0x10ec1c382f91167 0xdbc27688b590f6 0x16ac15183cb0b7e 0x82435243cb859a) (w 0x1a9634786cb0142 0x14842928399029d 0xd0414a85190a3e 0x11fc15483cb0686))))) (q (q (q (q (w 0x16a42d6841f0b5e 0xf6c22085b30b2e 0x121421282d30b6a 0x53e2d582a31026) (w 0xe321a0c4ef09cd 0xd74175434386de 0xe66279838686bb 0xcec0f986af0f55)) (q (w 0x169c365811b104e 0x924127844d0462 0x16fc2bc84c9099e 0xaa41cc836f06e2) (w 0xfac29b85af0efe 0xb5c16e83010b5a 0x16f43f0847305e2 0xa8c2da82cd029e))) (q (q (w 0xe2a0a7c8130b56 0x53c2d843cb867e 0x82c35285a6829f 0xcfc1a3849f0ab2) (w 0x1a142d684e7116a 0x11fc0a78463059a 0xdbc25385b50b5e 0xeb228cc5b51126)) (q (w 0x3141b243ad8552 0x16941648525896a 0xdec2bc82470f02 0x16fc45384cb06d2) (w 0x53c23182cd0a32 0x13ec12685a68a33 0x118c27685bf0996 0x165c28c85b08b2f)))) (q (q (q (w 0x1f8228cc14f059a 0x16922cbc68d10f6 0x71c347468584b6 0x54c10b468d8d96) (w 0xfac02282d08d4b 0x21b422946af87da 0x16fa3d5c5b50552 0x204e1b4836f0992)) (q (w 0xbc42d8886d8732 0x16b43bf87ab0fc2 0xb3428c85af0b7a 0x16c41b785968f57) (w 0x116c23285bf0efe 0x14642de84f30f56 0xe320a7c2cd029e 0x904115451986d2))) (q (q (w 0xf1421c4597819e 0x1f84178886c8f57 0xa84022884290db 0xb341cd83eb0e8e) (w 0x1a3410b4843829e 0x9dc2d285a7046e 0x54c24a816b02be 0x22c425388a10382)) (q (w 0x5b422984cf0b7e 0x16c416c874708b2 0xfac2d588430546 0x53e0a782cd0736) (w 0x9aa346c3cd086d 0x9c0f5484383ee 0x81c24f489383da 0xe7e147839e916b)))))))) (q (q (q (q (q (q (q (w 0xc5a45bc07d0129 0xa241574317851a 0xb4614582d0855f 0xb3a18ac28d0629) (w 0xa2c34e42cf8516 0x1f4613087d08d3b 0x1e5a403c289100d 0xe941e447978656)) (q (w 0xab614082ac874b 0xfea1e4c3a908bd 0xe9c1fc43fb874e 0xc4e142831287f3) (w 0xe5a099c1330279 0x81438b4135826a 0xe5e03187ea827b 0x1b4a22fc4f70d69))) (q (q (w 0x81438c46b584aa 0x1c5e27b88088da7 0x207238cc4a90f0d 0x8143904787894e) (w 0x78612d81e08e43 0xe2a3f5c4a706c1 0xa14185480989f6 0x22e627b84288617)) (q (w 0x214241dc4f31075 0x120c27348bb868e 0x217e12a885e917b 0xe421ccc3450731) (w 0x1404002439189ee 0x1628180048a03 0xa5209bc507026d 0x14bc28642958a2a)))) (q (q (q (w 0xa5629882948a07 0x146a283c52d0a2d 0x147c280450d8a3e 0x145628f889a8a03) (w 0x4d2002c5110009 0xe7209ac3a3050e 0xa3c00943a3851e 0x145e30d80128a23)) (q (w 0x4a28dc6250025 0x160c009451f8c46 0x14be31480128a5b 0x4a298c61f0025) (w 0x13bc35a45418a82 0x1a5e23b86968d6b 0x1b3a38cc25d0e31 0x1043be46cf89e6))) (q (q (w 0x226e276885a8efb 0x22ea41dc4731075 0x22c18b48bb8906 0x1064165886e917f) (w 0x230620c84e690df 0x96c2d382070b45 0x231600e81489187 0xd82463c4b109cd)) (q (w 0xb8421d48c98596 0x8bc0b6822a9197 0x233e11b86ec919b 0xce2468c2cb06cd) (w 0xc7c40548d38132 0x115419084589017 0x235e20d88c691ab 0x139a46cc41b09cd))))) (q (q (q (q (w 0x11d427348db8d82 0x237e100826691bb 0x8aa470c17b0999 0x23642db48e3819e) (w 0x239e231886091cb 0x23a605380a50a21 0x7ba475c24b04f5 0x8f413448ed828a)) (q (w 0x23c606180f091df 0x139a479c7a30875 0xc2422b48f588ee 0x23e617d82ea91ef) (w 0x23ee0e480a503d9 0xf3418848fd840e 0x1a6e0e0869a91ff 0x1e7e1e6879f0879))) (q (q (w 0x139a480c243099d 0xb2c3f54903894a 0x13041fa843a8fd7 0x169436588c2920b) (w 0x241e06283629187 0x10a2484c4ad09cd 0xfd4214490b882a 0x29c052850a921b)) (q (w 0x244620a84e6921f 0x16d2489c4710b5a 0x8c00948a39146 0x245e256881a922b) (w 0x222a48cc3fd0d5d 0x12ac273491b861e 0xa9415488a2923b 0x244e48985b89147)))) (q (q (q (w 0x139a48fc1f304d5 0xb2c1744921895e 0x11742df49238836 0x249e40d85bc924b) (w 0x9ea494c9110b71 0x24b60dc892b847e 0x139a221c30f0885 0x247c24f492f88f6)) (q (w 0x24ce23388249263 0x10e249ac3cd1141 0x12b448849378802 0x12b41b0493988e2) (w 0x24f623584c89277 0x16e42d6841511b5 0x24fe16c83ea91b7 0x67c18088ab0dd9))) (q (q (w 0x16b2455c439086e 0x9442bc494191ca 0xda41b884cf1287 0xe6c225886c928b) (w 0x21b60a782cd0b7a 0x21b41f58945111d 0x2504166814f0612 0x16fc36085bb0b62)) (q (w 0x251e12884ce9283 0xdc42bc83690812 0x252e08a88089293 0x112c3f082dd0f81) (w 0x223c1f5494d8736 0x236e4a088da911f 0x12f61b484bd099d 0xfb24a0c8990b71)))))) (q (q (q (q (q (w 0x2546166894f82be 0x112c4a687e30f81 0x53c25e894112a2 0x12c42d285b7059a) (w 0x16b42d588db096a 0x236e2dd85bf0b62 0x2392489c4ad1225 0x11c4256894507fa)) (q (w 0xe1a4a6c5ad0b7a 0x254e273836105ca 0x16bc1878913129a 0x12b42de84710b5a) (w 0x19f400c82ac9227 0x6617b841505d6 0x249a156c9390b79 0x5441d24927895a))) (q (q (w 0xe9648985be82a3 0x236a489c30f12a5 0xa8a1d2c5b1074a 0x133c46dc37b06fa) (w 0x25361c984489273 0x223a4aac30906c1 0x223e0a7839b0612 0x14a21d2c77f0749)) (q (w 0xa841a849578a0a 0x2006192880092b3 0xfe425d495b86a2 0x25761e783bc87f3) (w 0xe924afc1bd04f5 0xe1c1788437079e 0xab42dc85bf07fa 0x106c2db841f0b6a)))) (q (q (q (w 0xd821d2c77f124e 0xfe42938507061a 0x106c17282f505e6 0x16cc1d2838708ba) (w 0x249c15685bd0b52 0xff44a3430d8efe 0x15e4493841b0b6e 0xda41b783710b7e)) (q (w 0xab615685b9061a 0x10da186c29d0d5d 0x10e21d2c2b9056a 0x22621fcc43b057e) (w 0xe6c45845078efe 0xff4166829f108e 0x141c2dc82ad0b76 0x23943bf89530612))) (q (q (w 0x1bf41cd85b48a0f 0x16ac0a7829d0d5e 0x23944a983090b76 0x1b043bf82ad0a0e) (w 0x149e1cd83ea8a0f 0x24622d9c19f0dd9 0x139c20d85b70736 0x16ec2d585b51292)) (q (w 0x16fc15689110b72 0xab637e850706de 0xab2283c10b071d 0x5400242ad8d82) (w 0x147417682e9006a 0xcdc19d80770626 0x122c0a8848e800b 0xe3a00ac2950a46))))) (q (q (q (q (w 0xab42d840358efe 0xf0c15c83be80ef 0xa5617b838e82a3 0x99a156c2430459) (w 0x5cc1fc42b983e6 0xbdc2dc83fd099e 0x122e43689508627 0xe6228ec4db066d)) (q (w 0xc4c20285b1097a 0xc344a84313829e 0x16ac1fe87c10896 0xa7420286ae861b) (w 0xaa42da839b1146 0xc4c184830d0a3a 0x1dfc2d785bd0b56 0x12b42dd84b50b4a))) (q (q (w 0x12c42db84a70b7e 0x1aba186c0770b62 0xc4e1cd852705b2 0x8ac225c44d0995) (w 0xe043578249019e 0xff4245829d053e 0xda44a085b10b56 0x16ec2df85b7061a)) (q (w 0x12b425384b10b4a 0x1dc3bf85b1096a 0xc360e8822e80ef 0x122e15e82c30dc1) (w 0x8b2291c2c90cf9 0x1c0a360c16901a6 0x17428547038186 0x228e0af83f290db)))) (q (q (q (w 0x8fc48cc15f0459 0xc461e78310924f 0x1b8435783cf073d 0x71c0f546af87fa) (w 0x30403c80949293 0xb2c1754079817e 0x25461bc838c85d7 0x1e7a4b0c0c30431)) (q (w 0xbdc1c6479f90c6 0x16d423c86fc92c7 0x259e103827692cb 0xefc1de802b028d) (w 0x25ae0e981f092d3 0xc1a4b6c0a7028a 0x25be21c84370376 0x22824b8c3d30545))) (q (q (w 0xa8a4b9c3bd056e 0x9f24bac34f069a 0xb7434049778416 0xf4c3f24681864a) (w 0x5cc21c4979853e 0x25ee1fe83cd099e 0x25f62028781099d 0x133a4bfc20b0941)) (q (w 0x7424c0c405048e 0x8a44c1c22d010e 0x25e4200896e930b 0x10542da85b9079a) (w 0xf343f2496f883e 0x25bc2da85b90542 0x1dc273841f082a 0x16ec2d884ad08f6))))))) (q (q (q (q (q (q (w 0x261e0e281f092df 0x22a24b7c96f0b5d 0x10e41b4893b02d6 0xc3c1fe897b079a) (w 0x251e202894692f7 0x1dc23d897b1251 0x25bc2dd85b1095a 0x25ee08d838c92df)) (q (w 0x12b44b2896f0b5d 0x1d524b7c5bb0b62 0x168a3aac41f082a 0x12b446c49898132) (w 0x25bc2d885b70b76 0x262e23d85ae92df 0x16ba4b7c5bb12de 0xcfc2dd84ad1226))) (q (q (w 0x26362d8836f12de 0x25024c7c3b703dd 0x7142854941879a 0x16ec4c5898c9323) (w 0x264e08c838e931b 0x263a4c5c98b0b75 0x1d54273498f8932 0x16ec2d884ad132b)) (q (w 0x30c084499780ee 0x169445585a69333 0x12f4118824f0546 0x122c1fe84cf1002) (w 0xdc42bc83690b56 0x12b42d789131252 0x25bc19f85bb0b62 0x22ae4cb898d0b7e)))) (q (q (q (w 0x265c45583a112e5 0x22ae4b785ab1316 0x2592489c4791235 0x16ec2d884ad1156) (w 0x223e166888e9157 0x136c1b7891b9122 0x25ca494c5b10586 0x22444b2c5ab0736)) (q (w 0x24a6455892912df 0xdbc26d83d1111d 0x22cc21d488f8b7e 0x2242459c2f105f2) (w 0x223e4558077111e 0x71c4c5c15f0451 0x8c411b85a5131b 0x265e10385a7097e))) (q (q (w 0x16d44cdc39b12d1 0x116c4cb85a30902 0x223c26d849b0942 0x24a4455807706de) (w 0x246a447c5b10b7e 0x136c16182cd1026 0x229a409c46112de 0x16ac1e882cd0626)) (q (w 0x204c24d8891059b 0x22ac44785b108c2 0x25042da481380ee 0xbdc1fb88b8911f) (w 0x246e4aa84529173 0x22e42dc83cd1121 0x16dc2708077078a 0x24a608c88089123))))) (q (q (q (q (w 0x1e7a4a0c36f1131 0x21d42ac4955846e 0x127410382090b4e 0x26761b7807712df) (w 0x2841a982bd0621 0x118c24b844d03da 0x25cc24185a3133a 0x224419f89410b72)) (q (w 0x11fc2da80771156 0x16ac40985bf0b5e 0xdc44a184cc8623 0x11fc447889186d2) (w 0x22ac230833f12de 0x16bc24185a300ee 0xc4423088910622 0x242a188c0771156))) (q (q (w 0xf342dc82f707ee 0x223e23f85b5078a 0x12841048207112d 0x168c447836f00ee) (w 0x1dc2df85af0906 0x4542d3488f8b6e 0x225e1288579049a 0xe3444b890d0995)) (q (w 0x126c1e284e105ee 0x242e03b88ab08c2 0x16e41e6839d1235 0xb2c26d85ab1216) (w 0x223c230849b0b6e 0x118444880771156 0x1dc4558311111e 0x28c47643119026)))) (q (q (q (w 0x204e0e3822a873b 0x1da188c3110b61 0x223e18884a7132a 0xc444558965108d) (w 0x129c44788e5108f 0x22462df85b10622 0x53c2da83091115 0x16bc19f82c3059a)) (q (w 0x23b618884e69117 0xd3c2ac81c71311 0xcec184814f08ae 0xcfc25a851d0b4a) (w 0x25942da82a9108e 0x1dc23083111116 0x16c42d788ab1122 0x106c18888c6829f))) (q (q (w 0x53e2d8814f0b6e 0x265a28ec4a711d9 0x2184250896908b6 0x16d42dc85b70736) (w 0x147420f84150836 0x22ac253836f111e 0x16c42df814f00ee 0x211e027806c8a3b)) (q (w 0x229c26582490701 0xa7c486888b88c2 0x169416687e9053a 0x16c425884b50b6e) (w 0x1094230849b078a 0x1d5418882f709ce 0x22ac0a784610936 0x132a0a7c0770a3a)))))) (q (q (q (q (q (w 0x223e44b82cd8816 0x22ca188c31111c9 0x12c4188489187fa 0xe3444885b70b62) (w 0x11840a785b9111e 0x53e03b88ab0a3a 0x53c1b488e1114d 0x1dc455851d08c2)) (q (w 0x114c45f845480ef 0xc4611f8276829f 0x15e228ec48109cd 0xc3c19b488f8242) (w 0x225e22d871a9123 0x22ae14f84670fd1 0xa8a459c3cd0291 0x101426548bf88ce))) (q (q (w 0x10040dd843a91c3 0x23b61a388d291cb 0x242e250820912d1 0xe32486c9330545) (w 0x230248dc2ff0226 0x122c4ad48c18956 0x117438d493387fa 0x250e14f83809283)) (q (w 0xf224adc20704f1 0x1f7a1e4c5150a56 0xc6c1e4451585b2 0x75626084bb03aa) (w 0xff424588010545 0xf2614e89588637 0x9ea245c2c306a1 0x6e4295c43b02f6)))) (q (q (q (w 0x2006090827a8fbf 0x8ba4acc0a103d9 0xb643f149658396 0x25be1e6890a8fc7) (w 0xce24c4c1c10891 0x1dc2d64995861e 0x265e35f84e680ef 0x16f24cec47110cd)) (q (w 0xb241b2499f8692 0x133420488be9343 0x16ac1e9824d099e 0x102c0dc843a917f) (w 0x13dc2dc84fb0b4e 0xc1a4d1c4ed0b7e 0xcac15149a5824e 0x22fc12682dd0996))) (q (q (w 0x16ae2d582bf0862 0x16ac20581b90871 0x16f427d85a71346 0x16fc27b85b909e6) (w 0x1a0424d45ab89da 0xdc41b248bf8992 0x208606288209347 0x126a4d3c30f06c1)) (q (w 0x25c0ee49a98986 0x1de2d580769357 0x10ba2d5c1770995 0xc9c23649ad85ee) (w 0x141a4d8c49d135f 0x2940e949b389b2 0x9e24dac1eb03de 0x22742d849b78242))))) (q (q (q (q (w 0x22762dc807709b2 0x25024dcc393075d 0xbfc1c649bb89b2 0x16ba4dfc537137b) (w 0x49c4df49c1868e 0x26fe085807709b2 0x16fc45786fb0b72 0x230e11f88c29387)) (q (w 0xbfc4e2c1170719 0x82c0db85590a6e 0x9ec457807709b2 0x1dc44e877f1186) (w 0xde4447477f8b72 0x16e44e1877f137e 0x214009477f8b7e 0x9242bd488f804e))) (q (q (w 0x22761b783710bb6 0x1722457c4b10ba5 0x2022461c5d30836 0x58c11649bf86de) (w 0x271e06587089387 0xe3a4e4c1530311 0xde440449cb868e 0x273e42d85cc939b)) (q (w 0xe324e8c2010bb1 0x59411749d386e2 0x275e1a5889a93ab 0xfca4ecc0270025) (w 0x10443ec49db8736 0x271e06689c68fb3 0x172a4eec169045d 0x12a42e049df868e)))) (q (q (q (w 0x13fe25284fe93c3 0x252a4f1c1a504d1 0xc043a749e586e2 0x279e23c89208e9f) (w 0xe1c4f4c2f90a71 0x135c19f8779036a 0x10542ea84230b46 0x14e408c887893d7)) (q (w 0x1de40d981b50b86 0xcfc2e389750ab6 0x10542ea829d09ae 0x524f6c4230b46) (w 0x138426b837706ea 0x173c2e28415083e 0x11744f582b1067e 0x1b842ed89ed0bb2))) (q (q (w 0x175c15e84150baa 0x174420d85d30d16 0x5616182b7083e 0xdd60118193028d) (w 0x172200ac0150b91 0x135c1b7882f12a6 0xcfc27084dd09ca 0x1f021bbc5cd0bae)) (q (w 0xf34249839f127e 0x1b841fe831b1266 0x230c2e383770bb6 0xdde20f85c88637) (w 0x254e193831d08a5 0x168a1bbc3770ba1 0x1d1c2e4818f0846 0x254c15183ff0876))))))))) (q (q (q (q (q (q (q (q (w 0xc6c1bb839b0786 0xc6e46180150b8e 0xc6c2ea84150b91 0xdde02f819a8637) (w 0xbc44f5c4d710c9 0x63c21c49ed8b9a 0xf341a849ef8782 0xb7c16b83f113de)) (q (w 0x174418d80150542 0x168c20a85d5083e 0x27b42ed49ef8846 0xc6c340833f0f82) (w 0xa8c19384150baa 0xc6e2e3801513de 0x8b24f6c1b50331 0x68c46749ef82ca))) (q (q (w 0xc6c2e449f18236 0x27ce1cd89528637 0x27d61db84350335 0x230a4fbc1af0331) (w 0xc7418b431b8636 0x66c0b5819c93f3 0x27f60da819a93f7 0x14e434fc2f90d3d)) (q (w 0x27fe0d981b50b86 0x175426b833f087a 0x172421185a3082a 0x66c1dd88a09403) (w 0x280418381b500c2 0x174418d80150b8e 0x168c20a85d5083e 0x201a00ac5c90846)))) (q (q (q (w 0x27fc1dc819b004a 0xc6c26b833f002a 0x10542ea841f0ba2 0x562e484230b46) (w 0x10542ea83ff0875 0x135c4ff841b0ba6 0x10542ea84230b46 0x10e41da83ea8773)) (q (w 0xc6c1dc82d713fe 0x108c2d1801507fe 0x107c2e884150baa 0x135c2e4841b0ba6) (w 0x3543844015867e 0xb6c168431b81ae 0xd5a1dac3f307da 0x23aa1aac355053e))) (q (q (w 0x72c1154357836e 0xeee27d84e68773 0x27fe078807b01e9 0x8a2500c12704f9) (w 0x10ea501c22d010e 0x1844f44a0582e6 0x26524f4c5a30b92 0x31438c499588f6)) (q (w 0x175417d85388e33 0x28261658364940f 0x62a505c15507bd 0xe4c1f14a0d8272) (w 0x1e863d083c2941f 0x662508c15507c5 0x6bc3b74a1382e2 0x285e4c481f0942b))))) (q (q (q (q (w 0x99a50cc2d7060d 0x7a41174a1b83ee 0x287e0418012943b 0xeca510c1cd08b1) (w 0x58c1864a23872a 0x289e0a081ee944b 0xf0a514c1710871 0x4642b44a2b828e)) (q (w 0x446088880c945b 0x28be1f9817107d5 0x1512518c2c30781 0xb841c04a3385fe) (w 0x28de26684cb146b 0x10aa51cc1a50dd9 0x4ec1d84a3b878a 0x28fe0dc8310947b))) (q (q (w 0x62a520c395075d 0x131c2364a4380aa 0x29160aa8216898f 0x291e01180250785) (w 0x1b9a524c43b0bd9 0x161a525c0a7014a 0x4e40c3480d901a 0x7ac0538a1e949b)) (q (w 0x27c3794a4f83de 0x14c0c54a518136 0x28ee51d83be94a7 0x7c252ac40f099d) (w 0x111252bc19d044a 0xf4c21b4445872a 0x296e230814e94b3 0x101452ec2470995)))) (q (q (q (w 0x114c04581cd14bf 0xfca530c46108aa 0x211216dc3ed05b6 0x212c2fc4a6389d6) (w 0x299644d86309097 0x150a533c2a905d9 0x1cdc2e14a6985ee 0x226c2fe47378d1e)) (q (w 0x29b627b829494d7 0xfb2476c48311d9 0x120c31f4a6f8802 0x120c4334a718b9a) (w 0x8b402182d094e7 0xb6c1f6817b07e6 0x115404581cd02be 0x6942fc4a7588a6))) (q (q (w 0x10a6214842b05ee 0x17324d1c4df1345 0x1a1253bc5e704b6 0x9742d1468584be) (w 0x1a161028685027a 0x292253cc4df06c9 0x662524c2f105f6 0x29f60b18a7b80c6)) (q (w 0x245253fc4d90719 0x24560cc81970076 0x8fc540c12504f5 0x2a0c3428a809507) (w 0xb2c3a385d28d0b 0x26ec06289a30bae 0x17240cb8a770296 0x26ee1bc85d90012)))))) (q (q (q (q (q (w 0x26ec3e280650dd5 0x5ec0b682310302 0x92c2bd871f0bb6 0x1a14092827b027a) (w 0x4f6102820b1506 0x14ec0898a490719 0xde40cc80610bc6 0x92c0b6817b0afa)) (q (w 0x1c84092827b09b2 0x1a14092813d04b6 0x6ac2d1413d9506 0x814342c25b04ba) (w 0x26ee16589a28e43 0x246a524c1ab0279 0x16c42bc877f097a 0x16e426c822d019e))) (q (q (w 0x5dc0db85370eae 0x133c2ed44bd82d6 0x174a3abc36906e6 0x29e416482cb07e2) (w 0x15ec3ab85c904be 0x8b406180cf0b9a 0x12f412f816b02ee 0x9bc39086d31492)) (q (w 0x4f6102813d04e6 0x57425ec0d70459 0x1c860ac89148da7 0x1d5e1168a031229) (w 0x5cc3944a4982ae 0x2a0617d87d894f3 0x2a0e265832b08d5 0x1f7627184d90fb9)))) (q (q (q (w 0x2a1609f80a303e1 0x180a540c4d91501 0x2a1e3b787dd8fba 0x2a2622a88d508dd) (w 0x169a545c0650ded 0x1fdc2ee825d032e 0x1e440f84a8d8142 0x117405084e309be)) (q (w 0x17fc5468605072a 0x2a360b9816d0c0e 0x181c2ff845d150d 0x2a24302817b02e6) (w 0x12dc0f98a8d03c6 0x83c09e83db0746 0x1943e24a87827a 0x2a340a58196951b))) (q (q (w 0x82439b816d02e6 0x180a543c13d150e 0x6bc39c853d1502 0x55c0cb819f035a) (w 0x170c12d85dd0e6e 0x2a464dd85f8951f 0x1112547c13d151d 0x7040e4860508ba)) (q (w 0x181c2ff84e309be 0x7c409e8a8f0412 0x2a2a549ca8f0142 0x2840f84a8b80c6) (w 0x2a5e0328012952b 0x6bc0cb819b02b2 0x2a6e0b5819a9533 0x17ea54eca8b13f5))))) (q (q (q (q (w 0x111c3024a9f868a 0x111e27184df0fee 0x9742d38a990fb9 0xc3c2fd47dd8bee) (w 0x111c30285fd1543 0x111e050813d0fee 0x7cc22387dd0bb9 0x1f7609e82090c0e)) (q (w 0x180c1fb83c71095 0x177412e85a71532 0x1f7422e86050fee 0x181c5498a950382) (w 0x139454782090142 0x1f7609e85ff0bee 0x121425b81e31511 0x83c09e845d0c0a))) (q (q (w 0x1f741ed83a3027a 0x2a7c24747dd890a 0x7cc27184d91097 0xaa41d94a8f827a) (w 0x26ea549c4e509c6 0x2a5608e857f018a 0x15fa3eec7dd151d 0x30c06785fd1522)) (q (w 0x96c2ee8157045a 0x181c10487370b86 0x1f7609e8a870fba 0x2a1e06a80d70ded) (w 0x14c030885d0a79 0x55c543822d0f8a 0x170c0a1825b0bba 0x4f427282090e6e)))) (q (q (q (w 0x97446685dc90bb 0x83c0f181410b4e 0x30c41e4a8f827a 0x17f4165885d151e) (w 0x2a3e3ee813d0bf2 0x169c543825d0bb9 0x1772548c141028a 0x170c0a1825b150e)) (q (w 0xe32548ca910e6e 0xbe41754aa385f2 0x1772552c4e505d7 0x7241d046b78d6e) (w 0x169c54583c303e2 0x17dc12d825d0b86 0x2aa655185f8954f 0x48c2bf853d06f2))) (q (q (w 0x1364555c10b023a 0x5441574aad827a 0x2ac61e18025155f 0xf6c2fb87f70742) (w 0x2ace09e87dd151e 0x14f455acaa50bf9 0x1774559873700c2 0x2ade09e85f900a6)) (q (w 0x7c403e88070171 0x170c2d380251516 0x2adc12d825d154e 0x1f745478aad07b6) (w 0x1840184ab7827a 0x97455385a70576 0xaec1e04ab98036 0x1cdc0308031058e))))))) (q (q (q (q (q (q (w 0x6c55c85dd1566 0x1f741ed813d156e 0x2a2c39b47dd951e 0x4f43ee80a10136) (w 0x96c0b185dc8fbb 0x1cdc2e186f7033a 0x2ace050809f0136 0x17e42fe82cb1079)) (q (w 0x1f7455981090186 0x1f7609e8a8f155a 0x11740f881c1088d 0x9742ee87f70c0a) (w 0x1cdc10486070b4e 0x26843c04447827a 0x17f42bf837309be 0x8bc11480c3019e))) (q (q (w 0x17740af844703c6 0x180439b85a704ba 0x2192223c13d0fba 0x136454f85fd05f2) (w 0x26861cd83c2907b 0x18429e883d0bf1 0x17ea41ec13d088e 0x52a547c5ff0552)) (q (w 0x1e040cb82c910ba 0x56c2ee8a0302e6 0x181c10485c304b6 0x19454585f9107a) (w 0x4f43ee8601088e 0x1f1411685dc907b 0x8242e1825b02b6 0xe6c1df485d827a)))) (q (q (q (w 0x20f45558108955b 0x67241ec13d09b2 0xf1c4dc4aab82b6 0x6bc0bb860307da) (w 0x180427284e31567 0x2a442ff81390fba 0x111c0c7813d107a 0x17e20c7c13d0c0e)) (q (w 0x2ae62fd8ab78552 0xb242fe88830afd 0x5dc2ee83f1019e 0x63c10485c304b6) (w 0x66441e80c309be 0x1f743008aab02b6 0x20f40828447027a 0x111e42e820e831f))) (q (q (w 0x2a2c12d85dd150e 0x27c04d87370b86 0x1f74300818f0142 0x4f4223418f827a) (w 0x132c23081d0888f 0x83c12381770452 0x96c2ee844701aa 0x4f40c786090b86)) (q (w 0x17fa223c15b0332 0x8240a086071566 0x4e40ad8199088e 0x4f427284e31556) (w 0x17e427288f8888f 0x1c0450a47dd8592 0x1f7430181af107b 0x8240ad840507e2))))) (q (q (q (q (w 0x14f4029818f0c12 0x1f7609e844700c2 0x17740b282471405 0x2a2c3ee85c304b6) (w 0x4f40c78609088e 0x10145418980888f 0x1f7611481c7048e 0x21762ee815f048e)) (q (w 0x169c39b825d0412 0x4f40c78609088e 0x132c22d884a888f 0x181c0f984e309b2) (w 0x63c30482470412 0xc3c468484b827a 0x181426f85fb0bf2 0x8a406181c70bfa))) (q (q (w 0x91c4258171045a 0x111c300818f0c12 0x2abc553484b827a 0x17ec2fe89130bfe) (w 0x72430283a1153e 0x2410486070bee 0x28454e89fb0bf2 0x177412e85a7088e)) (q (w 0x2840f8813d1096 0x23e627282ee9107 0x244c18484590c09 0x14c08480c306ce) (w 0x17f454a82cb11f2 0x2a7c55c85fb0bf2 0x78c0a085ff0746 0x177412e85a71106)))) (q (q (q (w 0x111c30084df1096 0x4f410486070142 0x220e26f881e9097 0x23e60298aa50e71) (w 0x2612541c1570339 0x2a760ab8a95848e 0x18439c82eb0a79 0xbae39b84e500a6)) (q (w 0x1cdc0c78a9d0c11 0x212c2e1825b0bba 0x16ac0cc4a9d827a 0x83c0ab824708c2) (w 0x18042fe8a9d05d6 0x96c2ee8737088e 0x63c304884b0b86 0x1f2c235413d827a))) (q (q (w 0x18434f853a831f 0x17942f1834513f6 0x13640e285f10d96 0x7c4104813d04aa) (w 0x4f446686ca85d7 0x8ba223c2eb03c6 0x13644a847cb82ae 0x25462058a149097)) (q (w 0x56c54ec40507d9 0x254434885ec9557 0x136417c884b0be6 0x9542f485f109ca) (w 0x48c2be853b0216 0x9542f18109023a 0xd1434f4691827a 0x95426c85e50d3f)))))) (q (q (q (q (q (w 0x1a44030853b1097 0x5043e585f10bc6 0x95417581e3088e 0x17b2175c209027a) (w 0x6bc1a283710722 0x6642f285e70afa 0x42429d810b023a 0xe46031815910ae)) (q (w 0x4fc223c06513f5 0x17c41c886918df2 0x55c3e2822c8723 0x136434f86e68f97) (w 0x1843b5852f0a82 0xe443e5806500c6 0xbac104813d04aa 0x82426c80348723))) (q (q (w 0x21b201ac13d04b2 0x46c01a469f90ae 0x16b434f853705f2 0xe44175813d04b2) (w 0xbae1b88aa2806b 0x16b42d885790a6e 0x424085811d0246 0x96426c8391006a)) (q (w 0x2a9429c4035827a 0x27a44bd85388723 0x96426c87cb00c2 0x95412b85c10d1e) (w 0x55c116469f827a 0x173434f889d10db 0x95c01a85c10d1e 0x1f2a01ac13d04aa)))) (q (q (q (w 0x26c34785c10dd6 0x95401a80a1013e 0xd609e825704b2 0x26ec4d188a90ba5) (w 0x1a3c061891502ee 0x15ec2e480d50b8e 0x9542e085cd019e 0x1a7e09e8257006a)) (q (w 0x1a7c0b28a090ba5 0x30c26f85c906e2 0x33c2bd85cd0d1e 0x95c01a82550b82) (w 0x63c234468f827a 0xbe417f8636831f 0xdbc1b8859488d3 0x15f44dd85e68d3f))) (q (q (w 0x35c44ec5eb0bc6 0x35444e48a98186 0x26ec39a489d8186 0x14c43b5852d0df2) (w 0x227606188a9113a 0x17b42f487bf0a75 0x95427284d90be2 0x6b40f181410452)) (q (w 0x6743e2819f035e 0x1a3c104813d0332 0x1efc08280348f7f 0x82426c888c8f7f) (w 0x1a3c08a85b106e2 0xd436580cf0af2 0x1efc446c13d04b2 0x220e1b888828f7f))))) (q (q (q (q (w 0x22363df81571119 0x1b2c09f80650335 0x4f4347816b111a 0xdc4440488d8f7e) (w 0x17942f884d9068a 0x32c2be868f0412 0x10444686f90bce 0x4f412a80350f7e)) (q (w 0x3540ab850a9153 0x4f412c888d1152 0x1efe01a87bf0082 0x136438b8a69071d) (w 0x15e40878558911b 0x1ade36586b69153 0x21e24bdc2fb05d9 0x96c2e1487989b2))) (q (q (w 0x17224d1c6bb0bba 0x14ea1c8c5d30722 0x96c2f185eb154a 0xdc42be43918722) (w 0x2ace1fe843894d3 0x2aee0cb80650295 0x88c13d4abd8332 0x1840318540957f)) (q (w 0x13644354ac180ca 0x29fe17c8a7e9587 0x2b1630082570ba5 0x19454582570dd5) (w 0x97c2e64ac78302 0xde432d4ac98b62 0x18e2565c69f0b12 0x22a41c547cf8f9e)))) (q (q (q (w 0x175412f85b8959b 0x172c12f85ae959f 0x2b4e0b5827a95a3 0xbb256ac4610995) (w 0x203c2ad4ad780aa 0x9ec0b5822c95b3 0x2b7639b823f15b7 0x33c2bd810f10d5)) (q (w 0x156c2e6834715ba 0x2b7656887bf09b2 0x156426c83471599 0x97c0678ad10f7e) (w 0x2b242bc837115ba 0x2b7e56e825f019e 0x2b8612f892d0efd 0x2b841218ad30559))) (q (q (w 0x2b7656f8add0e6e 0x1cdc13c823f0e6d 0x15429c4add95ba 0x14dc12f853895bf) (w 0x2fc3cc80b695c3 0x2b8e0d5827c8f33 0x15ba572c1570331 0x15a42aa85651376)) (q (w 0x2ea573c2790f7e 0xdc450443c98792 0x15fc2fe85f90c02 0x5941118ae709be) (w 0x1efc1084ae78186 0x2bae0d58adc95d3 0x2bac2af813d0f31 0x2b9c0cc819d003a)))))))) (q (q (q (q (q (q (q (w 0x95c03280090206 0x6ac2af413d95ba 0x424013809f0336 0x2b740328257027a) (w 0x67400e8798827b 0x26ec56281650f33 0x424061868f0012 0x27c2bd85cd0b92)) (q (w 0x1a3c37d8add00ca 0x173209ec13d0ab6 0x1bec030853911f2 0x2b9e56e831b006a) (w 0x26c0cc81630e11 0x2bae18d8add0212 0x2bb6117807d0589 0x2b9c04d8ac502ca))) (q (q (w 0x1bec57580610dd6 0x2b740c0831b006a 0x1bac0b98a02806b 0x1f2c56e81810322) (w 0x2b7418d855b006a 0x35c3e54035827a 0x9e2573cadd0dd7 0x2b9c37b8aeb847e)) (q (w 0x35404d810895df 0x2bbe3478aef15e3 0x14c454087310dd1 0x6cc0c8851f076a) (w 0x14443b5827d033e 0x1a3c0c08ac71582 0x2bb2398cadd00c6 0x44c1754a818322)))) (q (q (q (w 0x15fc2fe85f90a7a 0x35404d8a8104fa 0x1a3c57780610e62 0x24aa398cadd09b2) (w 0x157c56e892b8356 0x4f401a82570e62 0x4f63e58adc806b 0x95c2af82410e15)) (q (w 0x1cc601a8add0ab6 0x1a3c04d808f0589 0x18403280350e62 0x90413a4a8195ba) (w 0x2b745408ac70356 0x2a06398868f006a 0x17da576c2ff0685 0x1c240098aeb04ae))) (q (q (w 0x2bc40848ae7013e 0x1cc43478a81019e 0x2b1c3e54035806a 0x8b2347c0cf15ba) (w 0x4f40c8c27b0322 0x2b74067868f0482 0x1cc60b283b48d1f 0x14443798aa50a62)) (q (w 0x1940318ac10ed6 0x66a540cadd00a6 0x2a0409e4ac78356 0x15ec12b857e9503) (w 0x21ae1a3886a95cf 0x170c0868aef89b2 0x2bce01a85cb0b9a 0x17f4435c10f10d5))))) (q (q (q (q (w 0x2b9c57982570bf6 0x2bce347803509b2 0x24521f9c16507e5 0x2bde0b28af58356) (w 0x19122c1c5830b1a 0x2bd257bc61115ee 0x1cd432981650016 0x160e2c18af710d6)) (q (w 0x23da435c0270d41 0x13642c14af588b6 0x2a04347803515ba 0x6ac579458395e6) (w 0x2afc48a4af795ba 0x2c5798a8115ee 0x26ec3064abf95ba 0x14b42c180c30026))) (q (q (w 0x35c55f86f30d1e 0x95c2fe45839502 0x95c2ed468f8b9a 0x95c29e4a818c12) (w 0x35409e4abf8a72 0xd0c540413d8b06 0x1ce417c868f09b2 0x2bce0308abf022e)) (q (w 0x8b412489d315cd 0x2bde34784d902ca 0x2bcc57b88f91589 0x2afc34782f9022e) (w 0x160c06a80350e72 0xd656e813d00c2 0x160c11f80d50321 0xd656e813d006a)))) (q (q (q (w 0x66a09ec39307bd 0xc120c8ca470286 0xf7e16f82bf0862 0x287c01080270335) (w 0x160e0f781eb0863 0x236c39cc2dd0701 0x56c53748f98656 0x2b7616183d4958b)) (q (w 0x22b2579c49d093e 0x2bcc2368327053e 0x2bde20b842e915b 0x65a57cc2a1060d) (w 0xe7a57dc17102ee 0xbc05c4afd889a 0x2c0627d826a95ff 0x133a581c8d50545))) (q (q (w 0x10e247cc4cb11f2 0x12d44834b05879a 0x214e27d8852920f 0x210a583c3fd0995) (w 0xc0c1514b0989f6 0x126416183d89617 0x2c361e882a28933 0x19e2587c2070621)) (q (w 0x1342588c4ed09e6 0x2c22589c8db04a2 0x1efc05d4b098232 0x156c12d89de962b) (w 0xd2429749df84b6 0x81c37d4b178fde 0xd141a385749633 0x2c761a585669637)))))) (q (q (q (q (q (w 0x2c6458fcb1b0c96 0xd1c2fd4b2193be 0x9545908b238abe 0xec615483b09643) (w 0x2c7a591c2551645 0xdc44834b25840e 0x19b2594c593164f 0xd1c3174b2b8596)) (q (w 0xd1c2b74b2d8aca 0x2cc61a38572965f 0x2cce0d5824d04ed 0x4040d587c504ed) (w 0x2c8c59089df164a 0x2c8601e819693bf 0x20f2591c1410edd 0x156241ec16d02f6))) (q (q (w 0x277e12e89df1382 0x1adc592c1250df5 0x2a7c3034b358f7e 0xc416384a1166f) (w 0x28419f81ef027e 0xcbc24f8b369673 0x47459c80bd116e 0x2840f6833f0246)) (q (w 0x215c0d68720966f 0x2fc03e8b390dee 0x7b409f8b37162a 0x268c2fb80a103de) (w 0x2b8a59bc7bf067e 0x2cd459b87bf024a 0x277e4ef8255042a 0x66a36dc1670db5)))) (q (q (q (w 0x13b44f84ae39642 0x1dd6052877493e3 0x7b2590c0fb0f95 0x158c3df80bb116e) (w 0x1894448833f068e 0xaa4146829b1032 0x4c28886e70ed6 0x35c39a80d50a2e)) (q (w 0xd40848141019e 0xaa45114b3589c6 0x2ce617b886e966f 0x2342590cb211669) (w 0x1cc430f48d189be 0x2064312830f11a2 0x95c146860d0636 0x2a1c00985110dce))) (q (q (w 0x30c06b873501aa 0x172c12b85fa8637 0x82c1208278966b 0x2cf627b8af69677) (w 0x139a490c4711241 0x10742734b3f8d8a 0x1b2620e86c89683 0x8d45a1c11504d1)) (q (w 0x26c04f8708968b 0x2d1e15083528e13 0x223a1d0c28f0741 0xcac263488f851a) (w 0x1d562118754898f 0x145258ec3451639 0xa343f145158516 0x2cee0958b3a8fc7))))) (q (q (q (q (w 0x233a384c0a10e11 0x13ac3ec48cf89de 0x250627489408fb3 0x27da27fc4eb09fd) (w 0x129c4394b4982b6 0x224623d889090e7 0x282a4b1c4f712c5 0x13b442f4a0b8966)) (q (w 0x25b6004896c90bf 0x206a4e6c1151399 0x13dc4884b4b89d2 0x2d3e27784be969b) (w 0x237a357c2970d5d 0x12c41f148df89e6 0x2d4e27687ac96a3 0x10a25aac2590311))) (q (q (w 0x954422442989ee 0x2d5e279838e908b 0x1aa2584c2571611 0x13d44794b5984b2) (w 0x1e8623b87a096b7 0xb424aac25512a9 0x1161f583ed008a 0x22e2505c41d1415)) (q (w 0x345124b5d8836 0x2d2e2518b4a944b 0x1aba5afc41b0a25 0x46446f46af853a) (w 0x10a620b842891bf 0x2302422c4ef1089 0x13e45ac48c188f2 0x255627d895496b3)))) (q (q (q (w 0x139a3cfc4fb0f3d 0x13dc44c4b6189ee 0xaa417c8ad696c7 0x1a0e209868295af) (w 0x9e24d9c9df1365 0x15ec3df8b658496 0xe3c08b81130ab6 0x268c4d989df09b2)) (q (w 0x9742d180610a72 0x268a5b3c25b042a 0x9ea342c2150d0a 0x268c3428b698f8a) (w 0x96c10a825d0b46 0x2134157468596ce 0xc1a345c68b0736 0x1c3c5484d85be))) (q (q (w 0x2d9e10882768f17 0x281a342c9b30d09 0x1a12503c1b10366 0x284c21d4b6b85ee) (w 0x281c5b585d516db 0x85412e85a31346 0x172434282f104b6 0x97434289e904b6)) (q (w 0xbc4295425b84b6 0x1a1626c884e8a57 0x27a631e82f90aa5 0x281e29a82f90b09) (w 0x102c4ef89e90d0a 0xbc409381210876 0x1a12295c52b0216 0x5c40cb4b6b93be))))))) (q (q (q (q (q (q (w 0x3c00886f696df 0x2dce0308a1296e3 0x17e45b982f90a79 0x85435b82f10876) (w 0x10ea295c52b04aa 0x22442fe4b738802 0x2dde26c838696eb 0xfc45bcc2d705a1)) (q (w 0x85435b840102b6 0x17f25b9cb73001a 0xf141d74b7b9226 0x17fc27284e3075f) (w 0x4e430083950872 0x11525bec5ff0336 0x1efc1098439092a 0x18125bfc8fb0392))) (q (q (w 0xe8c0b88b7f16fa 0x9540cd81990282 0x2dcc12d82150d6e 0x139453385fe96fb) (w 0x2df42fc80530a56 0xe840a84b7f84aa 0x2a9c0f882af0392 0x9545be8b7f0282)) (q (w 0x29400482150d6e 0x9542fd8b7304b6 0x13642838108954f 0xaa442c8b7393be) (w 0x17fc29589df09c6 0x1bdc02085fb0282 0x96c0cc819b027e 0x85435b8aa71516)))) (q (q (q (w 0x216612a85f904aa 0xc1a553c4e30675 0x5640cc4b47968e 0x1f144b3876e96fb) (w 0x66c0a0819902e2 0x26ca5bfc85904b6 0x22a41c74b818a56 0x277c26c827d0f7e)) (q (w 0x2e0412e88590a56 0x14ac09088ea8a57 0x2dfe42c8b7f0a57 0x2e060e980090291) (w 0xf5c103810104f9 0x65c21c83f90282 0x2dfc12d816d02f6 0xaa43324b8390b2))) (q (q (w 0x40413d4b858c7a 0x2dfc42c8b83170f 0x2e0e07e81ee96ff 0x14ae42c8b7f0a55) (w 0x1eb242cc02103dd 0x1ba23d6c4df09b2 0x1dfc3e2806516a6 0x137c06d825311fa)) (q (w 0x14ac12d825d042a 0x1ba6230845b0462 0x1f1403280630a59 0x23f413e81210efe) (w 0x299c2fd48fd840e 0x50417d85ff14cf 0x1840cb85f90a7a 0x1adc3e2816d00a6))))) (q (q (q (q (w 0x118437488fd0c06 0x95412e821509ca 0x2d8a374c52b04b6 0x15fa47ec9df06e2) (w 0x180c47e8b5384a2 0x9542fe85f90a56 0xbdc26c886491fb 0x17e412a89df0bfa)) (q (w 0x95430188fd0c12 0x50457948658a56 0x23f45c1819a91fb 0x2d8c126877e96c7) (w 0x1ba4432820704fa 0x1ba612d852b04ba 0x66409f81590ded 0x219647d8a8b0336))) (q (q (w 0x47c29e82ff16e5 0x9545b5857f0196 0x2d8e12a86090216 0x4245b5c08908b1) (w 0x5641d186f716c6 0x1184301819902b6 0x79c0f1813f0282 0x259c10a86b710ca)) (q (w 0x96c12a852b0dd2 0x2dfe154897a96c7 0x14c03085f90a7a 0x5042ff8b631707) (w 0x1adc2fd860309ca 0x14ac3748967042a 0x7c25b1c25504b6 0x2a2c5c4c0a50392)))) (q (q (q (w 0x2e0a5c6c19b1717 0x85435b825509ca 0x56c1d184549707 0x78c5b18b830332) (w 0x14ac30188650bf6 0x1adc5c681410bfe 0x96c3748967042a 0x72441a46e984aa)) (q (w 0x2ad4300483596e2 0x17e4029819702b6 0x85435b80610a7a 0x1394533486584aa) (w 0x14c0a085ff04aa 0x17e4030853d05f6 0x85435b860304b6 0x42c43c4a6784aa))) (q (q (w 0x14ac5338864956b 0x2ae45ba85fa90cb 0x21940cd81410bfe 0x277c10a86b70c0a) (w 0x1ba6374825b04aa 0x14dc2d682fb16e5 0x3fc0b681990b72 0x14ac12e812701f6)) (q (w 0x96c103827d12ce 0x81c13e81010dd2 0x1532374c25b0dd2 0xe3c446886588d2) (w 0x117c29b488d89b2 0x23f40f7445f8ab2 0x4fc02086f694cf 0x21c545819b0332)))))) (q (q (q (q (q (w 0x7cc36b85fe9573 0x13640f881ed1522 0x2ae430389df09c6 0x1adc374852b0c06) (w 0x2ae612a825b042a 0x1bda5b1c10f0afd 0x29c0528b710e42 0x85435b825b1572)) (q (w 0x2adc5534ab984aa 0x2a2c0cd81410bfe 0x277c04b80a50bf6 0x95410a86b704b6) (w 0x4240858294954f 0x14ac30189df09b2 0x95455c8aa70bf2 0x17fc1e383b0954f))) (q (q (w 0x139427181390282 0x85435b825b04aa 0x157c08b88788763 0x17ec1d885830f7e) (w 0x1ba4303825b13be 0x14f4545801100c6 0x1adc2fc8aa700c2 0x14ac12a8603042a)) (q (w 0xefc0a883d88763 0xe840e48a968b07 0x14ac0f8858302b6 0x65c12d87650dd2) (w 0x4a43cc19b15c6 0x21e40108aa7814a 0x96c3b2819b15c6 0x3f40b6827490f3)))) (q (q (q (w 0x2ade0cb819b03de 0x14bc28f86d70a2d 0x277c27184d900ca 0x2e240f986e90a56) (w 0x21e4571819b156e 0x1b5a55bc25b0762 0x277c36bc4e309b2 0x141c13d4ab983e6)) (q (w 0x2ae42a4863305f6 0x141e1d889df09b2 0x198c3258b7f0aa1 0x1ba427285070c76) (w 0x2ad413d450780a6 0x184283854d0c6e 0xec429589df02da 0x26d40cb819b10f2))) (q (q (w 0x141e12d8215156e 0x42243cc4e30865 0x2ad603181990082 0x9341258acb16ed) (w 0x2ade1d889df04f6 0x2ae633882f70c75 0x184038817904f5 0xbc431b82f90a9a)) (q (w 0x7cc4ef86d716e3 0xec455b827d1572 0x18ca36bc52b0dd2 0x2adc36b8b7105ee) (w 0x141c0a083b10a56 0xbfc2a1450784b6 0x141c1d8812705ee 0xec4093852b10ca))))) (q (q (q (q (w 0x26cc28346d78a0e 0x202c0a745078dae 0x14ac3bf83b08daf 0x1ba6283825d096e) (w 0x1c7c092812708bd 0xec44ef86e90b7e 0x974283852b0b72 0x117e0b587468763)) (q (w 0x2dda283c12110ed 0x6dc29b452b93be 0xcbc04946e985fe 0x141c07a89ff0f7e) (w 0x16c41b885790242 0x5dc3bf836909a2 0x1ba4295817302ea 0x97412a85a70762))) (q (q (w 0x134612e85b9084a 0xec2374c3cd0939 0x97412a85a70372 0x4fc009425d89a2) (w 0x9542fc44d1949e 0x1c7c0d885428e3f 0x9741d882ff05ee 0xd9e18783668eff)) (q (w 0x1aca432caaf0785 0x21de3bf89df09b2 0x14f24d9c77f10dd 0x6ac2af81ad10ee) (w 0x9741d882550f7e 0x14ae3bf852a90ef 0xdbc2bf89470c11 0x1804295836906e2)))) (w 0x1c7c12a85fb1366 0x295c2550bfa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1315899153751333290100612729889626902225240098),(10,119309226336310),(12,98531623722167382391210056),(26,102816552321087),(34,129758144512204),(59,11677450286),(60,65289816507427531120648328),(136,4722659249284238778385),(153,10847144912192706764806),(154,194621209362531),(155,1747451634491129890),(158,8375371309099063795754),(167,134156727894228),(168,127008761258150),(199,1117027414004564156),(200,1040455770549117063),(234,1427417854162581457445396562946634865632149570),(240,4353697344013394558998),(257,297135834677153679077911314456),(301,12214329403),(302,11677458491),(330,576522880616620064),(342,1139516821147566234),(343,13423403142),(348,6825871803763126665248),(354,55616491349509745386061958),(358,139104597450940),(359,15705145547),(360,13691871370),(365,129207784546474),(373,4722776353868592947217),(389,2028466291749516060052333485178886),(390,8929066404872709161106),(392,106115422945456),(393,8966180598543021744322),(394,16242082003),(395,14228807826),(397,7084391993652456505407),(416,4612235522460495650878),(417,576529477887721504),(426,16644776088),(427,106113610784913),(430,37178527655730861717446670),(435,4501523517975896342554),(442,100067437764751),(443,792729752825897095),(456,70729023455985529799565326),(459,129204361674891),(460,66526628208720),(462,1040432681274515591),(463,16242229475),(464,16242262243),(465,15705358563),(466,132506990485703),(470,35667370430758769427931215),(471,8596714223584733315110),(472,11811676219),(474,129207784259722),(476,1094478076094660755),(477,549504033107746878),(484,74960964809927532383223956),(485,119305602301984),(494,563012083009732682),(495,15906709713),(505,1058470170803527855),(508,132506990485680),(509,1639378441600868428),(532,864753258110713903),(536,7158142941701373878410),(537,4353895520541424082966),(545,36876591452328370553708631),(546,36876591452328371157786674),(547,11745411207),(549,9335147005764091478195),(559,1094504467595583665),(564,16106790929),(581,136355079987412),(588,131957033476281),(606,103366643761291),(611,134706416558269),(616,7158165463547801387146),(638,14351864145614343323654),(639,563012083009683516),(640,14942159955973048975366),(641,3186983),(642,1842027226665910306),(643,139101174431901),(644,846779546028261515),(645,783706608773414958),(646,3318087),(647,1121496924475826326),(648,124804368777350),(649,36876296263881448235851818),(650,121510599155912),(651,1035908187906162790),(652,121504625459232),(653,1089951383434608754),(654,4722915982504236662839),(655,1080944184179867760),(657,111608014168134),(658,414381198463688733),(659,1094504467595583690),(661,864753257774833723),(662,702641815480746012),(663,1116972981198831736),(664,1053922586415644778),(672,657604719695413264),(705,1117024664487215270),(715,106115422896285),(725,139104597016753),(729,6530723898583639613472),(829,864786795631353905),(830,62127709175878),(831,15435964527),(832,121510599205058),(833,544997684231815238),(834,562998336161054749),(835,38688024583651682209234961),(836,35667370426252419142180911),(837,1094503917638443208),(838,1121528814205984976),(839,105565330817087),(840,6863013050368828457018),(841,4722897968104921874491),(842,4722915986902954598462),(843,544971292731129894),(844,15839617219),(845,100615380738099),(846,119311240405195),(847,138548934844507),(848,1058448728514674830),(849,33249260347934903160397866),(850,6309335946452093329458),(851,828762948495417479),(852,38689795484596856347287584),(853,131951865233501),(854,8855139778499468304443),(855,9335142504913780211913),(856,453139857111976738960301637702),(857,576509136183959569),(858,562985691509096496),(859,105565599940671),(860,15704998011),(861,102266795728959),(862,15436030071),(863,16644882551),(864,1058449279075721355),(865,136351656632407),(866,16644489335),(867,136354878374007),(868,3947882487389555646478),(869,102266258858047),(870,576527278596030496),(871,10805518416),(872,8965991420966902775942),(873,12617998475),(874,109962371203209),(875,134156727894237),(876,1062978716085379211),(877,1062978716488294539),(878,16980541611),(879,38690238206454625577926688),(880,1139543212648366288),(881,1139547611231568050),(882,851266649557827642),(883,80273610948694),(884,1121530463808970936),(885,102816082411659),(886,4722659249834732945440),(887,138550948356154),(888,12885958746),(889,80273610948698),(890,1134987379708313724),(891,864771402066083904),(892,837749804301860922),(893,12953518240),(894,4722915986902283313214),(895,139102986444960),(896,1040432131049119914),(897,6604632503404632440891),(898,138555109113975),(899,105565331054656),(900,84122774093878),(901,106115489980576),(902,139101174358176),(903,1116998272918667321),(904,1135007169977966679),(905,1040432131183337622),(906,136351656386614),(907,62128312811537),(908,4612167953619255418909),(909,4722929496602459209788),(910,14315123807345938333762),(912,7158129430351393734795),(913,136351925067834),(914,105560700477504),(915,131954281144384),(916,58639839069356077190865030),(917,1139547611231617208),(918,1139516821147631770),(919,103366643826827),(920,1058470169796796554),(921,78624410157102),(922,102814740168794),(923,105565331505215),(924,121510263660700),(925,1062978718233223343),(926,1117025761380720704),(927,1116998272918937664),(928,133053792837696),(929,1085473625686343855),(930,1139547611231699122),(931,1094504467595583658),(932,9298280537558256320614),(933,1139547611231748312),(934,1121524407836917846),(935,1139543210634641553),(936,16644571265),(937,136351656714294),(938,1121524411997741135),(939,7158183480145401471146),(940,139104395731104),(941,131956831969391),(942,1040432130981970062),(943,1134992872366907451),(944,4722929497701970985022),(945,105564794118208),(946,15503745190),(947,14832328853),(948,15435948118),(949,80273610948686),(950,136354877939814),(951,1117025214578606256),(952,16241320039),(953,16644964481),(954,102816686727315),(955,842274297670213779),(956,132505715417264),(957,131957100232815),(958,1090000867430719627),(960,15772238013),(961,38690238458686994794610744),(962,4611978786491785805853),(963,563014831990071358),(964,36876480528639309231087642),(965,102265051635847),(966,4722659250934043238417),(967,103366643761203),(968,6604483882421530288226),(969,35667554709024130031992854),(970,33249407921889691792883726),(971,136355885326525),(972,30575793745681680264998916001652392071),(973,9039481125597648617532),(974,5030513005691547397458282919985184),(975,616566985867561287265359986720),(976,571996609764109536384279568406),(977,6530723898583773806624),(978,1116976274834137143),(979,36876480744837932821069866),(980,9150422825756194070571),(981,132506990280809),(982,563013729324072989),(983,129207784136843),(984,1085497266260017296),(985,129207784038539),(986,38690090632502035633012768),(987,1139543212648317098),(988,38688024583653332080656413),(989,134705007132828),(990,35667554709024130099240998),(991,12416393279),(992,1139544862318485724),(993,33249260347934903160397838),(994,12685009038),(995,1085497268072218825),(996,6973445756352802979872),(997,102816082509966),(998,35666521691354353029759001),(999,1135040155125456974),(1000,1080959577744744497),(1001,1080943079768596527),(1002,9150449786876590481433),(1003,5571448169104866164774),(1004,563012083009585200),(1005,7084252354570109820987),(1006,76473708734135134313701546),(1007,132505111371936),(1008,9150670557827942711496),(1009,121510196502728),(1010,9298280542513307254996),(1011,36876591452328369479704631),(1012,9187577558973267247304),(1013,4612167954171159003215),(1014,8486326530506415587462),(1015,684627416971264024),(1016,9039481123398356762680),(1017,601702334265841999153923293240),(1018,9150454358654328242328),(1019,1094477526070509718),(1020,356560887527264672317203333134),(1021,1094477526070542490),(1022,106115422830746),(1023,9039481125597648486460),(1024,106115489988765),(1025,85767678812187),(1026,16913006721),(1027,14564253830),(1028,50583440990240),(1029,133605831188693),(1030,47152829718798713500336160),(1031,576511335677034521),(1032,553993337540182041),(1033,1094478076094898330),(1034,131949650640955),(1035,131949650641003),(1036,1094498968359362743),(1037,4722915988552356315198),(1038,563017031550353470),(1039,4501523518525920698394),(1040,4243165518152532975645),(1041,127007620407462),(1042,16980541660),(1043,4464404833902378024992),(1044,4501537040870949789758),(1045,1085497266327126161),(1046,544999334170386520),(1047,100063276326966),(1048,62127709175822),(1049,1121528813870252208),(1050,601696894284350887331099623488),(1051,8523269556600267137170),(1052,8892375597952794116272),(1053,544997684231471129),(1054,9150670531986265079983),(1055,4722915986900672561199),(1056,4722915988552020713534),(1057,38688024583651132520529945),(1058,563014831989858363),(1059,6493974576207536177288),(1060,458091013175300982749267083404),(1061,6862733774409936920593),(1062,130306155282576),(1063,576529477686001693),(1064,4353827965996116664345),(1065,292768064666533913),(1066,693638465322098830),(1067,693638465322098827),(1068,828762947891355783),(1069,576529477887787040),(1070,76473708734137333067546682),(1071,562985691509096473),(1072,1121530463808970968),(1073,114907555790880),(1074,127008760971398),(1075,4722929497701635285054),(1076,73450914385104509913620614),(1077,8670811983991209574535),(1078,103366643802266),(1079,3948067152569081397327),(1080,36574359754197344811425814),(1081,4612095880082298912797),(1082,576511335744413721),(1083,101712409387067),(1084,3800425643785434161174),(1085,114907555790936),(1086,1121530462130856089),(1087,6825871834553210798184),(1088,576511335744413725),(1089,4243161012352271491098),(1090,109413756493959),(1091,4722875450107926011952),(1092,1035929081647349934),(1093,76473745663678468708729019),(1094,1080943081312215072),(1095,116009685147786),(1096,517963990832963654),(1097,101167352135815),(1098,576511335677304857),(1099,9039481125597178724412),(1100,576522880885129295),(1101,68725584363552),(1102,8633778873259084210234),(1103,563017029738184778),(1104,1044962122311205058),(1105,129207784521915),(1106,121504625524816),(1107,1139547611231781084),(1108,783712107270357025),(1109,9335174029561080512725),(1110,9298280542513844240568),(1111,1053942376617959478),(1112,9298276039463033012434),(1113,9187564044322335940742),(1114,1121530462130938039),(1115,116560246309013),(1116,4612194985665601798223),(1117,47833453879321),(1118,4722915982503162921015),(1119,76473745668182069678317762),(1120,576523981403512894),(1121,128655075172406),(1122,126455515504777),(1123,4722897968105995853886),(1124,4501487489728901693519),(1125,1085489020191482032),(1126,12550815898),(1127,562985691509030944),(1128,3948013104425213616154),(1129,4353827965996921970713),(1130,133605831123122),(1131,4722897966455654572094),(1132,4722915986902551748670),(1133,1139532215182966941),(1134,4722915988552020582462),(1135,544971293200973849),(1136,139104597401788),(1137,103366643826845),(1138,132506923434129),(1139,9187573055923462799573),(1140,124806851911818),(1141,106114684551325),(1142,47834259185689),(1143,38690238206454624839532573),(1144,8117414157133615824923),(1145,596758433233332586776451547168),(1146,4722915988552020377655),(1147,134156727500883),(1148,9335115465721481019580),(1149,133603012305043),(1150,75264635363083714307678375),(1151,136905372786896),(1152,1139540462862344379),(1153,4722929497701635416126),(1154,596749969572003696644192960572),(1155,414381199000559645),(1156,4722897970854976249918),(1157,75264192600716640590872729),(1158,9335174018564219273410),(1159,824254399454986286),(1160,4722915986902954401854),(1161,4243215057748501389391),(1162,7158129430352400441490),(1163,4722911481653858361406),(1164,129205234262170),(1165,576522880884645905),(1166,4722897970854976380990),(1167,6825871803763126566944),(1168,4722911481653858123835),(1169,481935193277063238),(1170,9297942706013082640430),(1171,129205569806490),(1172,50583440990233),(1173,106115422871712),(1174,132504104689824),(1175,4722915985253485699134),(1176,616567892008685805612539707424),(1177,1139547061341741273),(1178,9187564043226314244290),(1179,132506923630768),(1180,9335115460773275992221),(1181,517964540790063178),(1182,9335169527061367455956),(1183,1062978719844114637),(1184,563016481593065532),(1185,121509726724252),(1186,9335115446472846041134),(1187,139103993299101),(1188,1094477526137757862),(1189,50583440990237),(1190,8375371313497579864114),(1191,129758144512187),(1192,1139547061341700271),(1193,133605831155925),(1194,616566985867709920896671506464),(1195,1643868843061608482),(1196,101167352135833),(1197,1121502422705299616),(1198,1085494518957547718),(1199,1085473625686147217),(1200,5719040136093387677746),(1201,62128581632032),(1202,1094477525197996179),(1203,1121502422705299632),(1204,1044962122311057582),(1205,8929061901822569136274),(1206,1089998115900416135),(1207,75264524642109967362801817),(1208,9187564044324886380738),(1209,1044962122311344322),(1210,1121515617918664857),(1211,1121502421899804825),(1212,9298280542513911234761),(1213,4169459600052776476686),(1214,139103993299146),(1215,1121523865061171353),(1216,139103993299131),(1217,8929070911221921112234),(1218,1089974476467519658),(1219,842273746773524627),(1220,6604483882421463040082),(1221,129205234262194),(1222,1094503914685292727),(1223,75264229494205337832972438),(1224,56524034381554891686461486),(1225,576509136184287257),(1226,517963990832963606),(1227,9150620958851165175870),(1228,87970997714971),(1229,8966176093294126612654),(1230,38690238458685345191649342),(1231,9150368735829206351897),(1232,1094503917571063974),(1233,105565600006207),(1234,941364485729820833),(1235,4501523518525920698442),(1236,9335174027911947329752),(1237,5571448169104933314610),(1238,4722875450107657576496),(1239,138554908754137),(1240,9298280542513307263160),(1242,1089973376754573478),(1243,106115490054301),(1244,8375353294700285845542),(1245,3948013102774872154138),(1246,576522880884670481),(1247,562999987106488352),(1248,95663484682265),(1249,846779546028163211),(1250,576511335207215121),(1251,819741454247182390),(1252,6309281903255759478798),(1253,576508586428203033),(1254,68725382848541),(1255,6715191372307962970144),(1256,9150404751430072582169),(1257,576510785451458589),(1258,1058448728716075162),(1259,563016479981961241),(1260,873790147065430154),(1261,1094503917571096746),(1262,1058448728715903115),(1264,837769594638655542),(1265,38689795484596856615723040),(1266,50033685176349),(1267,4722884457306845069371),(1268,138548129792081),(1269,563010982424281168),(1270,1085463728873414798),(1271,1058449279075868826),(1272,562985691509022737),(1273,1094503917571219669),(1274,72846377854976078946623630),(1275,132502896590990),(1276,14564352146),(1277,11745411214),(1278,1085463728604979342),(1279,8117414157133615882380),(1280,106115221553297),(1281,103366643761299),(1282,132506990543037),(1283,85771571306524),(1284,4501487489728901668890),(1285,486447590205251631),(1286,6161707950666083065870),(1287,8375371309098996416554),(1288,36876296263881447094837295),(1289,130303940485262),(1290,1117025214578606255),(1291,453136230334535913870138818642),(1292,114912589840528),(1293,38688024583653881769361433),(1294,6899906535768877908119),(1295,873796744135131270),(1296,8966135548799832473746),(1297,35667554925223303646330918),(1298,8929066404873044705419),(1299,1040432681274695830),(1300,132506721845419),(1301,8523413684433464967302),(1302,83568924041249),(1303,15772434634),(1304,1040450824424702118),(1305,79172421206097),(1306,130306960687260),(1307,1139544860371943580),(1308,38689795484595757036986400),(1309,571996608583549468905430679600),(1310,35667370430758767548620847),(1311,132504104689848),(1312,35667554925223303713710118),(1313,33248374904215516744040465),(1314,36876185380734129878220847),(1315,127008760782983),(1316,873801694353686703),(1317,100615448510550),(1318,6161707950666083065898),(1319,873799495061913738),(1320,84122774093914),(1321,5276264235128024588326),(1322,139102986543292),(1323,56524034363536096271450254),(1324,1121528814205796553),(1325,1139547611231699156),(1326,139104597409979),(1327,139104597401787),(1328,9335174031210683580598),(1329,4612217505313207074875),(1330,68725382955040),(1331,75264635363083714307678358),(1332,837755298839748666),(1333,864759853837975584),(1334,62128313196576),(1335,132506923581610),(1336,12214788186),(1337,38690238409132553607299127),(1338,1099011915513610422),(1339,102266795933759),(1340,58639802166859630602739846),(1341,96768768688267),(1342,102816149790859),(1343,414374600655503377),(1344,1135012671428460607),(1345,102816082608270),(1346,824256600088977543),(1347,864793943195304000),(1348,1135043461848514738),(1349,864787345521631296),(1350,12685009031),(1351,1035933472713662528),(1352,8523260545001891299391),(1353,3800470679781707866150),(1354,1139543759182545066),(1355,873794544776372362),(1356,1085474174569595026),(1357,96218744406158),(1358,139103993348266),(1359,105561237168192),(1360,864754356481318976),(1361,576511335140163601),(1362,3948013102774872055822),(1363,873798943158386822),(1364,7084126235638601351185),(1365,139103993348271),(1366,1094503917638443174),(1368,127008760971407),(1369,1139543212648366256),(1370,792729752423284875),(1373,8486322025807343861903),(1374,1035927981665935530),(1375,864791193677455376),(1376,96217066496016),(1377,409875948830457885),(1378,132506923581615),(1379,106114617491598),(1380,100067235807295),(1381,16912711773),(1382,52594029222004884759052334),(1383,1080963977804906559),(1384,100067235774527),(1385,106115489947808),(1386,1139547611231781052),(1387,4058747614811778310161),(1388,55011733179175370830037024),(1389,869298094726185114),(1390,131957033582809),(1391,6715263404610951700495),(1392,819750799357239312),(1393,96768768655499),(1394,102816149790862),(1395,864791194482761756),(1396,136351858475071),(1397,106115422945440),(1398,4722929494951580663825),(1399,3357699269219483623449),(1400,842261101517365390),(1401,1121530463741853880),(1402,133602609111123),(1403,4722875446807511826479),(1404,117112015749264),(1405,15906234534),(1406,134705611301043),(1407,65289410570967669760229521),(1408,292768064398032928),(1409,8966135545502237212850),(1410,1121528814205984944),(1411,1139544862318485692),(1412,35737819283481),(1413,8892285521561663324305),(1414,9187528014428355788994),(1415,1121502422638190768),(1416,16913465473),(1417,9335151509361906958493),(1418,7969714099905612644415),(1419,74959009283906837427200087),(1420,136902151168160),(1421,136349643120727),(1422,10201538649),(1423,16644243545),(1424,56523739179593322934091839),(1425,74962293209700666021634215),(1426,12953518233),(1427,50033282474013),(1428,9150287688078612643899),(1429,9298212923638247186507),(1430,10201276494),(1431,1053925882802675799),(1432,1089954680358510679),(1433,139101174431919),(1434,105565330784319),(1435,292188609947429303471884066854),(1436,4169446102449443758159),(1437,1121502422637977753),(1438,508963937866612783),(1439,9150404786069051392062),(1440,4722915986902551609391),(1441,4722659250934311682077),(1442,4722659250934244573213),(1443,977396031527518352),(1444,132506923163790),(1445,563016481593212990),(1446,549504033309188158),(1447,4612235521359776063548),(1448,4058765635258407272490),(1449,1139516271525101596),(1450,4058576456583313965070),(1451,66526359715872),(1452,508942495779250208),(1453,596758433233301061579059953696),(1454,563012083009781839),(1455,4501487493027436552234),(1456,549504033309442110),(1457,864776894657339417),(1458,106115221422237),(1459,9150454358654328373400),(1460,869291496851112078),(1461,1094498966211616915),(1462,1085481871218172046),(1463,130303940485286),(1468,14027415690),(1469,58032682556558299552669760),(1470,96768768458891),(1472,8929260061856313491623),(1474,1135033558256771143),(1475,106115489988751),(1476,133602945056915),(1477,73449327915567977048694848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c1658a0f10c9 0x97412d814109ca 0x17e40a982550c02 0x29c03183970eba) (w 0x5043b28a27149e 0x9542fe852b0bfe 0x6ac43b825d04b6 0x84a12dc25d0762)) (q (w 0x1174326452b8f7e 0xe84432471f8c92 0x96c0d786028eff 0x6ac12a83b104ba) (w 0x133212ac3b104ba 0xb1c019425b8fe2 0xec60dc8b0e84bb 0x10e243bc0810455))) (q (q (w 0x119439c49b387ce 0xdcc4a047398876 0x2abe20584ce93bf 0x2ade205818f0599) (w 0x7b255cc1710451 0xd2443c49919322 0x2dc617d87d8961f 0x11225b9c1ab0621)) (q (w 0x5943ab4b75872a 0xa3c14588a296ef 0x2dfe1b984fe9147 0x258a5c1c36f09fd) (w 0x136448d4b8d86f2 0x2e3e122822c9237 0x89a5c8c1c70451 0x9c0f6422781a2)))) (q (q (q (w 0xe2a5c9c1c71292 0x63c2654b95963e 0x1f760af87dc972f 0x21623c8c7910451) (w 0xaf425048598046 0x71c2364b99857e 0x2e7608786849737 0x2e5a5cfc17315c5)) (q (w 0x5dc1f64ba182ee 0x2e960a081ea9747 0x2bd61b18af5097d 0xe2a002c2a90009) (w 0x26bc2504ba7868a 0xd42ae4ba9893a 0x29c3f74bab84aa 0x10542b24bad814a))) (q (q (w 0x2ec60ab8a02975f 0x19725d9c2550435 0x16925dac421083a 0x1b225dbc07704aa) (w 0xe5450546c984aa 0x2eee1e689689773 0x2ef612681b904ed 0x12725dfc9130bd1)) (q (w 0x10741f04bc188c2 0x7825e1c4b302aa 0x12cc10d41e18132 0x95412f85c08437) (w 0x1e262578788978b 0x1ef25e3c2430451 0x2f2612f84810276 0x2b8a5e5c2430995))))) (q (q (q (q (w 0x26525e6c0130296 0xb325e7c099068e 0x6e45de8439092a 0x17aa5e8c40b049a) (w 0x19825e9c4af0956 0x11f40ee4bd58902 0x125421c4bd78386 0x2f6e27984e697b3)) (q (w 0x2f76089810f0a65 0x1ef612a847d0f79 0x9ea531c25514c5 0x95410c4bdf824e) (w 0x2a760af8a9c97c3 0x13425f1c153030d 0xc3c3f34be5814a 0x11f424186488fcf))) (q (q (w 0xb04035803097cf 0xf401b817e80d7 0x1f4c33d8602806f 0x108c20e86348cf7) (w 0x2fa600681cc8fa7 0x65a5f5c1b104f5 0x2fbe1148bed83c6 0xa3c146829b1161)) (q (w 0x95401a85e29163 0x29f43ba84d097e3 0x2fd65718a4e97e7 0x9ea5fbc06113d9) (w 0x107c1764bf9836e 0x12d41b242ed8552 0x2fee0a08afa86cb 0x2ff60be817700e1)))) (q (q (q (w 0x18fa5ffcb450b0d 0x5ec3ab4c01895a 0x30161b7863e9807 0x160a603c4411369) (w 0x5c0994c098282 0x4dc28181870312 0x2f9c1cd8642802f 0xe6c32441338902)) (q (w 0x4de32586bf08e2 0x1d1a281c4a70c7d 0x59c0cc4c0b82b6 0x303e1e28af6981b) (w 0x99a581c1c11605 0x136c25f4487890e 0x1efc4ac4487890e 0x30460ca8b2092b3))) (q (q (w 0x99a609c2550f39 0x8dc2778c1584aa 0x30660b88b04982f 0x12a460dc25509cd) (w 0xfd43cd8a74983b 0x99a3cdc7470736 0xdbc5a74c1f89de 0xe6c22a863f08b6)) (q (w 0x308611b84a90ed2 0x308e3a689730941 0x191a610cc210bf5 0x18fc20a836f0f3e) (w 0x95460a870f0c5e 0x30962fd823709de 0x191c2a286a517ed 0x95431784150236)))))) (q (q (q (q (q (w 0x19240e182370952 0x19146108769184a 0x18ba610c5fb0b96 0x30866108c258836) (w 0x309e22c88d5062d 0x172c12a851d0c85 0x30842fd84ef0952 0x32c084451d8bca)) (q (w 0x27b43234c298136 0xb2c1f183dd02a6 0x309c1c9839b0c8a 0x15142c380611852) (w 0x46c08a856707bb 0x95460f810b0232 0x18fc31782370952 0x30ae4b18646983f))) (q (q (w 0x8dc12a8c2d8f3e 0x4541ee4c2f86de 0x159c617810b0236 0x18bc60f870f03ee) (w 0x12a42e5851d0c7e 0xf762f28c210bf6 0x172c5f388450bf5 0x179461083dd0bca)) (q (w 0x147620a862e87bb 0xdbc3b4879f0c8e 0x307e11b82550c7e 0x307632184811839) (w 0x65a610c12b11d5 0x13fc3234c318272 0x30860d58c209867 0x1a9612a86a50331)))) (q (q (q (w 0x7cc0ed816d1861 0x1912618c27b04fa 0x30d631787470836 0x2d5a61bc1ab07b9) (w 0x2bb261cc64b163e 0x13ac2734aed89d6 0x12a44018be09877 0x5ec61a876e987b)) (q (w 0x4944bb827b02da 0x1d3261ac51d0c8e 0x191421c82110832 0x5b40ad81710e86) (w 0x4040cc8c3f8c8e 0x2af2620cc350a3a 0x844621c17b160a 0x9ec13e8647187e))) (q (q (w 0xf7428e8c351882 0x8e408086a4986b 0x70c25481210b0e 0x138412a8c30987f) (w 0x30fc2f286490386 0x172c2f28c350c92 0x2bd2618cc3707ba 0x13b4254863f1006)) (q (w 0x30d62c3823906f2 0xbe461c4c3f8242 0x30fc4758c349873 0xf761ee8c370bca) (w 0x179425482551039 0x172c61883dd17ce 0x30c622683bc87bb 0x30de4ba88e70545))))) (q (q (q (q (w 0x30fe41983010606 0x13bc12a8c1f0f39 0x159a3cec5fb046e 0x6d43524c1f9436) (w 0x12a408d854500c2 0x191c2fd82370382 0x17941ee879d0a3a 0x18fc617862e8d4b)) (q (w 0x211436284810c86 0x1a942f285fb0b96 0x18461481cc8d4b 0x46c2c385670a8a) (w 0x17ec1ee81150232 0xd02352c6a50216 0x30e42a243418952 0x30be125870a8f3b))) (q (q (w 0x1a963528c398242 0x8e41ee81c11879 0xf7635285e50b0e 0x16ca352c7470c89) (w 0xfe446d4c3d89f6 0x302a620c40b099e 0x104c3228643080a 0x184462086470822)) (q (w 0x1f2612a87c89817 0x25d2622c19f09f6 0x127c56a84cd05c2 0x9ac0f9870f08c2) (w 0x954308819f188a 0x13ec1ee864d0bca 0xb0421e4c458bf6 0x12d431f4c47858e)))) (q (q (q (w 0x312e27a87b49893 0x954626c4fb04d1 0x120461f8642989f 0x31462e586110d8a) (w 0x1a4a47bc46111ed 0x13e41354c5384aa 0x304e11a8c1289f3 0x306a62ac4fb1689)) (q (w 0x315e32484af17ce 0x191262cc4190c85 0x316e1fe8c25984a 0x302a62bcc570b95) (w 0x316c3234c0b84a2 0x192262dc4cf082a 0x17942e581c3188a 0x118412884cc988b))) (q (q (w 0x9546058b3f18bb 0x70c32483dd0c9a 0x3114605c5e50b96 0x311631f85e5096a) (w 0xf743268c5d0d89 0x9546228c1e98bb 0x31162fd85cb0bca 0x1b9c128808f01dd)) (q (w 0x54c0cc806500c6 0x95410c82170186 0x193431f84b5023a 0xf742fd8c450b66) (w 0x179412a8c1f0bca 0x15122d9c5fb0b96 0x302a60fc11b035a 0x16cc60f863f096a))))))) (q (q (q (q (q (q (w 0x85c2f285fb09f6 0x12d412a819902a6 0x46c2a280610c7e 0x17ec27d85b3183e) (w 0x317427345b38bca 0x12d42fd84fb04aa 0x8c462d863f0bca 0xf74326862f0b66)) (q (w 0x19343178c5b18ae 0x16cc11884fb07ba 0x1e8a2d9c5fb0bca 0x307e27d8c0b84aa) (w 0x133a622c4af1835 0x9543c44a139426 0x315e23084cc8f13 0x17ec08a84fb1825))) (q (q (w 0x316e0bd88a69827 0x192462ec1c317c1 0x172c6098c5b18bf 0x161c11a83dd0c9a) (w 0x18fc25a85b31006 0x317a630c5fb0bca 0x12d46098c6118ae 0x161c11a863f1006)) (q (w 0x19342e585e50b66 0x279a2d9c5fb07ba 0x46c1354c5f8832 0x2d343234c6189f6) (w 0x31842a281b518c7 0x23643224c65833e 0x9541fc83fd18cf 0x319463185e5096a)))) (q (q (q (w 0x12d412a861111b6 0x161a631c4fb0bca 0x1b143878c631826 0x16cc2fd83dd0c9a) (w 0x304e2f2863f0c5e 0x2f9c2b3834f0e55 0x318427381f303ee 0x191c20a81ad0a8a)) (q (w 0x13ec30888db035e 0x9540cf8bff033e 0x2ffe27d863f096a 0xf4c3bc89a907f1) (w 0x18401788469353 0x46c08c85450ace 0x26a432389630216 0x26a61b4861111b6))) (q (q (w 0x2c9c32481c111ed 0x12d412a87890432 0x26a42c38803046a 0x18bc31f8c1317fe) (w 0x172c2f285fb0b66 0x18fa2d9c3dd0c9a 0x12cc60d48f793a6 0x28cc1c649a98c8a)) (q (w 0x23de47b85869467 0x18fc20a84b516c1 0x191c36282550c5e 0x4943ce4bff8366) (w 0x93413d8bdf0216 0x19342d98bff0c5e 0x284a3cec5e507ba 0x6ac126827b0202))))) (q (q (q (q (w 0x284e1ee864d0b66 0x9ec5ef810b1465 0x191c27b824d0356 0x1e74509836917a2) (w 0xf761ee864d0b66 0x85a2d9c1a5119d 0xae20ecc18703b2 0xc9c41c479d84aa)) (q (w 0x191c3a686e90942 0x76241cc6430c22 0xb2c5e141d984aa 0x28ce211862e9427) (w 0x1b142738bc38b5e 0x13bc25483dd04aa 0x2ffe32685e50bf6 0x1932609c4ef1839))) (q (q (w 0x1a321a0c2550682 0x12844ba83ff0602 0xeac30886470e9a 0x13bc25484be983b) (w 0x29d422d8c05046e 0x2f0c1a08be70266 0x762277c5cb0c9a 0x832602c2370952)) (q (w 0x10f416f8303186e 0x191c3a68545160a 0x67c0d281a31072 0x13bc3228155180a) (w 0x304c1d5834117ce 0x17943088bff1786 0x19341ee85af0b96 0xb8415143418bf6)))) (q (q (q (w 0x76a277c43b0ef2 0x95410b4bff84aa 0x139a609c1c3180b 0x12a45d94c3797ce) (w 0x318e3ec864498c3 0x9409080290211 0x5441e18803055e 0x139a012c0c30736)) (q (w 0x16bc12a8c659466 0x17942548c6987ba 0x1b14635c64d09da 0x31be0dc88ea98db) (w 0x200c1b784ff0c8e 0x4844014c718c7e 0x23ac1ba810898e7 0xc5c401808506eb))) (q (q (w 0x94099845911aa 0x30c2e584810c86 0x31cc6388644810b 0x200c041837491d7) (w 0x17940128085039a 0x172c24086430682 0xda44e240258186 0x191c078854505fe)) (q (w 0x159c0dc8175036e 0x9ec13c85870416 0x9447582310472 0xd042f280c318e6) (w 0x31ac636864d09da 0x8640e08c34804b 0x95409085870472 0x1e6c32240858952)))))) (q (q (q (q (q (w 0x16bc630815302aa 0x120432184ed0952 0xbfc63143758b96 0x6dc32387470a8a) (w 0x67c0dc816b02ee 0x2141ba823104f6 0x31ac2408643004a 0x19341ee85cb0bca)) (q (w 0x9545a040258682 0x191c20b8a62810b 0x31cc401837598de 0x1e6e324878917ce) (w 0x8e42c3812106e9 0x17940128be70f36 0x19341ee85af0b96 0x13ec60d40258682))) (q (q (w 0xdd621084810683 0x17942e585fb1892 0x2f0a3cdc3dd0b5e 0x31a42f248eb87ba) (w 0x1b1462484fb138b 0xa8a531c5e50bf6 0x2c143bc831d0812 0x67c0d2864710c2)) (q (w 0x4cc322815503b2 0x18440e0874508ae 0x4cc53041d988c2 0x291432241338b96) (w 0x95460d81d90266 0x13ec47586430b96 0x17941ee85af004a 0x7665f38c648267)))) (q (q (q (w 0x172c2f282550266 0x4ce27d83dd0b5e 0x1924475c39b14c1 0x4cc25984af0c8a) (w 0x17943cd864314c6 0x1912099c5fb004a 0x53c1c9839b1416 0x2b5462b83f506f6)) (q (w 0x7643cdc64308c2 0x8c427d825506ea 0x298c62482350b0e 0x172c2f285fb0266) (w 0x4ce01283dd0b5e 0x27120ecc8230f8d 0xdd632584f30d8a 0x93456a83f51415))) (q (q (w 0x202c4864a638726 0x192a405c29f0542 0x1084240825517b6 0x30d604581cc921b) (w 0x191a631c74508a6 0x9544868bd116c2 0x120409980250bca 0xf742d785cb0842)) (q (w 0x31a660d85e4921b 0x318a635c4650999 0x23ac230864514c6 0x941ee85af0bca) (w 0x243432183750266 0x191c27b89c487bb 0x4cc012837517a2 0x941ee8be6804b))))) (q (q (q (q (w 0x962f28c490b96 0x13ba099c3fd0875 0xe6c5624375864a 0x139c28e87690c8e) (w 0x179412a84a909f6 0x12a427d825518ce 0x66a1eec62f0bca 0x243603084ef835a)) (q (w 0x121c0a0811b0a8a 0x18fc1b783dd0d7e 0x179411b84fb04aa 0xd921eec0250c96) (w 0x17437349c58596 0x2584531c10910ae 0x4dc54481c10392 0x179432684a904aa))) (q (q (w 0x2d7a4b0c0250142 0x318e0e48a890726 0xb2c1b280c314c6 0x15144b0864502aa) (w 0x2114243810b0236 0xdbc46f85670142 0x16bc519862f0c7e 0x13ec012825507ba)) (q (w 0x179432682370952 0xdbc4a043dd8c96 0x179411b86490c7e 0xf76325864d07ba) (w 0xfc2243c39b10c9 0x25c24b0c16b02ee 0x25c621d843d081a 0x25c4585c3011615)))) (q (q (q (w 0x8dc27d879c98cf 0x218a3cec5e50c9a 0x233c0cf890509f6 0x12a427d863f06de) (w 0x24162f2864d046e 0x2dc0dd832918cd 0x334373802d017e 0x82405088fb14c6)) (q (w 0x46c2c385670a8a 0x241408581150232 0x241601283dd0c22 0x23ec2688ac116f9) (w 0x233c0f9819f0352 0x13ec12a861104ce 0x241432385e5046e 0x16ba5bec64d004a))) (q (q (w 0x19342f28b7d0b66 0x13422d9c9050c8e 0x1c0c5314905819a 0x82405088fb03da) (w 0x46408d85670a8a 0x12a412a85b30216 0xf742f2864d046e 0x8dc61e45b3804a)) (q (w 0x20e2381c5e50c9a 0x28641f84a6398be 0x10045fb843b07f2 0x30f63818b7d82b6) (w 0x1914381879d14c5 0x13ec12a8425187a 0x16cc32483dd0bca 0x233c3264a638b5e)))))))) (q (q (q (q (q (q (q (w 0x225c47e4c3d8bca 0x1e7461e819f17ea 0x13ec308863f06de 0xf742f2864d046e) (w 0x16bc2d98649004a 0x2b8c218489794c6 0x10c60a08a2703d6 0x17ea47ec9e70c85)) (q (w 0x10844f347038e06 0x954381879d1072 0x19241ee85e509f6 0x28e42fd88970b66) (w 0x1794326823709f6 0x212381c5fb112e 0x2414084479d8ee2 0x20e605080611852))) (q (q (w 0x13ec12a8c1d11f9 0x9410486490bca 0x1dc46118642912f 0x225c32283a1010a) (w 0x179425484fb0c22 0x266244bc0250412 0x9540c5821900a6 0x8dc25481a511fb)) (q (w 0x20e42d78bc3112e 0x7b40f781c10272 0x159c2a282090142 0x45408c811b0b0e) (w 0xf742d987030216 0x942f286110c9a 0x206c32443dd8bf6 0x6bc21889508b67)))) (q (q (q (w 0x7cc60f47038c22 0xfe447c481b8bca 0x20f4482c43b112f 0x206c01286110816) (w 0x266438180249333 0x1c0e32383dd0bf6 0x125458987b90b0d 0x6bc205843907f2)) (q (w 0x179412a861103e6 0x1dc427347b989f6 0x298e0d786469333 0x114c4a981c9062d) (w 0x2f0e23084550e56 0x179425982551332 0x10c432184190746 0x30763228611004a))) (q (q (w 0x30725bec1af16f9 0x1c0c3dc8b7d14c6 0xf742fd84fb0c8e 0x13ec60585e48e07) (w 0x302e23886488f73 0x307632586bf17b5 0x194432813709cd 0x12d460e81410336)) (q (w 0x954317863f082a 0x206c01284fb0bca 0x2a1404e86e6983b 0x5b4265844d03e2) (w 0x2dbc2c183a10426 0x940a08ae3032e 0x13ec12a8996983f 0x10444cbc5e50966))))) (q (q (q (q (w 0x308c40d8c1e9847 0xf742fd8c1d0c8a 0x206e2d78703084a 0x179460ecc490681) (w 0x12bc1a04c1f8d7e 0x30241cd81370c92 0x16bc2f2851d183e 0x1c5a09bc425004a)) (q (w 0x6b42a2826b0912 0x1844218819f1352 0x192c27d85e504aa 0x308c01286450822) (w 0x17ec40d81370c8a 0xb4209bc5af0e06 0x229c0b982d90db6 0x10140ad83f115aa))) (q (q (w 0x5043d181968913 0x56c1f68489073e 0x179412a81f3080a 0x31a240dc02509f6) (w 0x2f0228ec51d09f6 0x14724d4c72b15ba 0x26a43248771095e 0x147632184250bca)) (q (w 0x2f0462b82c311b5 0x206c28e4add8e56 0x307e46d83808a3b 0x14740a084891369) (w 0x2fb2244c0251036 0x147623087450dba 0x147440dc9e70c91 0x10440f980250f46)))) (q (q (q (w 0xe8c2f2825509f6 0x2ac228ec6450c86 0x2dbc0b68ad50742 0x5043dc819b032e) (w 0x147601281f30a3a 0x109412a89a91035 0x1ee632184110bca 0x6b419f87170a89)) (q (w 0xa415749e78e56 0x279c1d081510786 0x1ee40a08a270862 0x4dc24486450a3a) (w 0x9430885af0e06 0x4de1ee85fb09f6 0x54627d87c90bc9 0x179412a8c4917b5))) (q (q (w 0x192c09b86430842 0x236c40644898d7e 0xc0c3e3451d8c22 0xfe40b688f88e07) (w 0x184422f87470266 0x13ec63247b987fa 0x1ee43248471095e 0x192c2f282550912)) (q (w 0x12262fd83dd026e 0x30720a8c1a502a1 0x191c2f284170d7e 0x1ee624481370bf6) (w 0x160c3a3813917c5 0x179412a839b080a 0x203632381a5082e 0x1ee440689210c91)))))) (q (q (q (q (q (w 0x9542448647082e 0xf742fd84fb0bca 0x18ba244c64b026e 0x255c1fd47b980aa) (w 0x248620e8996901b 0xb541fd49578c8a 0x62216aca0b07c6 0x31040dd85450f72)) (q (w 0x1bb411882350b0e 0x107427d82550c22 0x10f21fdc5e502aa 0x27124cbc3cf0606) (w 0x132431f880306d2 0x94431782a308ca 0x102c21d88f90602 0x16cc4cb85e50c22))) (q (q (w 0xfec0cf81a30a8a 0x12cc32584fb04aa 0x255c2f28645083a 0x107412a801687f7) (w 0x7fc135401782aa 0x8cc0d28255002e 0x191c27d83ab1472 0x179401281d70c96)) (q (w 0x255c1fd86410b3e 0xf742fd84890c8a 0x1f2456a4017826e 0x206c1fe84fb0bca) (w 0x190c27d85e504aa 0x23e412888f683ff 0x67c09983f905e2 0x13ec30883fd03fe)))) (q (q (q (w 0xb320ffc6430842 0x8c44cc83fb88c2 0x12cc21082550dda 0xae45e144898bca) (w 0x1e7401285e504aa 0xb5215cc5e50966 0xfec2948649072a 0xae411882330a0a)) (q (w 0x12cc0aa84890342 0x10840ff86450746 0x17942cf86410c86 0x68621284b709f6) (w 0x5cc0ffc519099d 0xff43708ab305e2 0x8ce0d083cd09f6 0x1bb40cf840b1609))) (q (q (w 0xe9445042b98bca 0x1e6c1d083bd0816 0xae411882350b0e 0x6841d583cd0466) (w 0x68627d85e50c22 0x5c0d081510c8d 0x8ce1ee81370bf6 0x190c2028ad51035)) (q (w 0x105c27d85e504aa 0x247a15cc1a10c8e 0x69427d85e504aa 0xb541e584a085ab) (w 0x133c1b4851d07a2 0x179411982b9080a 0x68432381a509f6 0x4dc2fd83dd002e))))) (q (q (q (q (w 0xae612a881a8467 0xae4230880b029d 0x105c30886430746 0x69462742b98c8e) (w 0x95452683be85ab 0x191c0d284170bca 0x29344da43cb8342 0xf2c1e88b13092a)) (q (w 0x105c01282550c22 0x1e6c0d08647034a 0x28ea1e5c5e50756 0xf2c1fa81870272) (w 0x8d42c3879b0742 0x54415c83ab05aa 0x694119864502aa 0x5c0d08647082e))) (q (q (w 0x13ec2f28255026e 0x13ba00bc3dd0bf6 0x42406686e7027e 0x4de05080611852) (w 0x133c46d81bb07f1 0x686308815187fa 0x190c119c3c715ed 0xc4c0c742b98c96)) (q (w 0xae420289470996 0x68432381a505ee 0x16bc12884fb0c22 0xae63178025026e) (w 0x24e216ac9210b5d 0xac400c43cb8e06 0xf2c28688db0c8e 0x4d41fa8521099e)))) (q (q (q (w 0x139c1f183e108e2 0xb5416583ab0c22 0xae432284b302aa 0x13ec2f282550c96) (w 0x4dc2d7842304a2 0x46c2a2863f0c5e 0x4542c381190ace 0x2d8200cc0250216)) (q (w 0x179412a86430ee2 0x1844012820915ba 0xd3c25042b18c8e 0x251a15cc20907a2) (w 0xac415c82d591b6 0x108c01286110342 0xfd421441a18c5e 0x228426783c50e9a))) (q (q (w 0x1e9c32182b911b6 0x19141d081550596 0x82456e86490342 0x108c31f8019096a) (w 0x18bc12881370b5e 0x46c2c385670a8a 0x5c08581150232 0x17ec01285e50c22)) (q (w 0x8dc630401787ba 0x4de1fa8a128033 0x5a0d0c05516a9 0x9345fc42b186ae) (w 0x106c31c4357802e 0x129c32943e18cd2 0x29ac30443fb894a 0xd14551863a8853))))))) (q (q (q (q (q (q (w 0x2b2c40284898716 0x1416404860489df 0x19d2286c4a30cad 0x219a28cc47508f6) (w 0x42c277451d8846 0x19e41b7865889df 0x167e4f4838e8a53 0x2e3a2d9c1a30f69)) (q (w 0x216c2fe464182ae 0x2c09f8bf48f37 0x13be08e84ee8f3b 0x151a3e4cacb0715) (w 0x15441a2810b1136 0x213a277c4ef0aa6 0x48c2774803868a 0x20260b8822c89df))) (q (q (w 0x129c57a480b82f6 0x19841ce851a9037 0xb6a48fc47f08f6 0x101c1f849218736) (w 0x120c23d85d6880f 0x1436253850c9273 0x1a224abc23d0b09 0xe6c33649998552)) (q (w 0x279e20f841b0cca 0x108c33681650b7d 0x58c2964a0b8836 0x28ee3e580769473) (w 0x113e227845114e9 0x139c228c4231475 0x95c24181010b0a 0x18cc3cf86369477)))) (q (q (q (w 0x1dc526c421082e 0x95c24184e70f96 0x139c0808451047a 0x42c402848304ae) (w 0x2932228c8051476 0x2a8c3184a3b8846 0x127a526c10b0a8e 0x48c5264a6b92ea)) (q (w 0x13bc4028451094e 0x1622228c0fb023a 0x14e2526c69f06f2 0x48c57ac5c91546) (w 0x20140858a4d08a2 0x5cc5824451823a 0x19943398af782f6 0x282c20f8415045a))) (q (q (w 0x2d56565838c9417 0x42c228812313d2 0x1da228c11d100a 0x1a9c51c4b61907e) (w 0x71c4664a398eee 0x19843cf866e96df 0x28e423d8b609787 0x8f411685850b22)) (q (w 0x153a51cc8050462 0x11ec32b8bc315da 0x1dc51d84e708fe 0x42c0808a4d0f96) (w 0x3ec5b78a39100a 0x14da51cc1230412 0x29343e585ad1546 0x28e412c81010246))))) (q (q (q (q (w 0x28e6402810b01f6 0x128c07d8b6f0cad 0x196a51cca39094e 0x2bb633b8a4d895a) (w 0x139c5b0c2590b7d 0x40431e87cb1416 0x2dbc33b847b100a 0x4742288a3901f6)) (q (w 0x2dbc33b8a4d09de 0x4742288a3901f6 0x129c2fe445189de 0x42c554853c89df) (w 0x4742bf8379100a 0x114622881230c12 0x12241c583450aa1 0x106c20886368913))) (q (q (w 0x164c50386cc9417 0x19e44f486cc9473 0x29362448a3906f2 0x1532554c2c70061) (w 0x11a6234854305ee 0xc46188816b0ff9 0x18ca286c50d15d9 0x2f0e2118aed8842)) (q (w 0x772228c12508a1 0xcac5cd4bed83f2 0x118c194849e97eb 0x3cc03e809303a2) (w 0x174260ec22d02de 0x2bb2611c48308fe 0x1752576c4e7107e 0x108c1dd4c3d8906)))) (q (q (q (w 0x150c2418c49894e 0x313e29e85390a8e 0x114407d82451839 0x317e17c8630983b) (w 0x31a61c5838f06de 0x15a42ad842314e5 0x1dc6348347165a 0xd4a539c077189e)) (q (w 0x127c24e83250586 0x15dc0d18b08989f 0x29cc30485db0aa6 0x3a4116815700ee) (w 0x2014085820d183a 0x1cda074c45101f6 0x40407d80e90f96 0x55c0d6819881d3))) (q (q (w 0x2c2653685d494e7 0x156a074c11f01d1 0x157a4e8c7a513a2 0x15da3d2c7a50faa) (w 0x1e943e6853318d2 0x1f544e785da8fab 0x2afa3eac6c30382 0x42c3ea8a8118d2)) (q (w 0x3a42288b1f100a 0x1e7c2b840e9823e 0x139c20f84150ada 0x15dc2af84a7047a) (w 0xd1c59685690aaa 0x2014085838b0fab 0x1cda4e7c4511596 0x40409889cf14e6)))))) (q (q (q (q (q (w 0x2b624e7c0e908a2 0x201408589cf0906 0x2e5407484511596 0x114408580e91596) (w 0x57c53740e9900a 0x2b663e984e6939f 0x5043504c1d80ee 0x107c59780770ada)) (q (w 0x15a427388d70846 0x15dc2518b2d0202 0x201422883471662 0x1282636c0e9038e) (w 0x6ec4194c71879a 0x12841938b9a98e7 0x151a63ac3cd0dd2 0x299444d838f05f2))) (q (q (w 0x2014085811f18ef 0x47c2cf4c7998da 0x20140858c6d18f2 0x157c12c855898db) (w 0xd1c634853698f3 0x964634853c98f7 0x1822634c34718f6 0x190463c8c6916c2)) (q (w 0x42c63680fb023e 0x1412320c451100a 0x19dc085865706de 0x11ec59881c708f6) (w 0x114407481c70c82 0xd1c63c87d48a0b 0x27342c846418716 0x11ec3a08b310cee)))) (q (q (q (w 0x3ec56587cb0c82 0x114408585050202 0x3a607481c7100a 0x201408f8c770b3d) (w 0x42c3e4810b163e 0x11440748b1f100a 0x315c51a8ad481d3 0x12b425886688a0b)) (q (w 0x133a320c4e70b3f 0x102646d82a30812 0x8b23e1c4210f85 0xff433547d59392) (w 0x242433a49c98ce2 0x2ae61238ab8946b 0x18e24c1c1711305 0x24625b0c6350956))) (q (q (w 0x6944434c69848e 0x20261238808910f 0x1f4c20b83fd0c6d 0x11a41c74c6d8846) (w 0x31ee48485fc98ef 0xb7421d84690719 0xda4195816b0702 0x91c26784cb045a)) (q (w 0x1084475863298fb 0x18d263fc4230fa6 0x31f2640c6310962 0x68c0d04c7d9012) (w 0x11440858c7c8343 0x31f609180fb023a 0x5ac233889712e1 0x91c404822d059a))))) (q (q (q (q (w 0x320e19f8388912f 0x13dc2fb88970c05 0x31f422880fb09f6 0x32161238aae98fb) (w 0x122624483711471 0x19642e685b30a8d 0x18da51cc0770912 0x14e2643c423082e)) (q (w 0x28e2644c55103f2 0x12242fe4a398ea2 0x47409187511472 0x242251ccc7d0216) (w 0x15429e4c8b88f6 0x20245cb4c8d8bf2 0x91c647c22b038e 0x28e422880fb1923))) (q (q (w 0x23042984a3998fa 0x2232460c51b0a2e 0x4c00e80bd067e 0xe0404a8299112e) (w 0x133c265815d0656 0x1ddc1238809045a 0x202639b87bf03de 0x223628582590ded)) (q (w 0x16b42dd89130b69 0x20246484c7d8b62 0x47407d80ff0246 0x42c2288a390e6e) (w 0x1ec197809488a3 0x154c1b785469013 0x324e19788b69473 0xfe421d82dd060d)))) (q (q (q (w 0x163c11e8672992b 0x1dc33d826a992f 0x326e25186489933 0x151417c811d11ed) (w 0x23de228810b0c5e 0x17ea1aec35d09cd 0x114622888f709f6 0xcac21d83010701)) (q (w 0x6ec166840b190a 0x1146091845091ef 0x32762d782590bf5 0x327e0e3839b1511) (w 0x176a650c1f30941 0x8f43cf4ca3917a 0x17cc2be85ed0bd2 0x108c43385e6994b))) (q (q (w 0x17042f185f30906 0x32a621188bc994f 0x4742be89d30bcd 0x42c2f1853b05f2) (w 0x68c5a2858493a7 0x32ae2118543023a 0x139c25a81110b11 0x151a088c4830346)) (q (w 0x2edc24181110d26 0x15ec0d18b448223 0x2edc08e81110a72 0x1adc00b89d31956) (w 0x28f2088c451176e 0x13ec0884a3d8552 0x16141bc8a3a8223 0x1a2a51dc4230c7a))))))))) (q (q (q (q (q (q (q (q (w 0xe4c4cc4cad932e 0x4460918110995f 0x17743b18c530bf9 0x11843f386049963) (w 0x2b5c2ff4cb388b6 0xdc46598c8310c2 0xbe408e857f0de2 0x1d4427b86030bf2)) (q (w 0x32c426984d7100a 0x5c5db810b0a7a 0x4442ee85c30e0e 0x274a088c12308a2) (w 0x53410146f188a2 0x9a4135818b0476 0x8f44f18ca4829b 0x80e2be85f306f2))) (q (q (w 0x53a11dc1230de1 0x118456e834d051e 0x24bc2c846f18e56 0x1cac19f871693a7) (w 0x32960918caa9907 0x1642557c251155d 0x320c4e94cab88f6 0x274e4f182350a6a)) (q (w 0x274e4e98b450b1d 0x8d429a8a430b09 0x3145f046ed8dda 0x68c29a8547046a) (w 0x7b409c81c10dda 0x42c08e80ff03de 0x44411d8209194a 0x320e2288bb70d6e)))) (q (q (q (w 0x151c0d180550299 0x162432785a10c62 0x2a464184b5023a 0x329424281d70216) (w 0x2edc35b81110476 0x196a11dc12308a2 0xd144f2464f8952 0x329635c84e69907)) (q (w 0x4742c289e50c61 0x179a658c63b068a 0x42c08e81230912 0x14d464185469967) (w 0x2d142c94c838aa2 0x320c17c86cf196b 0x8ec6598cb1023a 0x48c22886b7002e))) (q (q (w 0x47424485468d9f 0x1b3c0d181230216 0x8ec2288017176e 0xbac29e423b89f6) (w 0x48c2fc857f0bfa 0xbae11d810b023a 0xfc409983f91431 0x554300448987fa)) (q (w 0x62c0a9819f0912 0x14f409c8055031a 0x3fc09185f903de 0x1d4427b82090c06) (w 0x177417584d7100a 0x1adc5db81110476 0x1cbc288411188a2 0x62e0e38b93184e))))) (q (q (q (q (w 0x2ae211dc4830775 0xa241de42eb9306 0x6ec0994451851e 0x260e0af89848d9f) (w 0xb40364ab991d6 0xee40ae816b0026 0x1844122804f045a 0x1cac1a685049907)) (q (w 0xd3c34589ae9963 0x1a2e1e686e90942 0x161451d823d0c79 0x2e4c2888c269477) (w 0x12ac32b4cb3838e 0x8b22cfc59f0ca6 0x32e61238cb782ba 0x226a65dc04f01e1))) (q (q (w 0x1aa464b4cbd868a 0x202c4a74c9784ce 0x2dc19488b6929f 0x5bc07548b7817e) (w 0x32da65fc245045a 0x1b043684cb7848a 0x7445b4cc18456 0x28e051889303de)) (q (w 0x224e1fc8a190875 0x2bfa45bc1bb126d 0x27fc1be88db12ea 0x28660278251011e) (w 0x128265dc2511975 0x330e4ba82a307a6 0x28bc5108a2b1181 0xa2400780110516)))) (q (q (q (w 0x2306147800b051a 0xb1c44481e9017d 0x127c23382a30572 0x331610489750942) (w 0x2956128837d14a9 0x29546628add1369 0x26d256ec20904a2 0x128424f88b308c6)) (q (w 0x331e1048c67069a 0x19aa327c4b50c9d 0x10144454cc98f52 0x23ac3f488ab053a) (w 0x19cc337866708c2 0x332e123898c9117 0xe3247bcc4111ed 0xa3c022435d86ba))) (q (q (w 0x333e1fa8886999b 0x3346202825115a9 0x309a669c33f1329 0x139a04ec1ed013a) (w 0xe746634cd58ea2 0x2e6c24f4cc78412 0x336616883f099af 0x142a66dc313099d)) (q (w 0x1ddc06780d70146 0x2a943c085b699bb 0xf401f8537045a 0x14c42c888d00b2) (w 0x16b42d88cdd0212 0x1efc39b80a10eee 0xeea01ec077176e 0x337e2118cdd84b2)))))) (q (q (q (q (q (w 0x13ec670c11511dd 0x1b04528810899c7 0x33842c44ce5819e 0x12943298ce519cf) (w 0x14c12c84fb19be 0x25cc4b74ce98cb6 0x179c5388ce899d7 0x4ec34b4ce98c62)) (q (w 0x13ec53884e699db 0xf4318842304b2 0x291c6604cef8222 0xe6c30a80cf19ca) (w 0x33c4477858899e3 0x46c17c82ed0ca2 0x23be32d825909f6 0x33c672805d1981))) (q (q (w 0x151c6738ce58c2a 0x1434252865311de 0x13ec31f85e70cb6 0x33a43188cef04b2) (w 0x18c2477c111007a 0x22f2673c6c519be 0x27c3b54ce984b2 0x2bc406786c10212)) (q (w 0x161408a8a3a99df 0x108c3e985e319de 0x35c1684a3b84b2 0x28ec12c823a99e3) (w 0x33c6414cf380a6 0x33d667085869907 0x13ec1dd8be71906 0x33cc31780550a8a)))) (q (q (q (w 0x320e0298a3b04b2 0x13ec64188bd0c99 0x320e0298a3b04b2 0x8b4084815d0e11) (w 0x33842bd4cf3819e 0x320c2ed84fb19e6 0x1702641c05304b2 0x28ec6418017117a)) (q (w 0x44401e825909f6 0x27342c24c8380a6 0x18f431d8cef068a 0x338621187d30c5e) (w 0xeea679c25909cd 0x1b1466e4cf799c2 0x33ee0298ce119f3 0x33ec67ec83f0bc5))) (q (q (w 0x96427d8c830d8a 0x1bd2641c111007a 0x33c3608109013e 0xbc447246c195e2) (w 0x258c1c6833f1116 0x18f433684fb0716 0x222e2ca81151596 0x4544458ba70cf1)) (q (w 0x154c3608acb0b2a 0x17cc336863d00aa 0x129c25684b10c9a 0xf427d80531906) (w 0x3372641c8ef0222 0x33c3ea4cfb894e 0x33ec2418cf519ff 0x330267ac25909f6))))) (q (q (q (q (w 0x34060678109013e 0x1f4a67aca3b19e9 0x8b40a9818902be 0x33d612c8cf5020a) (w 0x33fa681c42319f5 0x532682c5c90846 0x2a4682857b022a 0x173c242825909f6)) (q (w 0x5362e484230b32 0x5322ccc1050fa9 0x338467d414d99ea 0x291c43445cf8d8a) (w 0x1e0c31c47d58736 0x18ec1a281f90faa 0x18bc30685c90c66 0x13ec21184210fa6))) (q (q (w 0x8ac11684e70d8a 0x53436285cf020a 0xf412c84fb094e 0x53664188ef0222) (w 0x108c27d84b119d1 0x222c4f4835c8b9f 0x165408a8ca3095a 0x120c12c84fb0d82)) (q (w 0x18f42e7866d0846 0x9642cc864d0bb6 0x18f21aec63d0846 0x22042ca459999be) (w 0x19922e7c4fb1596 0x1743ea89e905da 0x1b04660822b045a 0x19b445885cf019e)))) (q (q (q (w 0xd142cc84b10a1a 0x120c31e835d0cf2 0xf40a6864d0bb6 0x53664188ef0222) (w 0x17cc24184a719f9 0x23bc0a680170b82 0x44401e825909f6 0xd7608a8b00829b)) (q (w 0xfd420588870ca9 0x166621184fb15aa 0x2ff44ba83df0935 0x1b062308ad5081e) (w 0xed23c1c59f19bd 0x19441cf813b17c6 0x35c55c842304b2 0x4240b48a5090d3))) (q (q (w 0x1b043c18869045a 0x151c30a8a7100a6 0x7044d5478380aa 0x1624067822b0212) (w 0x19640fc8b01022a 0xf412c8a710f06 0x1e0e02986310222 0x166666f85990b3d)) (q (w 0x262a434c40515a9 0x31a20e8caf103a2 0x166443481d1020a 0x33fc2c441d194e2) (w 0x19640fc8b01022a 0x108c2e6878303a2 0x44401e82590c62 0x45408d853483a3))))))) (q (q (q (q (q (q (w 0xa6c3608c990b33 0x33c658850503e6 0x96427d82cd1016 0x2b542308111007a) (w 0x1414082880a8a0b 0x1f4c320450595aa 0x57c360c25909f6 0x744282898517ce)) (q (w 0xd723c1c111007a 0x231c335858d03f2 0x1f4c12c84fb019e 0x23be3e98cf29117) (w 0x23bc2588bed0cd5 0x13ec0298109012e 0x7040a9818904b2 0x1f4c445822b045a))) (q (q (w 0x1134470488b84b2 0x8a411680d7076a 0x183466d863291df 0x262e211842118da) (w 0x33bc0fc835d0b09 0x57c47749ab8c76 0x1e0c362888b14a3 0x222e088803d03a2)) (q (w 0x132c26683e70dad 0x12b41ae85909573 0x33c51a81f919ba 0x146a1aec25909f6) (w 0xd74084809f1212 0x13ec57889ab0846 0x1b044c2816904b2 0x31b40c4435d8d8a)))) (q (q (q (w 0x54c1ae8053172e 0x9643c1888b130a 0xd760e88111007a 0x14142eb89391211) (w 0x172c0e8825909f6 0xf41ae85c90846 0x108c46346c18222 0x245c2eb47838b92)) (q (w 0x17643c185d314a2 0x172421186c10d8a 0x96427d81d106ba 0x17b20e8c111007a) (w 0x13ec1fa83fd110e 0x24242f7435d8846 0x96427d8ca510d2 0x108c2f385c10906))) (q (q (w 0x178c2118ca48d83 0xd761ae85e28f07 0xdf42f48caf0089 0x108c1ae84cf0626) (w 0x178c12c84fb1182 0x17ba1aec5c10906 0x1e0c66f835d095a 0x7e458081150afa)) (q (w 0x178c2f386c10be2 0x74400b85c10906 0xf412c84fb029a 0x1b4c48f414d8222) (w 0x4a0e8c2090eee 0x1844321839d0da6 0x1ddc0c5877103a2 0x31d431941d18412))))) (q (q (q (q (w 0xd762118421190e 0x1b0605185110769 0xd76286835d09cd 0x744050818b03da) (w 0x96427d82090eee 0x3540a280128317 0x2a24115872f0746 0x1b4e0e388b10fee)) (q (w 0x192a3c1c7d319b9 0x1e0c443c5191816 0x1b4e05086d30a1a 0x96448c810519ed) (w 0x221c369898d0a1a 0x62e0c586d3131a 0x14140e8859f09cd 0x1f4c0c5825909f6))) (q (q (w 0x1442369c111007a 0x309c445c3a3028a 0x8ac397891981aa 0x1e0a397c1c70fee) (w 0x284397891f8b3e 0x284369872f110e 0x1b02369c111007a 0x1ddc06780d7044a)) (q (w 0x31a4360c0a103da 0x44401e818b0412 0x62c36987dd0da6 0x80a0c5c111007a) (w 0x96427d857d022a 0xdc47f81be8407 0x2441bf82e105ba 0x3ac078810910ae)))) (q (q (q (w 0x23ec37c804d019a 0xdfe104839d0142 0x80c1bf847b0bdd 0xf466f847f0bd2) (w 0x1ae42f180170222 0x139a1bfc14d0316 0x13ec1bf86d38e46 0x44401e842304b2)) (q (w 0x5340c585e30d72 0x1bc63788cb086ff 0x329423d87dd8bde 0xdfc4d5c6d30412) (w 0x5c12c84fb0d72 0x5340c585e30846 0x4221bfc111007a 0x23ec37c80cd0f66))) (q (q (w 0x80c2f7839b073a 0x147423f847b0bd2 0x28412c84fb0412 0x1b4c2f385f30bc6) (w 0x96427d85f3094e 0x80e2f184230bce 0x82466f84ad0fb9 0x337c2f1451d8bce)) (q (w 0x251c3b380b6946b 0x7bc06686f9003a 0x29a44404be38142 0x179c27d8be30afa) (w 0x220452981089103 0x9640f788fb0272 0x22062f184230142 0xe4c22682a90d61)))))) (q (q (q (q (q (w 0x295418980450bd2 0x10142be84cb099e 0x22040f98b01022a 0xd1451a84ad0bde) (w 0x28412c851d0be2 0x17842f184230bce 0x8243ee451d8406 0x80c28e872308f6)) (q (w 0x5340c5801706fe 0x20aa0a6c111007a 0xc64002418b87fe 0x10f417883030546) (w 0x235a002c491078a 0x191c31b86550906 0x96427d85d50cce 0xa3c5dd4203834a))) (q (q (w 0x31442a24319987e 0x308a1bfc48317ce 0x172c29c89390632 0x67c101878306fe) (w 0x12c433642038346 0x80c18cc3fb0cb6 0x167c61b85d48407 0x183447b85428a3b)) (q (w 0x187c47b854a8d63 0x2eec3d386428fbb 0x20ae31f86490596 0x20ac49c859f15b1) (w 0x54c28e86b10fba 0x14144c283a10b3e 0x67c12c84fb0406 0xf43e981a3034a)))) (q (q (q (w 0xdfc27342038222 0x80c2e085ed0d72 0x6940cf825909f6 0xf43e9814d0346) (w 0x13ec59f42038222 0x147636287828a0b 0x205c33346b18632 0x185447b85468f07)) (q (w 0x205c25887dc902f 0x205e45785cc8fbb 0x1ac428e87dd0f05 0xf40d181a5033e) (w 0x80c3628ca50222 0x53412c84fb0fa6 0x2662101c111007a 0x22f4323451d8906))) (q (q (w 0x96427d8c870baa 0xf9c45046b1834a 0xf345828997045a 0x18342a18633020a) (w 0x1f7621184211476 0x10041168cf107e1 0xf34656482b82be 0xdfc49c8c230a72)) (q (w 0x1ac40d1819f19ba 0x172c1bf83ba9103 0x96435887dd1102 0x1952358c1a3033e) (w 0x20aa440c673094e 0x22be2a3882b8316 0x22bc253882b0aa5 0x6940cf86b11102))))) (q (q (q (q (w 0x220427346b18346 0x96427d8c871057 0x112457c6c5034a 0x1c6a4ccc39b0802) (w 0x299422e826384c6 0xd140c589990c72 0x18ec2a1863306de 0x108c210862f0c7a)) (q (w 0x67c45781a309f6 0x96467385050e37 0x162408a884e8a0b 0x19642a38ce5068a) (w 0x28d627d865b0c7e 0x309a4ccc18b1331 0x8ac21c83e701aa 0x12440e083c50452))) (q (q (w 0xd144cc866519da 0x176c2a9867903f2 0x143451a84a70c9a 0x1ac436288af0a0a) (w 0x5340d1819f09f6 0x14161018111007a 0x3372358c8691305 0x1740844a35990e)) (q (w 0x29443374a3b813e 0x1b1432a8a35095a 0x3332358c1a50d62 0x294626788f905ba) (w 0x2acc09983fd057e 0xf428286b114a7 0x80c0a6819f0222 0xff415f88f88a0b)))) (q (q (q (w 0x17cc15fcab30266 0x178c2f3837f1a06 0x14142e085e10bda 0x68c0d2819f0406) (w 0x80e088803d029a 0x235a1bfc1d109cd 0x199c397866f08f6 0x141632a86370c8e)) (q (w 0x14144c6892f0cdd 0x321c2f686471102 0x2840d2825909f6 0x216406781088d63) (w 0x7bc63a81490146 0x2206050820903da 0x24be28c859f0775 0x1934325899d0c91))) (q (q (w 0x1cbc440892f0c7e 0x211a440c0a109f6 0x5240518859003a 0x21661048cc703de) (w 0x178429d86b90da6 0x96427d87d31102 0x1ac405081a3033e 0x44401e814d0406)) (q (w 0x13ec3ee837e9103 0xdfe4c6850d04b2 0x11741a282630715 0x18f431c863b06de) (w 0x13ec211862f0c62 0x96427d84e704c7 0xdfc443898d0a1a 0xdfe0cf81a3131a)))))))) (q (q (q (q (q (q (w 0x330c24f832f0175 0x1b4c3eec20912ea 0x17cc0c58423094e 0x178429d85e30bce) (w 0x284358888106fe 0x68c0cf825909f6 0x80c088803d029a 0x1416050850486ff)) (q (w 0x14144c68c8b0cdd 0x321c2f686470caa 0x1512282c1a504b2 0x1462358c61111ee) (w 0x1cbc358891f03a2 0x74605081a3033e 0x74400b86b91355 0xdfc28282590fa6))) (q (q (w 0x13ec01e814d0406 0xdfc2828a530222 0x44401e84fb0406 0x9920a6c14d033e) (w 0x9142c441d183f2 0x964101c4a719c6 0x2d0c2ca437f807a 0x28d41bf8505848a)) (q (w 0xf4118825909f6 0x1466433864c86ff 0x321c1bf81a51055 0xdfe01e825909f6) (w 0x1e7c08a82450b09 0x1084318863306de 0x139c11882590846 0x18f2358c25909f6)))) (q (q (q (w 0x96427d86b1107e 0x9145a185888d63 0x1412369c23109f6 0x80c282c23109f6) (w 0x80e01e82590d62 0x2122358c6b10079 0x127c06b885700b2 0x319c3c0846305a2)) (q (w 0x1cbe0c5897502f2 0x129c1fd86150a8e 0x12c4397866c8f3f 0x1e7c32d862d0aa6) (w 0x67c0d186b10a1a 0x80e01e837f0406 0xdfe2e681f90cb1 0x1ac62e481f90c75))) (q (q (w 0x1cbe2538ce30b11 0x193433c83450b9d 0xdfc13245cf8e5e 0x173a397c4fb094e) (w 0x9644578a35048a 0x18ec1a289cc8b9f 0x9923cfc62f0b0a 0x96427d84230d62)) (q (w 0x8c412c84fb09ce 0x1cbe118872e9057 0x1cbc2ed81d10cf1 0x8c412c84fb1056) (w 0x1c6e38d87d28e5f 0x96427d8ce709ce 0xd1400286509057 0xdfc2a389990316))))) (q (q (q (q (w 0x18fc2d086130cb2 0x128c1fd88b10c62 0x20ac26e850d094e 0x160cf81a309f6) (w 0xfee32d871b19b9 0xe6411780cf1595 0xc0c15188d507ce 0xf1421c843d05e2)) (q (w 0x199467684910382 0x12c433689990316 0x7e41a283fb0a1a 0x196c31686790aa6) (w 0x68c002864d0bb6 0x80c2e7872f033e 0x534088803d09f6 0x1d1c27f85d2800b))) (q (q (w 0x24e42418c230baa 0x13fc35286428407 0x191c2e58be70902 0x8c40bd816d0406) (w 0x1c44326420386de 0x190c24085ca8607 0x2bdc36243999846 0x29c418182030732)) (q (w 0x5a002c14d000a 0x96427d8005194e 0x258a002c111007a 0x964626420386e2) (w 0xe4c28e85e887cf 0x12b42f78a6111d6 0x108c2f385c10d72 0x108c12c84fb09ce)))) (q (q (q (w 0xfec0e885f087f7 0x1704118825909f6 0x29a44a541d18bc6 0x45443143fb8afa) (w 0x5ec2be8a690876 0x6942f684fb04a2 0x5c2f381d1033e 0x534088803d048e)) (q (w 0x120c2e041d1800a 0x140e88247002e 0x215c28f4005829a 0x71c1ae41d18fa2) (w 0x13ec10480a103da 0x14088803d04b2 0x1b4c624879e86bb 0x141612282590a0a))) (q (q (w 0x191c33881151005 0x69427d858f0ce6 0x1f4c64f82628b43 0x1fdc1db8a888b9f) (w 0x173c1dd850d038e 0x16840bd84390ede 0x67c0508259048a 0x44401e835d0a0a)) (q (w 0x5341238005029a 0x108c67d85e686bb 0x4541f345058bc6 0x17841188add0afa) (w 0x44401e85050be6 0xf9e0a6800506ba 0x17b429d874f0fb9 0xf9c0cf81a50346)))))) (q (q (q (q (q (w 0x14142f980a10bc2 0xd74088803d000a 0x179c12883fa87cf 0x17cc1f385f1068a) (w 0xf41ae80170a0a 0x19821aec14d0222 0xf9e3b8864308f6 0x9a21fdccab0b0d)) (q (w 0x6940e8426984b2 0x9141fd811504d2 0x42401183e718ea 0x7bc0f681c70442) (w 0x8c427d82090eee 0x35c00942218142 0x1fdc466814501aa 0x1afc44381c71162))) (q (q (w 0x91c01e80a10442 0xd74002814d0222 0x9a606688568443 0x45408d857d0a76) (w 0x1be457b85ed13c6 0x17a42f788fb073a 0x1c8c23f847b0412 0xd7411080a1002e)) (q (w 0x13ec0a68231000a 0x16088803d04b2 0x5361a680910175 0x255408d88b70a85) (w 0x18f4319836f079a 0x10843e98c870c62 0x13ec27382218846 0x193c088803d04b2)))) (q (q (q (w 0x4542c2435d800a 0x168627d82648a0b 0x265c58145cf846e 0x150c1cd8bff0316) (w 0x67c0d18263030a 0x18f435886330b9e 0x1f4c643860d0b92 0x61612c84230842)) (q (w 0x1122352c64f19f1 0x139a369c1c3061e 0x61435247118c9e 0x44401e800506ba) (w 0x1a9622d87e686bb 0x18c42e486390996 0x13742118c7f18da 0x1cbe66e803c8e37))) (q (q (w 0x21a432b479f8222 0x1e7c25a84af0d72 0x5c088803d0e36 0x1c6e1ae8005042a) (w 0x1ac426583450fe1 0x13ec2118c6d0c76 0xda412d479f99ba 0x96e1a284fb1132)) (q (w 0x151c12d81510ca9 0x2c0408a811b0b12 0x54630a863104b2 0x67c0d282bf0ca9) (w 0x19641bf815104b7 0x1e7c25a86b90c2a 0x44401e835d0e36 0xafe0028215002e))))) (q (q (q (q (w 0x1f4c643868b0c65 0x1c4410484230842 0x44401e825909f6 0x22da1aec2bf000a) (w 0x54c42b83b5076e 0x70410c82170186 0x7cc2a181ef03da 0x2844df85cf0236)) (q (w 0x7045444219846e 0x98c0c1839b042e 0x18cc1a282370432 0x321c318863b0c7a) (w 0x96421184210fa6 0x193c27381838c9e 0xf412c84fb06ba 0x1410a80170222))) (q (q (w 0xbdc1194217857e 0x1a3415c88f88433 0x132c4c5818f04c7 0x1f4c643860d0c66) (w 0x63e211842118da 0x1bc432b435d99ba 0x8241ae84b5095e 0xda420284ce86bb)) (q (w 0x23121bfc3451132 0x24cc26780bf0626 0x7bc1bf865507fa 0x18c427d815103e6) (w 0x96c32b86590c2a 0x12d425786b90c2a 0x2840c7835d19ba 0x44401e82bf042e)))) (w 0x5460028215002e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,864786796234940474),(10,119309226336310),(11,12886425686),(12,562985691508981786),(18,12483739734),(26,102816552321087),(27,1062952877964779659),(30,864786796705423406),(34,129758144512204),(53,114908562792582),(59,11677450286),(60,65289816507427531120648328),(66,4722915986902551584815),(78,8966135534505979953305),(81,6789226065828324253831),(116,9298023807094420152407),(136,105564794527897),(153,1139543212648169648),(154,194621209362531),(155,8744238626131537256495),(158,8375371309099063795754),(166,75263491412736369298186390),(167,134156727894228),(168,7084396496702193713217),(193,5111781293693707946454288911786031),(194,623996739915794094171554799663),(197,1085496716571312273),(200,1040455770549117063),(208,4058639516323945988113),(232,39880369394150290624946184198254239793),(234,1427417854162581457445396562946634865632149570),(236,1085497268072161446),(240,35666521677843004056191001),(255,9335115454171776155680),(257,508956790973792285),(268,38690090848697359345778735),(269,3947882487940049616922),(272,9298280470484087169071),(275,6936818042713054355603),(281,38690090848697359412887599),(285,4501500997777259741239),(298,516155),(302,128103306305670),(305,5132066196709925272057932192080025),(308,707149264204210315),(330,576522880616620064),(342,1139516821147566234),(343,13423403142),(344,837757502158413910),(348,1121523314298642585),(354,55616491349509745386061958),(358,139104597450940),(359,15705145547),(360,13691871370),(362,1139539911764361373),(365,129207784546474),(373,9335142502711602667702),(374,463918595744325646),(385,138550679928951),(389,2028466291749516060052333485178886),(390,8929066404872709161106),(392,106115422945434),(393,8966180598543021744322),(394,16242082003),(395,14228807826),(396,16913350779),(397,7084391993652456505407),(416,549504033107746875),(417,576529477887721504),(426,16644776088),(427,1139512971044724822),(434,414381198463688730),(435,4501523517975896342554),(442,8892326058356624605360),(443,792729752825897095),(456,70729023455985529799565326),(459,129204361674891),(460,15436529783),(462,1040432681274515591),(463,16242229475),(464,16242262243),(465,15705358563),(466,132506990485703),(470,35667370430758769427931215),(471,8596714223584733315110),(472,1121528811319943351),(474,129207784259722),(476,1094478076094660755),(477,549504033107746878),(484,74960964809927532383223956),(485,626470506366937841476809498769),(494,138551351525462),(495,15906709713),(496,133056611369071),(499,16242229367),(505,1058470170803527855),(508,132506990485680),(509,133051376918556),(515,129206375235754),(516,76473450376141908490027165),(532,1135012665119735840),(536,8523269561548874842287),(537,4353895520541424082966),(545,36876591452328370553708631),(546,36876591452328371157786674),(547,11745411207),(549,9335147005764091478195),(551,1094503916228755635),(552,15571148995),(559,1094504467595583665),(564,16107307089),(579,1094503917570801798),(580,9335137998011658223760),(581,136355079987412),(588,131957033476281),(606,103366643761291),(611,134706416558269),(616,7158165463547801387146),(631,105561505882176),(636,4169256928722756698144),(638,14351864145614343323654),(639,563012083009683516),(640,14942159955973048975366),(641,8389615702),(642,85767141990433),(643,139101174431901),(644,846779546028261515),(645,783706608773414958),(646,16913416315),(647,1121496924475826326),(648,124804368777350),(649,36876296263881448235851818),(650,121510599155912),(651,1035908187906162790),(652,76167049533689742928560190),(653,1089951383434608754),(654,33249260510082084012220463),(655,1080944184179867760),(657,111608014168134),(658,414381198463688733),(659,1094504467595583690),(660,138555109081181),(661,136352328261695),(662,702641815480746012),(663,1116972981198831736),(664,1053922586415644778),(672,657604719695413264),(705,1117024664487215270),(715,106115422896285),(716,85771571175457),(719,16242262139),(720,292768064666533936),(725,139104597016753),(729,316949222461456675905573486609),(800,73148645739437192012062782),(807,16912441403),(829,8855301942176215605295),(830,62127709175878),(831,15435964527),(832,121510599205058),(833,544997684231815238),(834,562998336161054749),(835,38688024583651682209234961),(836,35667370426252419142180911),(837,76171514199767063679402137),(838,1121528814205984976),(839,105565330817087),(840,6863013050368828457018),(841,4722897968104921874491),(842,4722915986902954598462),(843,544971292731129894),(844,15839617219),(845,100615380738099),(846,119311240405195),(847,138548934844507),(848,1058448728514674830),(849,33249260347934903160397866),(850,606627495841284146276619214903),(851,828762948495417479),(852,38689795484596856347287584),(853,131951865233501),(854,8855139778499468304443),(855,9335142504913780211913),(856,1116992768381034553),(857,576509136183959569),(858,562985691509096496),(859,105565599940671),(860,15704998011),(861,102266795728959),(862,15436030071),(863,16644882551),(864,71031291813405978875093145),(865,136351656632407),(866,16644489335),(867,136354878374007),(868,481917598943272974),(869,102266258858047),(870,576527278596030496),(871,1139543212648169617),(872,8965991420966902775942),(873,302093037140503958386337341495),(874,109962371203209),(875,134156727894237),(876,1062978716085379211),(877,1062978716488294539),(878,16980541611),(879,38690238206454625577926688),(880,1139543212648366288),(881,1139547611231568050),(882,851266649557827642),(883,80273610948694),(884,1121530463808970936),(885,102816082411659),(886,212360125659010525410246852231867903819808),(887,138550948356154),(889,80273610948698),(890,1134987379708313724),(891,864771402066083904),(892,837749804301860922),(893,12953518240),(894,4722915986902283313214),(895,139102986444960),(896,1040432131049119914),(897,1085497268072161425),(898,138555109113975),(899,105565331054656),(900,84122774093878),(901,106115489980576),(902,139101174358176),(903,1116998272918667321),(905,1040432131183337622),(906,136351656386614),(907,62128312811537),(908,4612167953619255418909),(910,14315123807345938333762),(911,1135040155125456982),(912,7158129430351393734795),(913,136351925067834),(914,105560700477504),(915,131954281144384),(916,58639839069356077190865030),(917,1139547611231617208),(918,1139516821147631770),(919,475421569262386483338536665153),(920,1058470169796796554),(921,78624410157102),(922,102814740168794),(923,105565331505215),(924,626471715551056932226150563996),(925,1062978718233223343),(926,1117025761380720704),(927,1116998272918937664),(928,133053792837696),(929,1085473625686343855),(930,1139547611231699122),(931,1094504467595583658),(932,9298280537558256320614),(933,1139547611231748312),(934,1121524407836917846),(935,1139543210634641553),(936,16644571265),(937,136351656714294),(938,1121524411997741135),(939,7158183480145401471146),(940,139104395731104),(941,131956831969391),(942,1040432130981970062),(943,1134992872366907451),(944,4722929497701970985022),(945,105564794118208),(946,15503745190),(947,14832328853),(948,15435948118),(949,80273610948686),(950,136354877939814),(951,1117025214578606256),(952,16241320039),(953,16644964481),(954,102816686727315),(955,842274297670213779),(956,132505715417264),(957,131957100232815),(958,1090000867430719627),(959,1089999768187617414),(960,15772238013),(961,131957099815024),(962,4611978786491785805853),(963,563014831990071358),(964,517946946456313882),(965,102265051635847),(966,4722659250934043238417),(967,103366643761203),(968,465521978325812456370746581090),(969,35667554709024130031992854),(970,33249407921889691792883726),(971,136355885326525),(972,30575793745681680264998916001652392071),(973,7084126253782154084384),(974,828762948562706567),(976,571996609764109536384279568406),(977,6530723898583773806624),(978,1116998270905163831),(979,36876480744837932821069866),(980,9150422825756194070571),(981,132506990280809),(982,563013729324072989),(983,129207784136843),(984,1085497266260017296),(985,129207784038539),(986,38690090632502035633012768),(987,1139543212648317098),(988,47282154250255),(989,134705007132828),(990,517946396499173414),(991,12416393279),(992,1139544862318485724),(993,3800308532600855977998),(994,12685009038),(995,1085497268072218825),(996,1134992876594987040),(997,102816082509966),(998,35666521691354353029759001),(999,1135040155125456974),(1000,1080959577744744497),(1001,15704383535),(1002,601709892007866736262862168207),(1003,5571448169104866164774),(1004,563012083009585200),(1005,7084252354570109820987),(1006,616566984871896539324799459478),(1007,132505111371936),(1008,9150670557827942711496),(1009,121510196502728),(1010,9298280542513307254996),(1011,302093037177474007727421743159),(1012,9187577558973267247304),(1013,4612167954171159003215),(1014,8486326530506415587462),(1015,684627416971264024),(1017,601702334265841999153923293240),(1018,9150454358654328242328),(1019,1094477526070509718),(1020,356560887527264672317203333134),(1021,1094477526070542490),(1022,106115422830746),(1023,9039481125597648486460),(1024,106115489988765),(1026,16913006721),(1027,14564253830),(1028,134700644655253),(1029,15906332826),(1030,307042983687564127608225726498),(1031,576511335677034521),(1032,553993337540182041),(1033,1094478076094898330),(1034,131949650640955),(1035,128655075270710),(1036,1094498968359362743),(1037,601692661014597148005957599258),(1038,563017031550353470),(1039,4501523518525920698394),(1040,4243165518152532975645),(1041,127007620407462),(1042,16980541660),(1043,4464404833902378024992),(1044,4501537040870949789758),(1046,544999334170386520),(1047,100063276326966),(1048,62127709175822),(1049,1121528813870252208),(1050,601696894284350887331099623488),(1051,8523269556600267137170),(1052,480376352582726368486849978513),(1053,544997684231471129),(1054,9150670531986265079983),(1055,4722915986900672561199),(1056,4722915988552020713534),(1057,38688024583651132520529945),(1058,563014831989858363),(1059,6493974576207536177288),(1061,6862733774409936920593),(1062,130306155282576),(1063,576529477686001693),(1064,4353827965996116664345),(1065,292768064666533913),(1066,693638465322098830),(1067,693638465322098827),(1068,338961284381875762318080844895298174238865),(1069,576529477887787040),(1070,76473708734137333067546682),(1071,562985691509096473),(1072,1121530463808970968),(1073,114907555790880),(1074,127008760971398),(1075,4722929497701635285054),(1076,1139547611231772860),(1077,8670811983991209574535),(1078,103366643802266),(1079,3948067152569081397327),(1080,36574359754197344811425814),(1081,4612095880082298912797),(1082,576511335744413721),(1083,846779546229465235),(1084,3800425643785434161174),(1085,114907555790936),(1086,1121530462130856089),(1087,6825871834553210798184),(1089,4243161012352271491098),(1090,109413756493959),(1091,16644980855),(1092,1035929081647349934),(1093,8634098644228005576842),(1094,7084333430913241235519),(1095,116009685147786),(1096,517963990832963654),(1097,1085497266192908432),(1098,576511335677304857),(1099,9335174030108420169882),(1100,576522880885129295),(1101,68725584363552),(1102,8633778873259084210234),(1103,563017029738184778),(1104,1044962122311205058),(1105,15772180667),(1106,121504625524816),(1107,1139547611231781084),(1108,783712107270357025),(1109,9335174029561080512725),(1110,9298280542513844240568),(1112,138555110088899),(1113,9187564044322335940742),(1114,1121530462130938039),(1116,4612194985665601798223),(1117,47833453879321),(1118,4722915982503162921015),(1119,76473745668182069678317762),(1120,7195067958344652161086),(1121,128655075172406),(1123,4722897968105995853886),(1124,4501487489728901693519),(1125,1085489020191482032),(1126,12550815898),(1127,562985691509030944),(1128,3948013104425213616154),(1129,4353827965996921970713),(1131,4722897966455654572094),(1132,4722915986902551748670),(1133,1139532215182966941),(1134,4722915988552020582462),(1135,544971293200973849),(1136,139104597401788),(1137,103366643826845),(1138,132506923434129),(1139,9187573055923462799573),(1140,124806851911818),(1141,9335174031210683621558),(1142,47834259185689),(1143,9335147005211718410410),(1144,8117414157133615824923),(1145,596758433233332586776451547168),(1146,4722915988552020377655),(1148,9335115465721481019580),(1149,133603012305043),(1150,26587602579229482468186951385163882534),(1151,136905372786896),(1152,1139540462862344379),(1153,4722929497701635416126),(1154,9335137998562622144688),(1155,414381199000559645),(1156,4722897970854976249918),(1157,75264192600716640590872729),(1158,11745411217),(1159,824254399454986286),(1160,4722915986902954401854),(1161,4243215057748501389391),(1162,7158129430352400441490),(1163,4722911481653858361406),(1164,601709588153048809574619111562),(1165,508957339655839761),(1166,4722897970854976380990),(1168,1094503917571121322),(1169,481935193277063238),(1170,9297942706013082640430),(1171,129205569806490),(1172,50583440990233),(1173,106115422871712),(1174,132504104689824),(1176,616567892008685805612539707424),(1178,9187564043226314244290),(1179,132506923630768),(1180,133053121749079),(1181,517964540790063178),(1182,9335169527061367455956),(1183,1062978719844114637),(1184,563016481593065532),(1185,121509726724252),(1186,9335115446472846041134),(1187,139103993299101),(1188,1094477526137757862),(1190,8375371313497579864114),(1191,129207784399002),(1192,1139547061341700271),(1193,133605831155925),(1194,616566985867709920896671506464),(1195,702630266581557309),(1196,100617260572735),(1197,1121502422705299616),(1198,1085494518957547718),(1199,1085473625686147217),(1200,15772238001),(1201,62128581632032),(1202,1094477525197996179),(1203,1121502422705299632),(1204,1044962122311057582),(1205,8929061901822569136274),(1206,1089998115900416135),(1207,75264524642109967362801817),(1208,9187564032779745771696),(1209,1044962122311344322),(1210,1121515617918664857),(1211,1121502421899804825),(1212,9298280542513911234761),(1213,4169459600052776476686),(1214,139103993299146),(1215,1121523865061171353),(1216,139103993299131),(1217,1090000315057922230),(1218,1089974476467519658),(1219,842273746773524627),(1220,6604483882421463040082),(1222,1094503914685292727),(1223,75264229494205337832972438),(1224,463045192032726535539801505838),(1225,576509136184287257),(1226,517963990832963606),(1227,1085494517279621265),(1228,8966203116541158228113),(1229,8966176093294126612654),(1231,9150368735829206351897),(1232,1094503917571063974),(1233,105565600006207),(1234,941364485729820833),(1235,4501523518525920698442),(1236,9335174031211019157688),(1238,4722875450107657576496),(1239,138554908754137),(1240,9298280542513307263160),(1241,8892389116999019921579),(1242,1089973376754573478),(1243,106115490054301),(1244,8375353294700285845542),(1245,3948013102774872154138),(1246,576522880884670481),(1248,95663484682265),(1249,846779546028163211),(1250,3948017612972643278874),(1251,819741454247182390),(1252,9335169524304802873450),(1253,576508586428203033),(1254,68725382848541),(1255,132506923581627),(1256,1116992773347090489),(1257,12706380457587474495011368077497217652036723403159220236181536),(1258,1058448728716075162),(1259,563016479981961241),(1260,873790147065430154),(1261,1094503917571096746),(1262,1058448728715903115),(1263,4612231017210325729309),(1264,837769594638655542),(1265,38689795484596856615723040),(1266,50033685176349),(1267,9298253512661957206095),(1268,138548129792081),(1269,563010982424281168),(1270,1085463728873414798),(1271,1058449279075868826),(1272,562985691509022737),(1273,1094503917571219669),(1274,72846377854976078946623630),(1275,132502896590990),(1276,14564352146),(1277,11745411214),(1278,1085463728604979342),(1279,8117414157133615882380),(1280,106115221553297),(1281,103366643761299),(1282,132506990543037),(1283,85771571306524),(1284,4501487489728901668890),(1285,16107036779),(1286,6161707950666083065870),(1287,8375371309098996416554),(1288,36876296263881447094837295),(1289,3984978655114472939567),(1290,1117025214578606255),(1291,453136230334535913870138818642),(1292,5132066182502242653197920573218961),(1293,38688024583653881769361433),(1294,6899906535768877908119),(1295,873796744135131270),(1296,8966135548799832473746),(1297,35667554925223303646330918),(1298,8929066404873044705419),(1299,1040432681274695830),(1300,132506721845419),(1301,8523413684433464967302),(1302,83568924041249),(1303,15772434634),(1304,1040450824424702118),(1305,7449788463),(1307,1139544860371943580),(1308,138548129538064),(1309,720660613043462279),(1310,292187098568775833105761493039),(1311,132504104689848),(1312,35667554925223303713710118),(1313,33248374904215516744040465),(1314,36876185380734129878220847),(1315,127008760782983),(1316,873801694353686703),(1317,100615448510550),(1318,76171476923422913241735200),(1319,873799495061913738),(1320,9335115480015736209596),(1321,1139543212648005808),(1322,16980222109),(1323,56524034363536096271450254),(1324,1121528814205796553),(1325,1139547611231699156),(1326,139104597409979),(1327,139104597401787),(1328,9335174031210683580598),(1329,97318524026966),(1331,75264635363083714307678358),(1332,837755298839748666),(1333,9187577539179641766041),(1334,62128313196576),(1335,132506923581610),(1336,12214788186),(1337,102816082436238),(1338,1099011915513610422),(1339,102266795933759),(1340,58639802166859630602739846),(1341,96768768688267),(1342,102816149790859),(1343,414374600655503377),(1344,1135012671428460607),(1345,102816082608270),(1346,824256600088977543),(1347,864793943195304000),(1348,1135043461848514738),(1349,864787345521631296),(1350,12685009031),(1351,1035933472713662528),(1352,8523260545001891299391),(1353,3800470679781707866150),(1354,1139543759182545066),(1355,873794544776372362),(1356,1085474174569595026),(1357,96218744406158),(1358,139103993348283),(1359,105561237168192),(1360,864754356481318976),(1361,576511335140163601),(1362,3948013102774872055822),(1363,873798943158386822),(1364,128102769434758),(1365,139103993348271),(1366,1094503917638443174),(1367,139104395952285),(1368,127008760971407),(1370,792729752423284875),(1371,1139547061408899260),(1372,9335151513212546416811),(1373,8486322025807343861903),(1374,1035927981665935530),(1375,864791193677455376),(1376,96217066496016),(1377,409875948830457885),(1378,132506923581615),(1379,106114617491598),(1380,100067235807295),(1381,16912711773),(1382,52594029222004884759052334),(1383,1080963977804906559),(1384,100067235774527),(1385,106115489947808),(1386,1139547611231781052),(1387,4058747614811778310161),(1388,8633652754326502228015),(1389,869298094726185114),(1391,6715263404610951700495),(1392,819750799357239312),(1393,96768768655499),(1394,102816149790862),(1395,864791194482761756),(1396,136351858475071),(1397,106115422945440),(1398,8486078801736825815087),(1399,3357699269219483623449),(1400,842261101517365390),(1401,1121530463741853880),(1402,6715263431551536775200),(1403,136905372786877),(1404,117112015749264),(1405,15906234534),(1406,134705611301043),(1407,65289410570967669760229521),(1408,292768064398032928),(1410,1121528814205984944),(1411,1139544862318485692),(1412,8855256858896579870752),(1413,1085484072456175761),(1414,9187528014428355788994),(1415,36573806464478319221088278),(1416,16913465473),(1417,9335151509361906958493),(1418,7969714099905612644415),(1419,74959009283906837427200087),(1420,136902151168160),(1421,136349643120727),(1422,10201538649),(1423,16644243545),(1424,56523739179593322934091839),(1425,74962293209700666021634215),(1426,12953518233),(1427,50033282474013),(1428,9150287688078612643899),(1429,9298212923638247186507),(1430,10201276494),(1431,1053925882802675799),(1432,1089954680358510679),(1433,139101174431919),(1434,105565330784319),(1435,292188609947429303471884066854),(1436,4169446102449443758159),(1437,1121502422637977753),(1438,508963937866612783),(1439,9150404786069051392062),(1440,4722915986902551609391),(1442,4722659250934244573213),(1443,977396031527518352),(1444,132506923163790),(1445,563016481593212990),(1446,549504033309188158),(1447,4612235521359776063548),(1448,4058765635258407272490),(1449,1139516271525101596),(1450,1134992876594921504),(1451,66526359715872),(1452,508942495779250208),(1453,596758433233301061579059953696),(1454,563012083009781839),(1455,4501487493027436552234),(1456,133056611442766),(1457,864776894657339417),(1458,106115221422237),(1459,9150454358654328373400),(1460,869291496851112078),(1461,1094498966211616915),(1462,1085481871218172046),(1463,133603213631642),(1464,4612194984014454849553),(1465,106115422945455),(1466,36876591447820373215297586),(1467,8670843516337842946223),(1468,14027415690),(1469,58032682556558299552669760),(1470,16175161519),(1471,4612194984015260254237),(1472,8929260061856313491623),(1473,563012083009675324),(1474,1135033558256771143),(1475,106115489988751),(1476,133602945056915),(1477,73449327915567977048694848),(1478,563012081130143773),(1479,102815746990234),(1480,1094478076094898346),(1481,1094477526137757831),(1482,1116976279062282272),(1483,1139547061408858300),(1484,136903225057464),(1485,9298262511619103187123),(1486,562998336161030169),(1487,103915594236043),(1488,1139547061408465073),(1489,129207784317098),(1490,1040432681274720431),(1491,576527278931632160),(1492,1135044011537268920),(1493,819743103312715800),(1494,824242304827080728),(1495,83570467921944),(1496,103366643802259),(1497,549472143847800858),(1498,128658296397871),(1499,12483674158),(1500,4243237584543737667631),(1501,9187564043226314096814),(1502,139104395731128),(1503,569508637365048019613859307578),(1504,1139547611231748280),(1505,15435948079),(1506,102266795712559),(1507,1139516821147631786),(1508,4243215040154167599151),(1509,1139544861982597307),(1510,69520392784293677801554054),(1511,517963990765592601),(1512,139104932995265),(1513,128655343706227),(1514,1089997561647743031),(1515,4243030392569445408790),(1516,9187582063123052830896),(1517,549505682912428094),(1518,83572547657757),(1519,106115489988753),(1520,549472143847866394),(1522,7158165463547801428106),(1523,16241319991),(1524,102266796662923),(1525,869298093920878737),(1527,56826413437437686773571754),(1528,100066296184895),(1529,7158178974896976429231),(1530,9298262516566905512115),(1531,132502896590993),(1532,106115489857681),(1533,130307631538351),(1536,8255332438),(1537,8744630492082187133098),(1538,549472143847866410),(1539,837770698042949747),(1540,9150666051479267631279),(1542,1058442681200525451),(1543,8596759261228730548271),(1544,56523739197617067829280831),(1545,4501523500931586908202),(1546,4722659249834733010976),(1547,562985691509096480),(1548,1121528813869990059),(1549,576527830432464955),(1550,8633859923208165048382),(1551,9335047913376606388418),(1552,106114617417881),(1553,126456051982423),(1554,15704383574),(1555,133605830836370),(1556,720662262310920334),(1557,1080914493875806240),(1558,5050891947415882828187126878142496),(1559,106114617442461),(1560,9039999098385983914163),(1561,8855000164164052893756),(1562,116010960470195),(1564,12953444509),(1565,4612235522460697346110),(1566,1080963974113919063),(1567,616567590700032047328494035089),(1568,9335137975472475209885),(1569,75264524452934591073083562),(1570,576525631207882811),(1571,132504641470601),(1573,4464404833902042415136),(1574,292768064666468384),(1575,1121530462466408600),(1577,576525630872182843),(1578,292768064599359517),(1579,1139547611231649980),(1580,126451287154774),(1581,1139547611231649981),(1582,4501523500931586908186),(1583,6040461329),(1584,562982942729912346),(1585,41875712506500728483569499857993981994),(1586,4722915986901142323247),(1587,9187564032778806100113),(1588,139103993028762),(1589,1139544311153205436),(1590,139104126623791),(1591,132504104468637),(1592,1121528813870317752),(1593,1121528813870252177),(1595,1080943083996774432),(1596,864786796167815192),(1597,58033162239473055361925182),(1598,8929260055253136105518),(1600,15704481870),(1602,139104395952315),(1603,16107036719),(1604,9150404794861318774800),(1605,4722884457306039967806),(1606,864770297587687439),(1607,9335169497371264868506),(1608,1139547057717436570),(1609,134702188167317),(1610,1085497267400867984),(1611,5111761478491907553588130760482848),(1613,133049296576598),(1614,105564793913407),(1616,136904768684089),(1618,8633913966403424993342),(1620,38690127625078721172922415),(1624,76473745663652078550220953),(1625,8965959894120512241802),(1626,614065412315420537450997964848),(1627,102814874550411),(1628,139100771532939),(1629,9335043381186522202257),(1630,563016479982411808),(1631,842261101785858196),(1632,601709890642780653209114591366),(1634,5132066185525811697936642084176025),(1636,9150639005139001606187),(1637,1139544312159625399),(1639,71633577687616884581081135),(1640,1139547611231772829),(1641,977344347165614102),(1642,9150449818766521778238),(1643,623997043402050974995499638963),(1644,1062978718367301770),(1646,549504033107746863),(1653,616566985905080864280528928921),(1657,4722915986902752960559),(1664,4929207424145659111090716201394318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6120c7c17b0871 0x194a0c1c2210306 0x139a0c2c66d06de 0x96427d864f0306) (w 0x85400b8111007a 0xe4c28e4183800a 0xe4c22d8442842f 0x18cc57b8c868443)) (q (w 0x161212dc4230842 0x18ec1a2825113ca 0x5c211863104b6 0x100c535425b842a) (w 0x147432842bf898a 0x195c53088eb0726 0x12bc35c86310b9a 0x85401e872f096a))) (q (q (w 0xd3c28a878086bb 0x195c15f872b114e 0x12d425786b90c2a 0x13ec1ae820919e6) (w 0xfb215fc215007a 0xafc00b434f82da 0xafe01e825b042a 0xd762298c3508a9)) (q (w 0xff41a7839b0edd 0x12bc35c86550cae 0x67c0d28cdd096a 0xafc01e825b042a) (w 0x44400281510306 0xe6c0b9876e86ff 0xd3a221c3fd069e 0x19442e7c39b02f6)))) (q (q (q (w 0x195c22186550432 0x12bc35c86310cb2 0xafc1bf8cdd096a 0x13ec0a8818304b6) (w 0x1410a8111007a 0xfe41958c1e82a3 0x30fa0c1c4cb099e 0xe6449c85391182)) (q (w 0x28c0a442198906 0x8240f7825115ee 0x114a12dc2190142 0x1cac47d898f13f2) (w 0x28410484611782 0xafe2ea866f0cbe 0x102c5828ad507cd 0x120c15f825b06ff))) (q (q (w 0x164a12dc47b08fe 0xda41bd8365018a 0x110c09b84c88887 0x4de31d82cb08ca) (w 0x19ac4e483130f81 0xa8c2328659026e 0x19c42a889970e9e 0x96c35f88870c52)) (q (w 0x67c23a821504b2 0xef209bc1a3034a 0x25b41e6896f100e 0x2162189c3e70742) (w 0x7bc2a481490016 0x201c61844438412 0xf341ce86e90942 0x7b418984430de3))))) (q (q (q (q (w 0x28ba221c0a10412 0x1522388c28f0516 0x1f741ff818b160a 0x86405084430e22) (w 0xb7c0bf43ff88fe 0x3340388253060a 0x74402c80410072 0x23ec15c839d0a3e)) (q (w 0x19bc32f80a10412 0x9641ff87d10baa 0x67c23d847f0906 0x5c09b81a3034a) (w 0xf40028151042a 0x14ba01cc11109f6 0x42442b805d18c6 0x55416583650186))) (q (q (w 0x746050863b0cb2 0xdbc0e889990cd5 0x221c32c86710aa2 0xe436287050d7e) (w 0x6940cf847509b6 0x85400b81370346 0x13ec01e800502a2 0x2bdc16640398222)) (q (w 0xe6449c813788c2 0x27e41d184528887 0x118447d872b0dd2 0x1b3a38dc2090626) (w 0x153a397c5490602 0x1cbc22f868d0602 0x109423d847f04b6 0x1c6c38887dd07fa)))) (q (q (q (w 0xb54376425b8142 0xa7412d80670236 0x4e438d87110fba 0x110c050820903de) (w 0x138410a825909f6 0xb2c507835c84b7 0x118447585d302aa 0xe6449c85cd0b92)) (q (w 0x120c26d84e1042a 0xe8460783bc85ab 0x45450c83fa8603 0x13ec11889e303a6) (w 0x110e10481ed04b2 0x133c46d8b4507f5 0x13ec66284030886 0xf9c15c821504b2))) (q (q (w 0xc04312820903de 0x25b415c82f7055e 0x13ec1f386390a9e 0x114a180c0a1042a) (w 0x1cac57989f9076e 0x110e23088fb1782 0x274c05b808f03a5 0xae4033811b0062)) (q (w 0x110c1f3896d0602 0x28410481ef03da 0x13ec12d82bf05aa 0x136c270821504b2) (w 0x19e23d847f0906 0x46c29c81bb0431 0x120c10a84fb12aa 0x1ffc53a42198732)))))) (q (q (q (q (q (w 0x175427f85d30736 0x173411b836f0432 0x13ec1cc83031272 0xc4a10cc48309b6) (w 0x96e10483e70d16 0x46c1ff81bb0a91 0x96427d8665119e 0x96c378821508fe)) (q (w 0x28410481ed042a 0xafe11b88fc84b7 0x19da16ac1390cca 0xedc0a742bf857e) (w 0xc0624f849d069a 0x1daa16dc2db0545 0x324c134851f135a 0x124c05f80bb0062))) (q (q (w 0xc0422683bd078a 0xe7415782bf11f6 0x70412d82d50572 0x8240f781ed0272) (w 0x13ec03382190142 0x11fc26d84e104b2 0x9a465a406788f6 0x290c2a8421989f6)) (q (w 0x23ec09c852f0432 0x18ec12c81ef073a 0x94465a42198142 0x13ec0dd874f0306) (w 0x15420c1c40b0c52 0x8640f981830f1a 0xda0c1c25909f6 0x9440df8109199e)))) (q (q (q (w 0x23ec2978269019a 0x28431d84fb073a 0x5dc03640378ce2 0x14bc265805d005a) (w 0x7c42c181c9089a 0x23c07542198142 0x8640a2852f0196 0x46c2a8804f04d2)) (q (w 0xdc0f982510d52 0x13ec0c18671196a 0x221c35f84e104b2 0x19c36280a108ea) (w 0x1410a80170072 0xde0a88111007a 0x28bc16882d711c9 0x9a40e8866b0736))) (q (q (w 0x45408d85930aa2 0x19641b780a1119e 0xb6447883648307 0x5bc0b682c905a2) (w 0x9a41cd83b5145e 0x32d427f85510cd6 0xdbc0c1867113e2 0x28401b8705046e)) (q (w 0x1b1435f88870cb2 0xf412c84fb00ce 0x5c23a84db0222 0xe40a88005042a) (w 0xde0648500800b 0xe61f582d9099d 0xff401ec34f008a 0x5461e68cea80cf))))) (q (q (q (q (w 0x98a01cc34f0071 0x236c051418395ee 0x28e5e088a71166 0x29720e8c3950a39) (w 0x1eda10cc4610816 0x112c114425b82be 0xa7416b87e084c7 0x9a61fe804507d6)) (q (w 0x2dd2157c39b04b5 0x202c1f842bf88f6 0xfb216ac169007e 0x70c15f431382f6) (w 0xd721a7c4b1061e 0xd3c302875108c2 0x170c2ee88c7100a 0xffe46385fc869f))) (q (q (w 0x180c0e882190c09 0xffc402875109ee 0x170c2ff83a3069e 0x17f42fc87070bf6) (w 0x31c01b41d18c02 0x54409b83a0806f 0x1d4409bc4f70c06 0x74427385f7100a)) (q (w 0x1cdc2d386010962 0x142fe87630e0e 0x12d438384e683a3 0x85c01e42198bfa) (w 0x201427b860307fa 0x17ec39b85dd0432 0x17fc2fc81d10ec6 0x86600285a70b86)))) (q (q (q (w 0x17e42fd8ca90b85 0x181410b8a60869f 0xd3c25384ad0c12 0x17f42fc85fb0b86) (w 0x110e1e38a3c869f 0x110c301821704d1 0x181c27384a70c12 0x1c1c2fd85c3069e)) (q (w 0x9a62fc85ff0bfa 0x13dc301821704b5 0x17fc10c8269100a 0x17ec2e187370b4e) (w 0x74400287630bf2 0x86634985dc842f 0x17f43b187070e6e 0xff445f86e084d3))) (q (q (w 0x1b942bf434f879a 0x1c1c39b84e68887 0x23ac302444b8ec6 0x112c25384ad0c12) (w 0x1f54115445f8bfa 0x33c1248d0111de 0x112a249c3710afe 0x124c1c3444b800a)) (q (w 0x1814157860305ee 0x112c25384ad0c12 0x9a422f8607153e 0x17f42fc85f70222) (w 0x9a610b81d1000a 0x18140a88221069d 0x1d4427b88eb0c06 0x85c13484d3100a))))))) (q (q (q (q (q (q (w 0x17ec38385fd03a2 0x17f20e8c0050bee 0xf9413142178962 0x13bc304422187d2) (w 0x10ec0dd853c84c7 0x139a134c2f105f2 0x25cc48542af8e7e 0xc3c0e082be869f)) (q (w 0x2842fd85fd03da 0x824002844b8956 0x1adc273445f83a2 0x11fc0e384b10927) (w 0x10842fd809d0bfa 0x117c302809d8b4e 0x18042ff81d10412 0x17ea22fc0050746))) (q (q (w 0x13be2fc8a9f16f6 0x108404e87bf07fd 0x210204ec4730b4e 0x27430245018842) (w 0x74422f860709de 0xe8c00286010bfe 0x108423c8c7a813b 0x18142ff80050b4e)) (q (w 0x71c10c445f800a 0x17ec2fe81ed08fe 0x169c10484210142 0x1822277c1d1000a) (w 0x140425384b510ba 0x117c27786070bfa 0x169c0e885ff013a 0xe7c3d9445f800a)))) (q (q (q (w 0x7bc01181c7111a 0x1ddc050810903da 0x117c35b87bf0d82 0x2760e88111013a) (w 0x8242ff844b0c09 0x1404e81d10ea2 0x11841a6814e8897 0x824402844b0e56)) (q (w 0x180404e81d10ea2 0xe2225c3a3000a 0x28c1cf403987fa 0x7bc3ee829d0072) (w 0x112c1fe82090142 0x13dc30188050bee 0x74404e8751000a 0x32e437b40398222))) (q (q (w 0x231c35b8a910eee 0x8241ce874110ca 0xe42fe876303a2 0x1430083a1000a) (w 0x2742308300813b 0x82401c80a103de 0x269c2fd409d83a2 0x17e416584b10c0a)) (q (w 0x28e002836f0c02 0xd3c30183c51171 0x7bc180844d02a2 0x8242fb80a103da) (w 0x182405187630bf2 0xe40e885fd013a 0x201204ec0050c02 0x142fb809d026e))))) (q (q (q (q (w 0xdc42bf409d8072 0x100c4a6803c8147 0x17f425685f7198a 0x2840f781ed0382) (w 0x2a444a741378412 0x7bc3b184e70d6e 0x2ea20a8c2090142 0x4dc0a88403876e)) (q (w 0x1d0418780a103de 0x82401c81110bf6 0x17f4256809d03a2 0xb6a09bc0050c0a) (w 0x1bdc180816108c6 0x4dc1cd88fb10ca 0xe4104839d0572 0x27400285f703a2))) (q (q (w 0x180c1fe8182826f 0x27409b880509ee 0x142fb81d10072 0x18143a08908813b) (w 0x1adc5488c90826f 0x1d4401c81d1123a 0x17ec23a85a7083a 0x2194002809d0c0e)) (q (w 0x1430086050742 0x5460e88039073a 0x2840f681c70925 0x1d440e885fd0962) (w 0x17ec23a85a7083a 0x544002809d0c0e 0xffa0a8c0050c02 0x1efc2fd8475083a)))) (q (q (q (w 0x274303875102a2 0x54600285a70c02 0xbdc301840b04d1 0x1d4446e85fa8307) (w 0x169c20e809d0c0e 0x18040a88609094a 0x14c5524151800a 0x17f442b81090a7a)) (q (w 0xe74050888d150e 0x54435b87bf0eee 0xe40e881110bf2 0x31ea0a8c0050c02) (w 0x1cf430287510ec6 0x3352134c005013a 0x181c2fd84750ec6 0xf204ec005013a))) (q (q (w 0x274131839b080a 0x54401c8269000a 0x42416a888c800b 0x1b043bb839d0142) (w 0x54400286b70f7e 0x1608881d10072 0x174201cc12504f1 0x175a01ec47d08f2)) (q (w 0x307401ec03d17aa 0x17bc2598668813b 0x167c04e411197a6 0x1924255864482a3) (w 0x98e269851283a3 0x13dc0aa83950c6e 0x9a627b85ed0caa 0x9a401cc2430071)))))) (q (q (q (q (q (w 0x2f44337865f0cce 0x18ea134c4f70fa6 0x19641ca84f304c6 0x19d401c84f30f52) (w 0x13cc134876d0cd6 0x54403b87d3000a 0x1f4c08884e68073 0xbac5cb4151807a)) (q (w 0x93455b42638486 0x98c0a8877304d3 0x1dc00280390416 0x5464d8897e8073) (w 0x98e25184ab0cd9 0xae633489030ced 0xae401c82630139 0xe401e80770fa6))) (q (q (w 0x98e11f822a813b 0x4ec1ca83af02a1 0x176c33286770cda 0x82c01e87d309da) (w 0x1401c809d1622 0x44460e403980ee 0xf449c8024807b 0x9e41058ba0807b)) (q (w 0x276092824304f6 0x1d8201ec03d000a 0x1f4c2e9866d08fa 0x1dc3e9803d123a) (w 0x24e423e85ca807b 0x190432b403d807a 0x1f4c01e85d717ce 0x2f44335403d80ee)))) (q (q (q (w 0x1dca088c66d0cce 0x93c283820b156e 0x1aac29285ec82a3 0xdc41b242b98b1e) (w 0x17c42c982d5818a 0x13dc0a882b917a2 0xd3a0a8c00509e6 0xeac3168b110e92)) (q (w 0x18ea15cc4ed09ee 0x544165863717a2 0x13cc27b80050572 0x13b408880390742) (w 0x1401e84f709e6 0x19645e8865482a3 0x54427984f70572 0x141d08039007a))) (q (q (w 0xf404e82b882a3 0x141d0803902a2 0xf63638ad88073 0x2762f184b30c69) (w 0x54615483450675 0x82c15cc24d04f1 0x1459f812505d7 0xc0635c80770fa6)) (q (w 0x4943ac82eb0ee5 0x1962175c0050602 0xbb2180c66b0962 0x152c322834f80aa) (w 0xd3c31f439d8cba 0xe7425886510a8e 0xf6234803d1902 0x51c16380270171))))) (q (q (q (q (w 0x25a42c1849907b2 0x2f2c3b3844d007a 0x5ac0bb87fd178e 0x82c49686ff036e) (w 0x90c03b827904f6 0x102c64a8c84807b 0x49401e434f8372 0xf600282eb0072)) (q (w 0x6e41a7812f04f5 0x2cec658434f8486 0xf41a787730416 0xe400282eb0486) (w 0xf60dc89768073 0x19e42c987190cb1 0x3292175c5f10cd6 0xd3e03b87d30d8a))) (q (q (w 0x17aa1cec005007a 0x4941ce43af8952 0x49401e439d800a 0xe4002839d1622) (w 0x9e40b98976807b 0xffe002839d8416 0x112e25984a50be5 0x117e27b84ed0ce5)) (q (w 0xf422f83ff069d 0x554333434f8072 0x117c5aa43ff8bda 0x42c095812f08d2) (w 0x1401e834f0257 0x24b4002403d8072 0xf41a7c005024a 0x2cfc1058aea8927)))) (q (q (q (w 0x1422f87d30632 0xe4249803d00ee 0x1401c84930256 0xf6092827c8073) (w 0x814592412b840a 0xe600280390927 0xd424ccbc5176d 0x2c92280c12509df)) (q (w 0x1401c85138f7e 0x190637d80048073 0x139c327c64f0ddd 0x100444987808d17) (w 0x1409286408d27 0x1b405781088c83 0xb441cd80590efa 0x5e43c08a6f0ede))) (q (q (w 0x2f7c0c5840102da 0x2be092820b037a 0x2bc0dc869304f5 0x12a433b40af824a) (w 0x128c2f74693895e 0x1902251c6930be6 0x2be0028039015e 0xd142c981130aa1)) (q (w 0x1a4e2348a4d070e 0x1b1413d824d0d15 0x140403b8c87024a 0x190410580af0ee6) (w 0x2b408446a9800a 0x2b6066803f01d6 0x2b41688a550d15 0x1dcc2808077190e)))))))) (q (q (q (q (q (q (q (w 0x1b141378273015e 0x19044b081750416 0x2b601c86a9000a 0x1bfc26582d90f75) (w 0x5dc4b080ad0d16 0x1dc64380390d8a 0x82c05787730a02 0x1904354826f04e6)) (q (w 0x129c2a340ad800a 0xd3e1a780ac815f 0x2b4002812515d5 0x151408989628a03) (w 0x1a4c32385870c5e 0x25841da82211596 0x33c06b8985036e 0x8fc493815f04f6))) (q (q (w 0x1942110c773024a 0x82c1104641894e 0x2b400280390a02 0x2bc2a94039869e) (w 0x2be281864c815b 0xe2110c4750c75 0x2fe2002c0050926 0x313c2664039847e)) (q (w 0x15c408c8602869f 0x12b425a85ee8927 0x179c25786568a03 0x12d42ae45018a02) (w 0x313c62b45038ad2 0x12d42e0468b88c2 0xd2c31d46938b9a 0x12c450446a98aca)))) (q (q (q (w 0x1b1e0968bf88d83 0x1b1c20581b90f61 0x17c2372c24f14aa 0x11a40ff46ed8696) (w 0x93c37281ff82ee 0x15441a585328ddf 0xe2c1c686a905f2 0x2adc39c84ce8de3)) (q (w 0x93420582cd0372 0x1c6e0db8bde8e23 0x1c6c09086ef04f5 0x1c4463b46ef849a) (w 0x7fc4b34711963e 0x1bbc3888207177a 0x604002824d0e36 0x159c08b854483ff))) (q (q (w 0x11a445286fe8ddf 0x141038b1f0dca 0x9ec0db810b0302 0x1c460ff810b049e) (w 0x14d2397c0cf191d 0x1ce65ee8555022e 0x1ce439ec24d0e35 0x7fc0c080050e22)) (q (w 0x7fe0ff810b0572 0xe3a15cc07d0125 0xd1c2fc87118306 0x60439fc0050abe) (w 0x24a3b0c1ff0bf6 0x3d44ff876788ce 0x60c02788a5099a 0x17ec1a385f90426))))) (q (q (q (q (w 0x14f4087857f0216 0x142af8761022e 0x15fc12881ff0302 0x7fc2af8761021e) (w 0x157a3b0c181000a 0x60c3b6c5fb1396 0x11d410c41838bf2 0x17ec2fe86070e5e)) (q (w 0x4da10cc10f0afe 0x60c2fe82190d16 0x43c5a941378abe 0x17e43b081370e22) (w 0x142af83470ec6 0x4de0ff85fb0302 0x32fa0c1c73f0bf5 0x8b40e286dd0ece))) (q (q (w 0x15fc067872f0456 0x157c0c1810b021e 0x1adc12386b7000a 0x4de0c081ff026e) (w 0x60e4ed81710a4d 0xe2c17c86c71471 0xd2c33c41ff871e 0x1bb42ae42198aee)) (q (w 0x149e36385468697 0x18f2345c3790b25 0x27a2376c58506f2 0x1c461c7838b06de) (w 0x866378836f0431 0x1cbe2bb83470c99 0x1c42345c68b0cf1 0x2e342b842198432)))) (q (q (q (w 0x2b2c4b147118aaa 0x1cbc38883470c8e 0x4841038b648e23 0x92c17c85268e7f) (w 0x1458f838f0c62 0x92c0ff45278302 0x6040028b1f0c7a 0x1458f852710b6)) (q (w 0x18ba0ffc73f0302 0x11fc32842218442 0x11fc33245278c7e 0x269421d473f8c9a) (w 0xd4c150817304fa 0xfd445a849d0586 0x81c25f84c108b6 0x7fc3e444bf8462))) (q (q (w 0x1d9e1a3856c8ec3 0x1cbc0dc84bf12cd 0x604002864f0ec2 0x2e541d881ff1596) (w 0x7fc5658181000a 0x196423a863e897f 0x164c23a85868eef 0x161c38c86448f1b)) (q (w 0x18c402a85468e33 0x1d843888b2c8f3f 0x12fc0ff8181000a 0xbac23a871883ff) (w 0xbae3bb87050e46 0x12fe0ff810b1631 0x1594382c10f0b09 0x7fc08586fa8e23)))))) (q (q (q (q (q (w 0x15a41b785768e33 0x11a41c38a39022e 0x9ec0dc871b163e 0x1d860c080050216) (w 0x5ec565887b0875 0x6040028b1f0496 0x1d1c17547a98ec2 0x43c2c742eb8d7e)) (q (w 0xbac44347bb8ae2 0x5b438887bb169a 0x9bc3d4824b02f6 0x193c25f87190ec2) (w 0x9be0ff8181000a 0x1ce4175c0cf0459 0x42c13d871b02d6 0x1413784bf847e))) (q (q (w 0xc42137c1ff0302 0x1c6613c831181f6 0x14ec363c24b0d8d 0x157408781170afa) (w 0x60400281ff097e 0x18220ffc26f04aa 0x31cc301426f8f36 0x17fc1c382f105ee)) (q (w 0x139c23a847f0c0e 0xd1c44d81170a7a 0xf742fc876306de 0x1adc2ee84a90bfa) (w 0x4dc0ff855f0c12 0x24a1eec181000a 0xcb607580f1065a 0x8ac0b781c501d2)))) (q (q (q (w 0x3a60678245045a 0x17ec2af834704dd 0x4dc0ff8181000a 0x17ec074857f021e) (w 0x4dc0ff855f07ba 0xeba074c181000a 0x4b44af41378896 0x9be01087f683ff)) (q (w 0x4de22581370cd9 0x1982096c12d0561 0x19d2158c47108e6 0xbe42a743af88f2) (w 0x20b42c543dd8c72 0x17cc0aa866c8897 0xac41d7866288e3 0x18cc23c86388563))) (q (q (w 0x11e612688e0875f 0x1d862f184b50c61 0x179a3cdc8150bd9 0x2e044da47a994d2) (w 0x11fc32247c19112 0xde450347d18cba 0xd1c32347d593d2 0x2cbc32247dd8ae2)) (q (w 0x197c23f86468fc3 0x162c23f85868fe3 0x15741a385e48fff 0x15541a385869007) (w 0x4c0a28a4e902b 0x1eec5a687109057 0x63c13d482d8716 0xb0401948418372))))) (q (q (q (q (w 0x3a2019c06d00e2 0x15431d42c184c2 0x6c03548498aa2 0x19ee0c0867a80d7) (w 0x32da42bc0a11759 0x4b400b485981a6 0x87612a821c825b 0x86a42dc25510e5)) (q (w 0x474614421b84aa 0x9a65e8826890bb 0x21da439c4b116bd 0x108c56b48778106) (w 0x1a1e12c868690f7 0x291228ec41f0a39 0x12b43f348818966 0x16ce12c85b28fcf))) (q (q (w 0x6823e1c25f0f85 0x107c51e488d8846 0x1b4e25686d29127 0x123a1d3c3a71019) (w 0x964132480d89e6 0x1ed612b87b4914b 0x1e5241cc1231071 0x12ac15f4795883a)) (q (w 0x227612a889c857f 0x114a3d3c4190f4d 0x9545eb48af8736 0x220612a88809167) (w 0x16ca3f3c4830fcd 0x11fc44945b389ea 0x1b4e24186d29127 0x1ed245ac25518a9)))) (q (q (q (w 0x6ec63347b589ea 0x22e61288c40916f 0x2be23d3c4ab0f4d 0x29c55348bf853e) (w 0x231611f871a9183 0x233e29d81170ab9 0x12be2a784af0a75 0x277a46ac28d08a5)) (q (w 0xdcc2be48dd8472 0x140427348e18bce 0x90c5698b9091df 0x162c062865091e3) (w 0x23f60e2801291ef 0x18da485c3450bc9 0x19fe33f865f083e 0x228e0b288a30ead))) (q (q (w 0x24760a087650861 0x18f248fcc590c89 0x311c018492f883e 0x17ac20c85e89267) (w 0x194420c86529273 0x25361b786509297 0x92c4b7c1ab04ed 0x262e102827c92ff)) (q (w 0x19924c7c41b0c65 0x12d4328492f925e 0xd1432349998bd2 0x242c2f8499d8ce2) (w 0x26961b886589217 0x90c13d88f11741 0x78c0ab819691e3 0x10c60d584309357))))))) (q (q (q (q (q (q (w 0xca4d6c05b1819 0x14f24d8c19902de 0x2944c349bf822e 0x2a2c08d8ac09393) (w 0x177408c855c93a7 0x180c12c85b893b7 0x27c617b892293bf 0x8b20a4c149130d)) (q (w 0x220c2bf49f9848e 0x85e10b860093ff 0x18c2504c8fd0455 0x14b2256c639095a) (w 0x35c296c0d5019e 0x28664df855e941f 0x28d637c84b50de5 0x87251cc4b50bf9))) (q (q (w 0x4a40754a3d8382 0x5940e2822e9487 0xe3c213826a948b 0x28e651c85dc884f) (w 0x139a051c0a30bf9 0x12d432c4427884e 0x35c2974a4d8be2 0xcbc0794a5d81aa)) (q (w 0x145c20c853094cb 0x28562008a1494d3 0x178a4e1c9c31411 0x17e2504c5e9083e) (w 0x263c32e4a6b951e 0x2a3e64d864c931f 0x263c20c841f0c69 0x2a4662f8546931f)))) (q (q (q (w 0x17fc2ee8bb90c09 0x21c5b54a9f8c02 0x46c08c8532954f 0x35c08a852c9567) (w 0x44c29e452d950e 0x19e256bc5990afe 0x1a6c5f04ad99136 0x804343469b84ce)) (q (w 0x2bce0b1822e95bb 0x286a492c9250b75 0x4e43de4af98462 0x35406b851e9607) (w 0x2cee108827c964b 0x22ca438c1c110e1 0x445104b438132 0x1125a2c28f051a))) (q (q (w 0x4342be4b5387fa 0x1e942e14b558aba 0x2d7e16c82ce8f4b 0x2d9650584150ccd) (w 0x150a5b5c4730ca1 0x17f25bac5f90236 0x152a5bdc5470236 0x95436f4b818236)) (q (w 0x15a408685888dbf 0x28b651685fc971b 0x2e5630081190add 0x219a5d0c1fd0f41) (w 0x5544464bad84aa 0x2ee62fe8547111b 0x2f162fc841b0c01 0x2f2e329841b0c61))))) (q (q (q (q (w 0x17fa465c2dd1195 0x19425e9c5f9083e 0x232a5eac631083e 0x18d25ebc2d912c2) (w 0x1a0a505ca0b16ca 0x12042e44bdd8726 0x120429c4be38c66 0x18c417b865497db)) (q (w 0x2ffe0da899697fb 0x3052605c3fd07f1 0xa744a14c0d846a 0x17f408a85889287) (w 0x13dc27d8602981f 0x28665598a18983b 0x18ea0aac15510e5 0x13cc6644c1f89e6))) (q (q (w 0x30c60fc8b5a9853 0x163a282c5050bf1 0x2d343018c35822a 0x180a61bc38b0a0a) (w 0x2d342c746ad8d5a 0x255c31e4c3f8b0a 0x278e12c89e292af 0x12ee1fb84eb0975)) (q (w 0xdda620caa30a75 0x2a8c29e43778286 0x312636888cc988f 0x18f2628c11b1545) (w 0x3440094c5589da 0x58c00940d181a6 0x67c118875681a7 0xc042734c5984ce)))) (q (q (q (w 0x163408a860098bf 0x316662c826a98c7 0x319e2b784b10ad1 0x31ce12181b31491) (w 0x2e42464c4b11191 0x18ea63ac8130082 0x106c33547cf8f9e 0x106c3364c778c76)) (q (w 0x2e7c2844c7b8c7a 0x2fcc4d5822e8a13 0x19da4d5c199020a 0x13dc276866f17a2) (w 0x235614788d4973f 0x2fce13b823f0399 0x149616583730a49 0x261263fc1b912e1))) (q (q (w 0x323e0ab8c838486 0x55c0bf4c958c9a 0x326e36f85ee9933 0x2a8a64fc05900d9) (w 0x56c1d04ca386de 0x6b41bb819710ca 0x2f9c2eb8141194b 0x2cc41048c70994f)) (q (w 0x10c41f34ca9910e 0x135416080770c4a 0x175c302820709c6 0xf9a218c88717ce) (w 0x32ae5f385d7144e 0x146c0a083970efd 0x32ac05280a707ce 0xf9a3bfcbe70bae)))))) (q (q (q (q (q (w 0x1c5c2a74ca7994e 0x4643248b31194e 0x175c21882090ae6 0xdfa653c77f17ce) (w 0x329c337437f835e 0x8c4429437f86fe 0x175c104857306fe 0x138c3bf81f317ce)) (q (w 0x13543d1437f8862 0x15cc08c81f309c6 0x2f9c2eb877f0412 0x56453d47a38862) (w 0x71411347a38f46 0x146c0118196844f 0x17bc1188157044e 0x1b7c133819f0b22))) (q (q (w 0x138c26a826b0f0a 0x8242b9811903e6 0x10c45f385d70efe 0x89e3d1837f0cee) (w 0x1354135819f0331 0x15cc08c81f309c6 0x2f9c2eb877f0412 0x326a113c2270862)) (q (w 0xdfc33b822702ae 0x15cc08c81f309aa 0x2f9c2eb877f0412 0xe3a113c8870862) (w 0xbdc31c437f85e2 0x281236fc4d5071e 0x119c430477f8816 0x175c65486488f47)))) (q (q (q (w 0x28161f3833f17ce 0x281426a837f11fd 0x2c121bfc3e7110e 0x1b7c3374a058802) (w 0x14598437f86fe 0xdfe1bf82270c92 0x1b7e08c80050ae5 0x89e218822706fe)) (q (w 0x139a1bfc7790171 0x20fc31c4431844e 0x27c04d851a94f7 0x329e072806e9937) (w 0x32a612a80350bdd 0x2772655c06313ed 0x3439049dd81ae 0x32b664384e68e43))) (q (q (w 0x20a2657c8df0c09 0x1f40e9482984b2 0x10c612a84309963 0x19d265ac4171051) (w 0xb425cfc4f3173e 0x33c4ff477d8efa 0x14c17749ff8186 0x42c57785fc996f)) (q (w 0x2bbc091855e95df 0xc3c1a3833895df 0xcf6187833c997f 0x23f219dc3490675) (w 0x330e0f781ed027e 0xd25cec3471739 0x331612a85dd01fe 0x41c07487cb0b4d))))) (q (q (q (q (w 0x17740538a8709b2 0x2c82543ccc504aa 0x27fc2ee4cc58286 0x169a4ffc5fd04aa) (w 0x331e39b84d901d2 0x17743988aa50c01 0x18c02985fd04aa 0x33362fc80610a7a)) (q (w 0xe4c1d0898913a9 0x177427184df199a 0x17f4187844104aa 0x27fc3e58cc713fe) (w 0x27fe12a85dd198e 0x1fdc666c13f1641 0xdc45778c46999f 0x177426c80cf0afe))) (q (q (w 0x1f2c08585fd04aa 0x17745438ccf006a 0x27fc3028cc704aa 0xdbc1b8844295df) (w 0xd40858a7f04aa 0x25941dc81950fee 0x184545853d01aa 0x2a1c12a85dd15de)) (q (w 0x27fc3028cc70bfa 0x3ec01a44438bf2 0x110e22185fa93ff 0x1f02068c0d11981) (w 0x1a3421b8495035e 0x32343644a7f8876 0xfe40cf81af00ee 0x136453f8b0b11f2)))) (q (q (q (w 0x132c2338c1d0bee 0x1b262ee8751100a 0x2e6410681af0009 0x2a1e2fb88f907f2) (w 0x157c0fa81fb074d 0x1dc0028bc9153e 0xa8c1698bd7035e 0x10ec3468a590bfe)) (q (w 0x12dc26c85c3150e 0x13dc302859b0bee 0x132c23384cf183a 0x7d62ee8751100a) (w 0x7ee0fa86c90c01 0x17f41648aa11275 0x23e41fc81fb12c2 0x18142fb81f514fe))) (q (q (w 0xda43a884cb183a 0x201456a8805099e 0x1df44b041f58ea2 0xb741fc8c69153a) (w 0x133c56a85f711f2 0x1a341cf8a9c83f7 0x1e420fdcad503f6 0x1a342ff839502d6)) (q (w 0x181426a84d30876 0x1804265845b15aa 0x201460e81f503f6 0x33c4a141fb8ea2) (w 0x7d40fd88f9112e 0x20142678c1d0bee 0x111430041f58ea2 0x2c2c30284890386))))))))) (q (q (q (q (q (q (q (q (w 0x134c22d846708c2 0x17dc402875109aa 0x2aec4fb41fb983a 0x1a0424f820d000a) (w 0x17dc0eb81fb0992 0x91c2ee817302da 0x1d4460e8af70bfe 0xe220fdc80503ea)) (q (w 0x157c08785fb068e 0xda4340849f0412 0x1d4417885f70992 0x20140fa82510afe) (w 0x1802169c1fb0b86 0x26d424481391482 0x118424a8b0b0c0a 0x7ec2e182d308ce))) (q (q (w 0x2bdc21c85ff078a 0x13540b68173048e 0x17dc0fa8c1d09ae 0x7d43bf8751100a) (w 0x7d627d8805183a 0x30720fdc05313ed 0x7d640281f50816 0xb42169cc930175)) (q (w 0x28a44fb43a785b2 0x8d410d4445835e 0x1b2604c89948b37 0x1e923a8c3cd08a1) (w 0x8d43c4477d93a2 0x1e461248c568f13 0xb423d2c1c30439 0x1a6430f4805801a)))) (q (q (q (w 0x24ee48385ea912f 0xf344dac4511141 0x6bc34385ac9453 0x22dc582854316ea) (w 0x1e8c0fa85f90816 0x31c40f983cd08a2 0x29fe06b8cb88f47 0x2942543c47f09cd)) (q (w 0x1cdc03b4a5187fa 0x2a8667985ac953f 0x8c41238c150bc5 0x15942c2810d059a) (w 0xf4c0f982091626 0x102c306849b093e 0x2f0c56285ac9577 0x6bc5244aef931e))) (q (q (w 0x178c1238aa11793 0xebc31c8aef188a 0x183455d8461073e 0x2a8412d8b609543) (w 0x18e41d78c450bc6 0x2aec230839f15de 0x96e0fa87a30bf2 0x22c16682470399)) (q (w 0x96c230845308aa 0x17e412b84e6875f 0x1e8c12d85c917c6 0x14144314aa183ea) (w 0xf4c1b48b130efe 0x1d2c2308ad5114e 0xff40fa860d073e 0x2bbc3d18aa1131e))))) (q (q (q (q (w 0x12b2550c7a31542 0x91c3b04abb94c2 0x2aec1cf8b1395aa 0x2a843d1825b07fa) (w 0xe8c1d78b609577 0xebe3d18aa11576 0x115453081c70ec1 0x3204256845588c2)) (q (w 0xe7c2028b128f47 0x11523d1cc810f46 0x1e8c64084ad0736 0x12b6320866488ab) (w 0xef2320c16518b1 0xe9a15ac8a1056a 0x25844c08c690086 0x1ac635885f88f47))) (q (q (w 0x2286505839b0cfd 0xfc2530c15b0625 0x1cec2d7818902a6 0x10540fa842d07ea) (w 0x1914164801705f6 0xedc0cb41898596 0x65c1db8936885b 0x9239dc165035e)) (q (w 0x257a4c5c0171316 0x27640844aa1847e 0x18453e885d0336 0x17ec08a8587019e) (w 0x42c308898b1542 0x2a842fd49d9836a 0x27642b3810b0232 0x9f4103883c93b3)))) (q (q (q (w 0x276400b802512be 0x159a41ec10b036a 0x161c13e8205021e 0x5c012812d037a) (w 0x42c01c495f8216 0x4542fd495f92be 0x464002856693b3 0x20f64af85fb107a)) (q (w 0x1dc2b381b11315 0x95401282c1021e 0x13ac09685870bca 0x191c08583570c9a) (w 0x219c31f412d907a 0x42c01c812c86af 0x1f2a096c9d90073 0x159c00280cf00c2))) (q (q (w 0x17ec09685870232 0x1201cc039002e 0x17ec2c3812d9842 0x151408d81130dde) (w 0x8405c40398072 0xb403a807301be 0x16c5d886e68043 0x191424185d280b7)) (q (w 0x179601c893081bf 0x135400288430acd 0xe42e5818109c6 0x6bc43188328ddf) (w 0x1e442c3483d8072 0xda41b783710c9a 0x1e4441e8c2a8f23 0x135401c8a710c5e)))))) (q (q (q (q (q (w 0x138c37780770d8a 0x172c5f38399004a 0x8fc0d587568ddf 0x210e308883d82ae) (w 0x1e4455188c50a89 0x135401c8a710c5e 0x9436285cb17ce 0x1bbe37785fb10c7)) (q (w 0x1282498c00506a5 0x2dfc538495f841a 0x161c3a3830301be 0x8c4122817b048e) (w 0xddc0ab8a7300b6 0x1bbc0cf81a90a8a 0x172c5f388430bf6 0x2f2202dc0250732))) (q (q (w 0x2766308898b95ee 0xe644ec805b0c8d 0x17ea02dc0250d8a 0x69c2a281a5118a) (w 0x9402d80770dde 0x218c10641a789c6 0x1134430849d12ea 0x2bdc0b8840d0452)) (q (w 0x191c3a68bbb160a 0x1b141cc8611034e 0x942e58be70902 0x16e02d86ef033e) (w 0x104412389030c99 0x69e42181f50c8a 0x2cd40d3839b14c1 0x69e012805b1086)))) (q (q (q (w 0x30ea206c4a51051 0x1bbe121864d094a 0x1bbc0fa89e30bf5 0x16bc20b85cf0c8a) (w 0xe411881a715a2 0x18ba0d3c02500b6 0x13dc46345cf96e2 0x2b4402d86450c7e)) (q (w 0x2fca377c5af082e 0x8a45018ba3092a 0xe6c0af8a7512d2 0x1bbe0d380250dde) (w 0x25a449084631619 0x20a61cd815f14ea 0x313a206c4170819 0x1844421c72b12ea))) (q (q (w 0x25d4106486388c2 0x2b5417088630bca 0x1034326846118ae 0x17ec0d288290c8a) (w 0x2b442d786ef03ea 0x69c02d8611004a 0x19142e7864c85c3 0x15143a3840d95aa)) (q (w 0x24540cf81ad02ee 0xb844368bb102ae 0x69e0128611034e 0x2b1a170c05b09cd) (w 0x2b4407f8101198a 0x173e0128b35006a 0x13c402d88c70c7d 0x173c32284110c96))))) (q (q (q (q (w 0x2c7c14a45cf834e 0x13c401c862f000a 0x228a0d3c1a70c96 0x1d1c14ac17b02ee) (w 0x942e781a702ca 0xe43878c58834f 0x17ec59a81f502ae 0x173e0128611107a)) (q (w 0x5dc2a283ed0819 0x2af40cf8173035a 0x69c01281570b9e 0x18fc52f8518881b) (w 0x7d459a822915fa 0x16c308883d02e6 0xe8c0b286430826 0x2af40d3840d004a))) (q (q (w 0x9420683a302ca 0x1e44325440d834e 0xe40fb89631076 0x173e0938aea8a33) (w 0x159c2a285190bf6 0x18bc31f800500aa 0x14662e580250b5e 0x16c2f2c9090c7d)) (q (w 0x16bc20b8ad109ee 0x146628c86ef8c92 0x2d623c8c9750e55 0x6943e148298072) (w 0x173c2d785cb0bf6 0x14643fc8519004a 0x105c56885cb0276 0x69c37745198b5e)))) (q (q (q (w 0x16ba28cc5190c86 0x173e28c81f31052 0x7cc0d3883b0c85 0x18fa377c64b0ace) (w 0x13c43778649122e 0x146420b8ad10c96 0x261228cc5af000a 0x5ac377c17715aa)) (q (w 0x139c0af81d08ff3 0x90c02d8ad5130a 0x250c3f44829804a 0xcfc0d38c5708c2) (w 0x20a40b887171906 0x15143fc880109ee 0x17ec1218519118a 0x109401c80250b9e))) (q (q (w 0x69e2d7841715a2 0x16bc20b8ad105c1 0x14660d3864d09d6 0x2be28c81a7015d) (w 0x69e057840d0c91 0x7d402d84150bc9 0x10360d3862f166a 0x1914255841105c1)) (q (w 0xe41bc89bc85c3 0x4842c38c9509ee 0x110401a81270a8a 0x13dc1708025015e) (w 0x27ba0d3c1a7081a 0x672170c70b01f6 0x8fc17044ab998a 0x103401280af034e))))))) (q (q (q (q (q (q (w 0x69e0b287b6815f 0x2bc323861118e5 0x236431742e1804a 0x69c0e8864500b6) (w 0x13cc01280af0c8e 0x139a170c2e1166a 0x7d402d840d923e 0x2bc3238bd1166a)) (q (w 0x744170864b1316 0x191c0128611034e 0x25cc43041a7815e 0x74632583cd0c22) (w 0x184424b89791269 0x25cc63842e18c96 0x69c30881d105c2 0x2bc323864b079a))) (q (q (w 0xb86601843883a3 0x67c0d987b50bf5 0x16c387848c892f 0x1d0a28cc4e9090a) (w 0x16c28c823f10fe 0x191c012864d09d2 0xad421e44e9815e 0x191c30884e9078a)) (q (w 0x172c01c8497015e 0x1e1221ec0af0c8e 0x121401c85fb0e1e 0x125e662819a890b) (w 0x69c0e8871f0879 0x10f60d98abc83a3 0x298c55e81650819 0x9402d81f5166a)))) (q (q (q (w 0x7440d38a8f015e 0x69c0ab843c834f 0x7440578647004a 0xe8439d839e834f) (w 0x2bc3238025034e 0x1ba44d78c70834f 0x10360fc882683a3 0x319221ec5b30a89)) (q (w 0x69c2d78ad100b6 0x13a65518544834f 0x69e3248c01034d 0x19345e884f30c95) (w 0x7d4057864709da 0x1410841a7834e 0x90c3088bc9177a 0x2bc3238bd1004a))) (q (q (w 0x23cc585843c8a33 0x192c38780390c22 0x2f2456a84650b5e 0x1844123840b059a) (w 0x69c05786470b96 0x17ec59a81f5004a 0x12945a0443d8a32 0x193401c87848a33)) (q (w 0x16ce12285870bf6 0x1c3c24f833f109d 0x9142c385b303e6 0x10f432684ed0072) (w 0x16ce012823f004a 0x942d9823f1669 0x2b4428c85ae8b67 0x91424285868b9f))))) (q (q (q (q (w 0x943a6864b047e 0x121621e864d015e 0x10f4237829f07ad 0xf5e24283ab0b66) (w 0x5cc3c082d712e1 0xf5c1e984630546 0x2bc32386110c8a 0x16c28c85b3034e)) (q (w 0xf5e21e864d09da 0x6bc28cc1571579 0x191c1eb80770bcb 0x12141d58025015e) (w 0x9043d6858687af 0x16cc22d83d7166a 0x10f432680250462 0x121607d886c87af))) (q (q (w 0xf5c012803515a2 0x16c51983568b67 0x16cc21e864d09da 0x1c2e1cd89ce86af) (w 0x108420e86430c8a 0xd5c5e480768e1f 0x9405786470c22 0x19121abc5b307ae)) (q (w 0x108435143d79206 0x1a8e0578a628b67 0x10f432684ed0b9e 0x190a2e7c64500b6) (w 0x1a8c1ab81a71336 0x1ee42a245cf8b9e 0x16bc2e781bb0f86 0x191c2e5819f0d46)))) (q (q (q (w 0x10041eb45cf815e 0x1934276805b0e1e 0x172c12f8025087a 0x2bc3238439034e) (w 0xb8202dc5cf06ae 0x18441ab81a782ae 0x16bc2e780af0c8e 0x1702012c02500b6)) (q (w 0x67202dc255006a 0xb2c3d340af8296 0xd5e593857a85c3 0xf5e2bd810f0ab5) (w 0x7d221ec30b066d 0xe6c1da45cb8df6 0x5cc0b689aa8b9f 0x4fc4e146a38c46))) (q (q (w 0x4fc59286a30c46 0x2a0a387c5090d47 0x261c28f871780ca 0x2bca351c70f0d46) (w 0x294053851f164a 0x1c7e35181e50d46 0x2f9239dc1631181 0x1c3c38f86a30c46)) (q (w 0x1c3e205876e8d47 0x2fba275c4eb0d29 0x2dcc0d58157047e 0x1c7e4e5855c8d2b) (w 0x22ea3a6c12915fd 0x260428047858552 0xbaa3d3c59f0a1a 0xb641c082eb8492)))))) (q (q (q (q (q (w 0x101426583f10656 0x1434280824702be 0x28b2280c7a70b3e 0xfc5bc450d800a) (w 0x1eb612488e28f4f 0xfaa3dcc1690979 0xc9451b43eb874e 0x37606e8ca68f87)) (q (w 0x18f2097c12f00e9 0x1a041ba47e99062 0xa7c1618cd686eb 0x209e0e38ba907aa) (w 0x225a414c1af032d 0x1d6c534841907fa 0x32fc379475b8a2e 0x71c04b851b08f6))) (q (q (w 0x218e5258857038a 0x14ca43fc50109cd 0x11ec1134897868e 0xcf2463c4e71147) (w 0x29c431433d8552 0x2fd45328b9a90c7 0xb3e167804691c7 0x22fc21d40fd81fa)) (q (w 0x5cc07e88f3993e 0x35c15084bd02f6 0x29bc00380a104ba 0xe7c5d4886302ba) (w 0x3f60e381e503a2 0x139c12cc2590885 0x3f40bc822c9207 0xf4c06b80a106a6)))) (q (q (q (w 0x7945d4886302ba 0x5f421d40fd838e 0x9644e0417d82ea 0x5cc25e491598f2) (w 0x23ca25ec86302ba 0x5f425e822d02f6 0x97406b8131117e 0x5741d880070142)) (q (w 0x2e6c0e38ba910c6 0x5f60f280fd093e 0x976122804d11c5 0x35c02c804b059d) (w 0xa8412e817d02ba 0x29bc07e849f1736 0x71c0e8839f02ba 0x29fc43180d703ca))) (q (q (w 0x7d4481404b90c6 0x5f61f3850101fb 0x79453f8865104d 0x218c025800703d2) (w 0x16e20e8c1c70742 0x265212ec1f51206 0x16c42d78077122a 0xe44f142cf8b76)) (q (w 0x8c42808cb51146 0xb3e16781f50f72 0x1d042d3841701f9 0x972167c501059e) (w 0x191c2dc88a3190e 0xe5c4938501059e 0x7a404b81c703a2 0x218c06b80a10096))))) (q (q (q (q (w 0x746451887e8097 0x24a12ec4f70581 0x3c424f80b10652 0x2c60e288e301e6) (w 0x325a135c67b04d5 0xfc57b81090216 0x7d44a783f1073e 0x574116880b10b2)) (q (w 0x2b32167c25901ae 0xec60fa8077122a 0x30ca25ec7d301f9 0xf9c326864515ee) (w 0x12f611884bd1146 0xe7c0f9840303dd 0x3a425e894f059e 0x5cc4d580050762))) (q (q (w 0x57442c822d1596 0x140406b800f0096 0x5743fe81f5038e 0x232429842cf81ae) (w 0x1bcc34c8403861e 0x13443b5851b0dce 0x202c10480050f3a 0x2fdc14c83068b73)) (q (w 0x3f41d8467b9986 0xfe421d898f0cf6 0xe7c41383e714de 0x2b2c2dc880b0a02) (w 0xb3c5c7822d02e6 0x19ee02581c7038a 0x20ac1d886990979 0x202c280867b144e)))) (q (q (q (w 0x8b40b98acb0b72 0x71402582cf171e 0x69461a44bd838e 0x8c457b826704ca) (w 0x9941f38aec84cb 0x65c1d880e904b2 0x16e425e81f303c6 0x8b45c781731596)) (q (w 0x71c28082cf038a 0x203c2b4426583ea 0x263c0be43b18c7e 0x12f6441857882fb) (w 0x1dc2d885bb0b5e 0x27dc0f188ac8b73 0x5f42dc81c7033a 0xb3c0e3839f076a))) (q (q (w 0x99406781050186 0x1b7c4848a2c82fb 0x22a407482590846 0x7d428280391146) (w 0x2cc4494467b800a 0x30b234cc81f0ae6 0x19342c3862f047a 0x1b7c34c83b08dbf)) (q (w 0x19ec2dc80e904b2 0x2b2c0be875d000a 0x99406180cf020a 0x5f60fa81c70a02) (w 0xe2c59788d71659 0xb8432142659146 0x192431786df0c8a 0x3a412c83b104ca)))))))) (q (q (q (q (q (q (q (w 0xe2a170cacb03ea 0xb8403b85b9922a 0xb86565800503ea 0x2e54451825911ad) (w 0x143428280391152 0xb8600281f505c2 0xec413284e90c5d 0x22fc21d826a84cb)) (q (w 0x2c407981f30126 0x3a412c826506d2 0x47c08581f5038e 0x14da049c1c5065a) (w 0x16c42d685bf1946 0xcb4085811f0126 0x5ac0af800505c2 0x8940ab817102de))) (q (q (w 0x7d40be8153043e 0x2c62049c1c7038a 0x24e04982070622 0x123a058c23f0e31) (w 0x221c16085bd124a 0x7cc1038b11163e 0x1a5400281c70162 0x324407d88f08163)) (q (w 0x81c188895a81e7 0x2c611f80b101e6 0x2b4a079c16507d9 0x98c11f822901f6) (w 0x13cc1c540b18162 0x5f4085870c82fb 0xda45998205163e 0x6620bec24d099e)))) (q (q (q (w 0x1c340d581710202 0xe2a0bec17d04c7 0xda4386810b0ee6 0x93413184cf163e) (w 0xe02132cb33040a 0xcac13288b91196 0x93413184cb099e 0x5f60be86290356)) (q (w 0x2c4432c81250431 0x866093810b02fa 0x2c7c131c2050df5 0x164c33c8b11109e) (w 0x8140d88a0084cb 0x43c08985750aa2 0x30e42c9821904ca 0x42c131420582fa))) (q (q (w 0x1843e28bea8433 0x42c10c873904c7 0x8665db810b185e 0x242a132c67f17b5) (w 0x4043e2426b8162 0x6ac13e827705c3 0xdbc135838a8623 0x5f410c8b110be6)) (q (w 0x992135c0b1176e 0x65c59181410d7e 0x6ac13d816d02f6 0x99409087c884cb) (w 0x814588812b163a 0x6ac0be80b10c9e 0x2edc10c826b04aa 0x5b45c3412b8162))))) (q (q (q (q (w 0x6ac0a08ac7032e 0x252c50a86548433 0x196c32884e709d6 0x2c4410c8b6b0c9e) (w 0x2c40be82050256 0xbdc596417d8302 0x8661038310840b 0x4ac2f3417d82fa)) (q (w 0x5f412a81810162 0xac4273412b8432 0x86608381ee82fb 0x2832132c1b71401) (w 0x18dc0f7819f00aa 0x1cf407f89670a9a 0x135c12e845f049a 0x2edc16085cb09b2))) (q (q (w 0x97610380b10256 0x1cbc56589e90711 0x9745de82650242 0xb0427685cb0216) (w 0x140588bb7040e 0x2c4416042078256 0x976058812b176e 0x10ec26788cb060d)) (q (w 0x2f7c12e840b07f2 0x93412e42658372 0xb0212ec20704ca 0x4ac5db825d0ee6) (w 0xafa058c2070162 0x2f4462a412b861e 0xd341064207983e 0x22dc23188e70dd2)))) (q (q (q (w 0x996401838a84bb 0x5044328a4713f5 0xac63a8862284d7 0x31c4193877906a5) (w 0x200c42843118dd2 0x5c43ab43278aba 0x75c1218c8f15aa 0xe32196c2570886)) (q (w 0x13640d5832d0dda 0x42c12a85e30c1a 0x2fc409384690242 0xcb612b844303ae) (w 0x3e407b8cc50d41 0xcb4354838e81ef 0x49c08584d908d2 0x110c0eb8bf1024a))) (q (q (w 0x2654318432d84ae 0x2cb431c8099069b 0x3e43b583b9004a 0x1594572823f00ca) (w 0x29f40eb8bf1024a 0x178c12b84430366 0x97c2d6832d04aa 0x30c06784bc865b)) (q (w 0x26521d8c2550b4a 0xb021dcc04b133e 0x16b42e4825909b2 0xcb42e442c1865a) (w 0x123e66686a0865b 0x354009813f14ad 0xcb412a85e30c1a 0x178c16087cb0582)))))) (q (q (q (q (q (w 0x65411744bd84aa 0x7c412a85e30582 0x9542f180d5038a 0x12f4032876b065a) (w 0x2c8428444bd8582 0x60425e80070e66 0x12f612a85e30582 0x9542f181630339)) (q (w 0x29c052876b0e66 0xb040c0832d097a 0x1dac06b8163143a 0x178c25e80a7014a) (w 0xb0612a82c1065a 0x7ba196c4610b55 0xa43fb404b8096 0x8c137402b8056))) (q (q (w 0x144414688188047 0x12f643b826f8026 0xc62025c04b03d5 0x1cec3fd44e9848e) (w 0x31d430f88c089d7 0x24643fb45098b3e 0x13a463a88130a12 0x31d425e44e98b3e)) (q (w 0x1fec0538734897b 0x13a627484b10b3e 0x13a4053816d0979 0xd1440644bd8b3e) (w 0x2dbc06b891889d3 0x12f62cf84bd0fee 0x142629d84b30a95 0x2faa25ec4bd0d71)))) (q (q (q (w 0x12c4631450d849e 0x169635c87ad181e 0x16941218ad3178d 0x169618c86b90216) (w 0x7d22d6cb9f03e9 0x118422945cb8162 0xebe5e883ae88a7 0x2eda103c20703e9)) (q (w 0x3c3904623848e 0x1a560ac8caa8cf7 0x26f22d9c25f0b65 0x2c3ad469989ee) (w 0x3a62e580e88d53 0xb022e5c9bb0581 0x9543ca46df954a 0x52600481488ddb))) (q (q (w 0x3ca37dcaef0cfd 0x1d444c54295852a 0x1c8654982c08e33 0xb02399c8790581) (w 0x114415a473b961e 0x1d5e23a8bda856b 0x1bf2010c1290041 0x5cc3fc412988fe)) (q (w 0x9763a8825c8dfb 0xb023adc84b0581 0x13c4119479591a2 0x109e27d84268467) (w 0x23ba157c1f5055d 0x7d461b44f1842a 0x1a6e12a869a8f3b 0x27da27ac4f509cd))))) (q (q (q (q (w 0x1b660ad84010db2 0x1aa23e4c1650331 0x18c375400f801e 0x1bae0d689b08d53) (w 0x13c2157c443055d 0x286c10b44f184aa 0x8a457c82168ff3 0xc243f94813978e)) (q (w 0xc041a481fd0672 0x134c111817115aa 0x205c04c859f09b6 0x204c18c8c67097a) (w 0x137c18c85a509a6 0x88e63384bd102e 0x8ac11882430ff1 0x134c63388170446))) (q (q (w 0xc642d284bd09be 0xc6412382288447 0x88e111800502ae 0xc2630e84b30bbd) (w 0x187a111c2230d71 0x133219cc6150962 0x6a427c4349848e 0x12f411180248967)) (q (w 0x12f40e386b889f3 0x16960d58b68897b 0x1532278c41509e1 0x29b42c747f380aa) (w 0xe3c40e872e8ff3 0x209e440861e9027 0x2edc44481c10bc2 0x152444686329097)))) (q (q (q (w 0x139c3e8847f0bd2 0x2ed44258b0b002e 0x118c53780e9026e 0x5b411881f515fa) (w 0x1adc0bd81730876 0x2bdc44487c1176e 0x254c49841378162 0x3b40218b788c67)) (q (w 0x1a74194838f0216 0x7d431983a307e2 0x1a0419f80b105e2 0x5cc21d817902da) (w 0x2bdc3e0825302f6 0xf4c09b849f0162 0x17841f78826826f 0x2edc09b828f0516))) (q (q (w 0x22240e0816d0462 0x2224049817b15ee 0x1f541c5409395ee 0x24c21c4137871e) (w 0xdd2049c17b02e6 0x118439588a711aa 0x5cc04982470f82 0x1daa049c17b15ee)) (q (w 0x18441f7c51705da 0xbc402988fb0026 0x65c57b8695027e 0x24c21d816d13ee) (w 0x2902319c17302f6 0x14c4534851b0ee2 0x4e4052869d8a2e 0x5b434a8197027e))))))) (q (q (q (w 0x3cc0b98439078a 0x2bdc1cf817b0126 0xb3c34e47718c66 0x3cc3b881ed038a) (w 0x65c09f8139048e 0x24c21c83c502da 0x18cc1cf817b02e6 0x23dc5f042cf95ee)) (q (w 0x94c12d82ed0bd2 0x2dc465835301da 0x5c08088bf060e 0x2bdc11880b117ee) (w 0x1ac02983f902f2 0x10ec178816d13ee 0x7040bd81730126 0xb3c0e9807d010e))) (q (q (w 0x94e319859f03da 0xfba12dc7a707e1 0x14c0318a4b014a 0x96c12982f1027e) (w 0x2bdc0bd89f70876 0x5cc0b68093032e 0x194c5dc86308127 0x156448a899284a7)) (q (w 0x96e0fa80770b4e 0xcc08582670ed9 0x7d45bc8307000e 0xbc4150829f0162) (w 0x338f4e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1425561),(7,1139537162649354351),(10,119309226336310),(11,12886425686),(12,562985691508981786),(16,534852967607865303783185719431),(17,1094477526070321287),(18,1491030),(21,1094484123408851079),(25,35394934914039519115232766908367863864),(26,102816552321087),(27,122407096840672632358789126),(28,704545),(30,106115221553305),(34,129758144512204),(37,1121499123901980838),(45,100066296062006),(51,139104396075234),(53,14026924169),(59,11677450286),(60,65289816507427531120648328),(66,4722915986902551584815),(73,1121528811051483319),(78,128655343706190),(81,105563586011200),(86,138548129783824),(87,8486322025257252274310),(88,1581239),(104,73450914385105060206190726),(105,7158178969948368552070),(110,66800826086393288456257672),(111,128655075237994),(116,12281446447),(121,1062978719843836079),(123,71032915140390866218344511),(126,864758206584176687),(136,8633945489401927565418),(148,4722915978654872363070),(149,4243233078744281964594),(150,12953297049),(151,62871263855890825760309384),(153,1139543212648169648),(154,194621209362531),(155,9297861653864911667232),(158,8375371309099063795754),(164,8486344547653704138899),(166,75263491412736369298186390),(167,134156727894228),(168,4464643547224429158422),(170,3948044634570407501871),(190,74962330076136975482339390),(193,133606435250378),(194,138554169442397),(196,31903764036454275558433567751264149518),(197,1085496716571312273),(199,132506721951920),(200,1040455770549117063),(208,4058639516323945988113),(211,8892375585306732527791),(232,1089941485950525502),(234,1427417854162581457445396562946634865632149570),(236,1085497268072161446),(240,35666521677843004056191001),(250,1572993),(253,132502896590863),(255,1085473625686122641),(257,508956790973792285),(258,83570467741777),(259,16174293070),(267,128655746359360),(268,101167352037519),(269,481918149437243418),(270,549471593488007194),(272,16643973198),(273,128654806835287),(275,16241320050),(281,4464621029225822289967),(285,4501500997777259741239),(297,8633940996795402772527),(298,516155),(300,12885418031),(301,864786796167954478),(302,75264598474125005643235473),(305,106114617442449),(306,6862873412938232184864),(308,139104463233217),(309,127008761110703),(311,8965959893568273334406),(330,129207784399023),(342,1139516821147566234),(343,9150449851752139046976),(344,136904701403248),(346,127558852821201),(348,116560246276245),(351,4243233078744013488178),(352,639039),(354,55616491349509745386061958),(358,139104597450940),(360,13691871370),(361,606655908033303576105819775126),(362,50032745603101),(365,8670987644720930898090),(368,12685009057),(373,139100771664029),(374,463918595744325646),(384,136355146326136),(385,138550679928951),(388,128655343706179),(389,2028466291749516060052333485178886),(390,8929066404872709161106),(392,9187564043223495475352),(393,129207784415402),(394,16242082003),(395,14228807826),(396,16913350779),(397,7084391993652456505407),(403,56220658953751253811150903),(406,1139547611231387825),(412,15705071739),(413,4464643538427194843158),(414,35667554893689309088047126),(416,549504033107746875),(417,576529477887721504),(420,139104597278907),(421,1116994972370542650),(422,517962341498339350),(423,9335174031757284933784),(426,16644776088),(427,6715317454405429059638),(430,1099011914909302966),(434,414381198463688730),(435,4501523517975896342554),(442,1085489020795371696),(443,1040428282691068039),(447,596747853951963501626255376520),(456,70729023455985529799565326),(459,129204361674891),(460,15436529783),(462,136902150979737),(463,16242229475),(464,16242262243),(465,15705358563),(466,132506990485703),(467,14832722058),(470,35667370430758769427931215),(471,1139547611097399374),(472,52593992161863209826377774),(474,129207784259722),(476,254561620178247718449710050632291886243862),(477,549504033107746878),(484,74960964809927532383223956),(485,626470506366937841476809498769),(491,819740904289386529),(494,133050571571281),(495,15906709713),(496,133056611369071),(499,16242229367),(501,1062978719844114570),(505,1058470170803527855),(509,133051376918556),(511,8855491099955487432747),(513,4746445367458847232324928822501455),(515,129206375235754),(516,76473450376141908490027165),(518,4464404833902378016800),(531,302093037066671931799896522784),(532,1135012665119735840),(534,8597223194668955984042),(536,8928800659505587011643),(537,4353895520541424082966),(542,160629894382547443879281153818676974141446),(545,12885426239),(546,132506721837198),(547,11745411207),(549,69518990556991509095972892),(551,1094503916228755635),(552,15571148995),(553,1139547611231699154),(554,139104932028494),(559,16913399937),(564,16107307089),(568,9298212957725321977899),(572,139104597401793),(578,103366643802273),(579,1094503917570801798),(580,9335137998011658223760),(581,136355079987412),(583,71031291808897980530016319),(585,1080969473886650401),(587,69822365957758153963716671),(588,102266796621887),(593,138554706968699),(597,69822365953251805557276735),(598,138553901146214),(599,1089973374069727248),(601,4169256928722756567057),(605,4612235521361185693788),(606,133606367748219),(607,106115422683169),(611,134706416558269),(616,7158165463547801387146),(628,545000433883209784),(629,73449401720563069046964375),(631,100067236380735),(632,8928800657306496393275),(634,4501550554418610970686),(636,15704932475),(638,14351864145614343323654),(639,563012083009683516),(640,1982587),(641,102264782938136),(642,105563585888289),(643,139101174431901),(644,1053944577050763280),(645,783706608773414958),(646,9334921792243121758353),(647,1121496924475826326),(648,124804368777350),(649,12953264191),(650,121510599155912),(651,1035908187906162790),(652,1035930730847666351),(653,1089951383434608754),(654,3800470679781707800623),(655,1080944184179867760),(657,111608014168134),(658,4612167953620597694493),(659,15436013658),(660,138555109081181),(661,136352328261695),(662,864793943195303969),(663,1116972981198831736),(664,1053922586415644778),(672,657604719695413264),(705,1117024664487215270),(715,106115422896285),(716,85771571175457),(717,3947895998188034957338),(719,16242262139),(720,292768064666533936),(722,106114617442446),(725,139104597016753),(726,16241401970),(729,463901001410535466),(732,58034859493057369588883488),(741,481935192135802906),(743,1094503917570834570),(754,1085493966584332463),(785,139100905914414),(800,4766846634117124281080467765526560),(807,16912957563),(829,96768768565387),(830,62127709175878),(831,16108011631),(832,121510599205058),(833,544997684231815238),(834,562998336161054749),(835,4722659247634904252433),(836,35667370426252419142180911),(837,1135043456009175133),(838,1121528814205984976),(839,105565330817087),(840,6863013050368828457018),(841,102266796204086),(842,16174669963),(843,544971292731129894),(844,62128581246993),(845,3712052378170168827653900531400730),(847,138548934844507),(848,1058448728514674830),(849,1080966727188471920),(850,606627495841284146276619214903),(851,828762948495417479),(852,12550791307),(853,131951865233501),(854,8855301932278463569979),(855,9335142504913780211913),(856,1116998272918601785),(857,576509136183959569),(858,562985691509096496),(859,105565599940671),(860,15704998011),(861,102266795728959),(862,15436030071),(863,16644882551),(864,481935743771074586),(865,136351656632407),(866,16644489335),(867,12953297041),(868,4243161012903638130713),(869,102266258858047),(870,576527278596030496),(871,1139543212648169617),(872,8965991420966902775942),(873,4243192539750297198647),(874,109962371203209),(875,134156727894237),(876,132506923163787),(877,1062978716488294539),(878,16980541611),(879,481935192135704590),(880,1139543212648366288),(881,1139547611231568050),(882,139104395731101),(883,80273610948694),(884,1121530463808970936),(885,6457081085311338004614),(886,481917598876090382),(887,76473745415953549154984106),(888,9150269686876725805088),(889,80273610948698),(890,1134987379708313724),(891,864771402066083904),(892,837749804301860922),(893,126459004706894),(894,1139547607473242289),(895,139102986444960),(896,1040432131049119914),(897,1085497268072161425),(898,85767141728281),(899,105565331054656),(900,84122774093878),(901,1094507216374653115),(902,139101174358176),(903,1139547061341700272),(904,85772108152865),(905,1040432131183337622),(906,136351656386614),(907,102816082608263),(908,1121528813870080175),(909,12953550993),(910,14315123807345938333762),(911,56220658998787250755944480),(912,463924643527909414),(913,136351925067834),(914,105560700477504),(915,131954281144384),(916,58639839069356077190865030),(917,1139547611231617208),(918,1139516821147631770),(919,138548666663001),(920,1058470169796796554),(921,463919145969770518),(922,102814740168794),(923,105565331505215),(924,85772108693537),(925,4464575984432314523670),(926,16980123793),(927,138553901154423),(928,133053792837696),(929,1085473625686343855),(930,1139547611231699122),(931,1094504467595583658),(932,9298280537558256320614),(933,1139547611231748312),(934,65289410557456870878118033),(935,1139543210634641553),(936,136905372786883),(937,136351656714294),(938,1121524411997741135),(939,549505682375368766),(940,139104395731104),(941,837736055506984977),(942,1040432130981970062),(943,1134992872366907451),(944,12483256398),(945,105564794118208),(946,15503745190),(947,1035911484024758359),(948,15435948118),(949,80273610948686),(951,1117025214578606256),(953,16644964481),(954,102816686727315),(955,16643973210),(956,132505715417264),(957,131957100232815),(958,1116998272919207993),(959,139104395854013),(960,15772238013),(961,131957099815024),(962,463918595677020185),(963,563014831990071358),(964,4243043903368260198426),(965,102265051635847),(966,136349911801884),(967,103366643761203),(968,76473745663660875314561177),(969,35667554709024130031992854),(970,481935193411149850),(971,136355885326525),(972,30575793745681680264998916001652392071),(973,131953878589552),(974,594269253052257689181245603902),(975,79170877382671),(976,571996609764109536384279568406),(977,139103993028785),(978,4501523500381562552346),(979,14027415695),(980,102265051127866),(981,132506990280809),(982,139100771729565),(983,129207784136843),(984,1085497266260017296),(985,129207784038539),(986,544971292731113504),(987,1139543212648317098),(988,129205234262155),(989,1080949682677350433),(990,517946396499173414),(991,12416393279),(993,9335151501116710551708),(994,12685009038),(995,1085497268072218825),(996,1058448728581857422),(997,102816082509966),(998,35666521691354353029759001),(999,1135043461780512846),(1001,15704383535),(1003,5571448169104866164774),(1004,563012083009585200),(1005,7084252354570109820987),(1006,131951596798041),(1007,132505111371936),(1008,128653061865561),(1009,121510196502728),(1010,9298280542513307254996),(1011,4280162589091381600311),(1012,1134975283402194958),(1013,4612167954171159003215),(1014,8486326530506415587462),(1015,684627416971264024),(1016,131956831346800),(1017,8855085735304879267855),(1018,9150454358654328242328),(1019,1094477526070509718),(1020,8855139765306268057628),(1021,1094477526070542490),(1022,106115422830746),(1023,126454307151900),(1024,106115489988765),(1025,102264782659642),(1026,13691871379),(1027,14564253830),(1028,134700644655253),(1029,15906332826),(1030,545000433883217976),(1031,576511335677034521),(1032,553993337540182041),(1033,5111543592582291467145629917495328),(1034,85772108242972),(1035,128655075270710),(1036,1094498968359362743),(1037,601692661014597148005957599258),(1038,563017031550353470),(1039,4501523518525920698394),(1040,4243165518152532975645),(1041,127007620407462),(1042,16980541660),(1044,132502896591014),(1045,8523269561548874596490),(1046,4868164588112562001735919019425854),(1047,100063276326966),(1048,62127709175822),(1049,1121528813870252208),(1050,601696894284350887331099623488),(1051,8523269556600267137170),(1052,58639691477383589701820561),(1053,544997684231471129),(1054,106665581437103),(1055,4722915986900672561199),(1056,132506721984672),(1057,626472924513779033954521202872),(1058,563014831989858363),(1059,6493974576207536177288),(1060,1116971880478531599),(1062,130306155282576),(1065,292768064666533913),(1066,693638465322098830),(1067,100615448510488),(1068,12550643851),(1069,562999985160208413),(1070,86321931640974),(1071,562985691509096473),(1072,1121530463808970968),(1074,127008760971398),(1075,4722929497701635285054),(1076,1139547611231772860),(1077,8670811983991209574535),(1078,103366643802266),(1079,3948067152569081397327),(1080,54103895071279337860964374),(1081,481939042305957930),(1082,576511335744413721),(1085,463918595676954641),(1086,1121530462130856089),(1087,1089941486487584830),(1090,109413756493959),(1091,16644980855),(1093,8634098644228005576842),(1095,116009685147786),(1096,517963990832963654),(1097,3837386685927263756335),(1098,576511335677304857),(1099,684626314170916880),(1100,576522880885129295),(1101,68725584363552),(1102,1053928085114634303),(1103,563017029738184778),(1104,133606770761839),(1105,16241320023),(1106,4722659249834531618863),(1109,9335174029561080512725),(1111,1099011915513651410),(1112,138555110088899),(1113,517946396499173398),(1114,35738087718941),(1115,1121528812595069073),(1116,1139543209896444061),(1117,47833453879321),(1118,4722915982503162921015),(1119,14295900304),(1120,106664910053514),(1121,128655075172406),(1122,12953542801),(1123,8928800659505318387774),(1126,12550815898),(1127,837753103238774817),(1129,4353827965996921970713),(1130,16376553667),(1131,4722897966455654572094),(1132,4722915986902551748670),(1133,1139532215182966941),(1134,4612231017210325721117),(1135,544971293200973849),(1136,837755300987248698),(1138,132506923434129),(1140,124806851911818),(1141,9335174031210683621558),(1142,47834259185689),(1146,4722915988552020377655),(1147,1035913683047768091),(1148,9335115465721481019580),(1149,133603012305043),(1150,7158178974346951868550),(1151,136905372786896),(1152,1139540462862344379),(1154,9335137998562622144688),(1155,414381199000559645),(1157,136351924822074),(1158,11745411217),(1159,824254399454986286),(1160,4722915986902954401854),(1161,4243215057748501389391),(1162,864786796168028223),(1165,508957339655839761),(1166,1040432681274704047),(1169,481935193277063238),(1172,50583440990233),(1173,106115422871712),(1174,132504104689824),(1175,138553901154415),(1177,1085464276884332678),(1179,132506923630768),(1180,1053968769125048378),(1181,70729023113683370817241117),(1182,9335169527061367455956),(1183,1062978719844114637),(1184,563016481593065532),(1185,14832705692),(1186,9335115446472846041134),(1187,139103993299101),(1188,1094477526137757862),(1190,126452226637917),(1192,1139547061341700271),(1193,133605831155925),(1194,616566985867709920896671506464),(1195,1134992873239355453),(1196,100617260572735),(1198,1085494518957547718),(1199,9187523502581048852632),(1200,15772238001),(1201,62128581632032),(1202,1094477525197996179),(1204,1044962122311057582),(1205,8929061901822569136274),(1206,1089998115900416135),(1207,106115490054319),(1208,9187564032779745771696),(1210,1121515617918664857),(1211,1121502421899804825),(1212,9298280542513911234761),(1213,4169459600052776476686),(1214,139103993299146),(1215,106115221545117),(1217,1090000315057922230),(1218,1089974476467519658),(1219,842273746773524627),(1220,6604483882421463040082),(1222,1094503914685292727),(1223,15705358447),(1224,463045192032726535539801505838),(1226,517963990832963606),(1227,1085494517279621265),(1228,126456320450662),(1230,136355548889177),(1232,1094503917571063974),(1233,105565600006207),(1234,136347495669789),(1235,4501523518525920698442),(1236,9335174031211019157688),(1238,1058442681200550027),(1239,138554908754137),(1241,8892389116999019921579),(1242,127558852821192),(1243,106115490054301),(1244,8375353294700285845542),(1247,864770297587572761),(1249,58639839069354977142194310),(1250,3948017612972643278874),(1251,819741454247182390),(1252,102816619479187),(1253,576508586428203033),(1254,68725382848541),(1255,132506923581627),(1256,1116992773347090489),(1257,864787345521631265),(1258,1058448728716075162),(1259,563016479981961241),(1261,864793393237540897),(1262,129205167079563),(1263,1080969475363045439),(1264,837769594638655542),(1266,50033685176349),(1267,9298253512661957206095),(1269,563010982424281168),(1270,1085463728873414798),(1271,1058449279075868826),(1272,508965587872505926),(1273,1094503917571219669),(1274,72846377854976078946623630),(1275,132502896590990),(1276,139100771664026),(1277,11745411214),(1278,1085463728604979342),(1279,102816552280127),(1280,106115221553297),(1281,103366643761299),(1282,1121528814138876080),(1283,85771571306524),(1284,126456320352314),(1285,16108044399),(1287,102814740168732),(1288,36876296263881447094837295),(1289,3984978655114472939567),(1291,453136230334535913870138818642),(1292,105563317993505),(1294,6899906535768877908119),(1295,873796744135131270),(1296,8966135548799832473746),(1297,35667554925223303646330918),(1298,8929066404873044705419),(1299,1040432681274695830),(1300,1121528813870399688),(1301,8523413684433464967302),(1302,105563317551137),(1303,15772434634),(1304,1040450824424702118),(1305,7449788463),(1306,837749804301860987),(1307,1139544860371943580),(1308,105565599522880),(1309,720660613043462279),(1310,806211407468380186),(1311,132504104689848),(1313,56825306493165181198278796),(1314,8670811988390866796691),(1316,873801694353686703),(1317,100615448510550),(1318,136351925100664),(1319,873799495061913738),(1320,9335137998013873062076),(1321,1139543212648005808),(1322,16980222109),(1324,1121528814205796553),(1325,1139547611231699156),(1326,1116995522328051832),(1331,75264635363083714307678358),(1333,126456722677824),(1334,62128313196576),(1336,12214788186),(1337,102816082436238),(1338,1099011915513610422),(1339,102266795933759),(1340,58639802166859630602739846),(1341,73144735002671968091095087),(1343,16980074635),(1344,1135012671428460607),(1346,824256600088977543),(1347,4722915982504236867646),(1348,1135043461848514738),(1349,864787345521631296),(1350,12685009031),(1352,9664413777),(1354,1139543759182545066),(1355,873794544776372362),(1356,1085474174569595026),(1357,96218744406158),(1358,139103993348283),(1359,105565331505198),(1361,576511335140163601),(1363,133605830647955),(1364,128102769434758),(1365,139103993348271),(1366,1094503917638443174),(1367,139104395952285),(1368,127008760971407),(1369,83572547919905),(1370,792729752423284875),(1371,1139547061408899260),(1372,9335151513212546416811),(1374,1035927981665935530),(1375,864791193677455376),(1376,96217066496016),(1377,409875948830457885),(1378,132506923581615),(1379,106114617491598),(1380,100067235807295),(1381,16912711773),(1383,1080963977804906559),(1385,106115489947808),(1386,1139547611231781052),(1387,105563586428961),(1388,9298275971834007191584),(1389,869298094726185114),(1390,38690090632493787752112145),(1391,6715263404610951700495),(1392,819750799357239312),(1393,96768768655499),(1395,864791194482761756),(1396,136351858475071),(1400,842261101517365390),(1402,6715263431551536775200),(1403,136905372786877),(1405,15906234534),(1406,134705611301043),(1408,292768064398032928),(1409,752164363649351735),(1410,1121528814205984944),(1411,1139544862318485692),(1412,8855256858896579870752),(1413,1085484072456175761),(1416,16913465473),(1418,7969714099905612644415),(1419,74959009283906837427200087),(1421,136349643120727),(1422,10201538649),(1423,16644243545),(1424,56523739179593322934091839),(1426,1080966725309087856),(1427,50033282474013),(1428,9150287688078612643899),(1429,9298212923638247186507),(1430,10201276494),(1431,1053925882802675799),(1432,1089954680358510679),(1433,139101174431919),(1435,292188609947429303471884066854),(1436,4169446102449443758159),(1437,9150454355355390705816),(1438,508963937866612783),(1439,9150404786069051392062),(1441,4243142982560129671193),(1442,133603750527158),(1443,977396031527518352),(1444,132506923163790),(1445,563016481593212990),(1446,549504033309188158),(1447,4612235521359776063548),(1448,4058765635258407272490),(1449,1139543212648317132),(1450,6862891440529069260833),(1451,66526359715872),(1452,508942495779250208),(1453,596758433233301061579059953696),(1454,563012083009781839),(1455,15705284811),(1457,864776894657339417),(1458,131957099716687),(1459,9150454358654328373400),(1462,1085481871218172046),(1463,133603213631642),(1465,106115422945455),(1466,105562780581921),(1467,8670843516337842946223),(1468,14027415690),(1469,105562780680225),(1470,16175161519),(1472,1053921484755968033),(1473,563012083009675324),(1474,1135033558256771143),(1476,133602945056915),(1477,73449327915567977048694848),(1478,702645110793838625),(1479,102815746990234),(1480,1094478076094898346),(1481,1094477526137757831),(1482,1053947876122378273),(1483,1139547061408858300),(1484,136903225057464),(1486,562997786405216281),(1488,571996609764109536384212213782),(1489,129207784317098),(1490,1040432681274720431),(1491,576527278931632160),(1493,819743103312715800),(1494,4722929497701635285051),(1495,83570467921944),(1496,103366643802259),(1497,549472143847800858),(1498,128658296397871),(1499,12483674158),(1501,9187564043226314096814),(1502,139104395731128),(1503,569508637365048019613859307578),(1504,1139547611231748280),(1505,15435948079),(1506,128655746261056),(1507,1139516821147631786),(1508,1085474175442182319),(1509,15704383578),(1510,69520392784293677801554054),(1511,517963990765592601),(1512,139104932995265),(1513,126456723005504),(1514,15435948122),(1515,132506923540685),(1516,9187582063123052830896),(1518,1022383643450728518),(1519,106115489988753),(1520,549472143847866394),(1521,126456051982414),(1524,102266796662923),(1525,869298093920878737),(1526,819734305005428752),(1531,132502896590993),(1532,106115489857681),(1533,130307631538351),(1534,16106864721),(1535,1085494517279613073),(1538,549472143847866410),(1539,837770698042949747),(1540,9150666051479267631279),(1541,1139543212648112304),(1542,4722659249284775673885),(1543,105563585986593),(1544,56523739197617067829280831),(1545,4501523500931586908202),(1547,562985691509096480),(1548,1121528813869990059),(1549,576527830432464955),(1552,106114617417881),(1553,126456051982423),(1554,15704383574),(1555,133605830836370),(1556,9150639005139001679915),(1557,1080914493875806240),(1559,106114617442461),(1560,596758433233301061579059945504),(1562,1080949679992610849),(1564,12953444509),(1566,1080963974113919063),(1567,8855139784000583221276),(1568,56220363850884820115079200),(1569,75264524452934591073083562),(1570,576525631207882811),(1572,8965991420965225054342),(1573,4464404833902042415136),(1574,292768064666468384),(1575,1121530462466408600),(1576,576511335140433937),(1577,576525630872182843),(1578,16912490574),(1579,1139547611231649980),(1580,3935250505579893872090157255426080),(1581,1139547611231649981),(1582,4501523500931586908186),(1583,74962034468860235822776382),(1584,562982942729912346),(1587,128653062004760),(1589,1139544311153205436),(1590,139104126623791),(1591,132504104468637),(1592,1121528813870317752),(1595,136355146301551),(1596,864786796167815192),(1597,138554169589871),(1598,8929260055253136105518),(1599,9187564032779745771713),(1602,139104395952315),(1603,16107036719),(1604,9150404794861318774800),(1605,4722884457306039967806),(1607,9335142478522279706799),(1609,134702188167317),(1612,8707709982337003806860),(1613,1089955232597753970),(1614,105564793913407),(1616,136904768684089),(1617,4722929482856147451921),(1618,1089998115162079377),(1620,1089971176120139839),(1622,8855013683211016847407),(1623,73147096181407600773398553),(1624,133053390676117),(1625,8965959894120512241802),(1627,644075225155715142),(1629,9335043381186522202257),(1630,563016479982411808),(1633,58639802162356030840946826),(1634,69822365953250156289835071),(1636,9150639005139001606187),(1637,1139544312159625399),(1640,1139547611231772829),(1641,977344347165614102),(1644,1062978718367301770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c397836f0ad1 0xca14fc38f071a 0x9640f981790462 0xbc43d389f704b6) (w 0x5ec1f881730876 0x2c4049820902da 0x173c5f48a888067 0x30240ad82951556)) (q (w 0x6620bcc39b158a 0x217a12dc7b31746 0x1410942cf8402 0x2c438981ed06a7) (w 0xfe60ad85ce87df 0x1522319c15b1579 0x96c1da469d97da 0x1db6595865a84b7))) (q (q (w 0x81e22f820709da 0x18f4339876d0fd1 0x1e9e53686708ee3 0x2b4c11447c18c76) (w 0xbc447f47d1847e 0x1fa662d8c568fab 0x18f2413ca6d0ca9 0x6c0cd484b86de)) (q (w 0x21cc2f5401b803a 0x15f411e85f2909f 0x212c318423d8ebe 0x18ec20f86628ebf) (w 0x11240e087129097 0x11262208393073e 0x92428c9e10bb5 0x2b5200bc0170162)))) (q (q (q (w 0x25da42fc4050f02 0x217c35c4863824a 0x1243bc5010c9e 0x8240b98879957a) (w 0xfa416c85e10f22 0x1ae41f28ad50736 0x193c43b84610dae 0xcc45543e98a02)) (q (w 0x9441268381041a 0xce2308c4f0736 0xcc1928cd10701 0x1ae41f28ad507d2) (w 0x118436b887705b2 0x1ae2019c5010c9e 0x217a1f2c50119a2 0xc941f2838105b2))) (q (q (w 0x3032192c5010d72 0x28e41288589181e 0xcc25a84d3049a 0x1404192872b03e6) (w 0x193c28086b910d2 0xb1e16380bc8067 0x140432780330fd1 0x28e408c85028067)) (q (w 0xf960198a4c864b 0x3bc115832f0571 0xae60a9887281df 0x17e02f802d108d) (w 0xfa62a482ed0a85 0xe9a3c8c41b0b19 0x85c1574869807e 0x21de3c88584855f))))) (q (q (q (q (w 0x22062c282350bf1 0x1fd2369c3930da5 0x17f2441c0b1049e 0x3b20fbc56903ee) (w 0x3b60e9808700fa 0x112e2c7844b0b25 0x2a42444c11b0aa1 0xe2c1c78a0706e2)) (q (w 0x229e08f8550911b 0x49c50348a98b26 0x120c2a248ad8242 0xde44b1854c9193) (w 0x234622089789197 0x14cc1c583470a89 0x42c1bc84ed024a 0x2b040ab89f691c7))) (q (q (w 0xd1c29987bf0eea 0x95429d85450716 0x14dc06d85991196 0x7d429e8abf04b2) (w 0x129446c40db86e6 0x238c27680351192 0x14ea2ccc0b10a72 0x14e22ccc5990a4a)) (q (w 0x129420d84e71192 0x36e2cc80db03ea 0xb7e58282df1065 0x2060e480810e25) (w 0x5c23a86291531 0x20435f86c50282 0x232644386bf0d8a 0x86a465c39b154d)))) (q (q (q (w 0x8d4465866b1992 0x221c35f80cb0f1a 0x11d430387230186 0x86e36280b1002e) (w 0x4c066859b0f19 0x30c35f81f1028a 0x2c430386290e46 0x3324335821b0d8a)) (q (w 0x40c51e801708ea 0x1c8c06184db1992 0x166e464801708ea 0xe6c3d783531055) (w 0x1afc464821b0b36 0x11d431480b1110e 0x1afc2c186c5002e 0x14bc0a283c30056))) (q (q (w 0x1b141cd87af1196 0x31aa015c8870d7e 0x24a45b1421b86f6 0x155408a855e86a7) (w 0xd4c08c80a28b37 0xe542f443538b36 0x2f14273478d8bd6 0x236636889d49193)) (q (w 0x238e09d84210765 0x239e1fe893f16a5 0x1b82421c4611085 0xbe435946e194a2) (w 0x23be1a28b568d67 0xcda05cc31d0171 0x12f4280431d868a 0x229611b88a4897b)))))) (q (q (q (q (q (w 0x2cf205cc3230171 0x2245b74323834a 0x23c60e38819184e 0x23ce2b484a70aed) (w 0x7d427984ed0221 0x6cc0b68abc8223 0x321c07e49038e86 0x245e21180fc9213)) (q (w 0x14d248cc2a51175 0x106c2c2491f9546 0x249620083f09243 0xc8a493c1430b05) (w 0x5142c142f785ee 0x17c44e2866a8647 0x75c24180249253 0x334065852e9263))) (q (q (w 0xb2c1b98360926b 0x24fe25385b70af2 0x3ec4a5c1010f95 0x253e4d180350e6e) (w 0x1d740a98163109d 0x954053851100c6 0xe845c483930582 0x2e0c2f6484f8282)) (q (w 0x1fdc2f5823d1532 0x9541d08b89109e 0x5041478443096e 0x19453c8196909f) (w 0x17bc52786a102ca 0x504427839b072e 0x213e147894f04aa 0x1fdc48780d71199)))) (q (q (q (w 0x256e35b81c704b2 0x35c3fd815316a1 0x259e16082cb09ca 0x259c28580d51891) (w 0xe6c2db895b028a 0xe4c42786b70b76 0x213e4a78259051e 0x96435b88f10b75)) (q (w 0x213e4a7884f04d6 0x24fc003815f0769 0xc3c35b82c110ca 0x213c13582590b5e) (w 0xc3c3f585b6927f 0x15e62bc83730b5e 0x142c3f5c0d51199 0x78c2bc894f93ba))) (q (q (w 0x9ac35b893f028a 0x24fe1608259109e 0xc4a4adc90f1321 0x5144ad87b902d2) (w 0xf0c44288648627 0x22141898578910b 0x9ac35b82c1127e 0x7b2189c259109e)) (q (w 0x78c4a745799312 0x285c35b8259028a 0xe4c27184a70af2 0xc4c2d7830f0742) (w 0x15e642782590882 0x243c2ac83b913b9 0x16bc2bc80970142 0xc4c1d082590d6e))))) (q (q (q (q (w 0x11221dcc84f0882 0x138c2538017061e 0x11041d0839711d2 0x221603285108af3) (w 0x23a42bc86a1130e 0xe841dc8141072e 0xc4e42784410626 0x59408080ff0955)) (q (w 0xb2c4d380248773 0x2b9c1b983b90ba6 0xc4c4d180350e6e 0x95c16084a7109e) (w 0x328c55f43138886 0xdce01a810b023e 0xc4c16084d91346 0x15e61d0826a8957))) (q (q (w 0x29141cb8a970d41 0x15e427587f6909f 0x5043b280cf109e 0x111e223851089d7) (w 0x111c03182b90eb9 0x15e45c4826b0726 0x9540a082c10bd6 0x24fe1cd826a909f)) (q (w 0x9ac18788e90891 0x213c1cb893f0bde 0x9540a084eb002e 0x245443a444989c6) (w 0x156422184eb89b2 0x1126224800504b2 0x11222dcc4d90b71 0xdbc2558313094e)))) (q (q (q (w 0x33406586908627 0x4fc4fd444984aa 0x14ea348c6f90957 0x424085811f1946) (w 0xb0426c8691014a 0x3142348c44904aa 0x14ec16084d906de 0x1aec12a869100c2)) (q (w 0x47413246918886 0x276c132484f8216 0xdbc42781090142 0x1aec224869100c6) (w 0x112622184d904aa 0x8bc0ce81e91641 0x1a460b18063000e 0xdbc44a484f819e))) (q (q (w 0x21d626c88571496 0x1c5a201c4030581 0x30441174717827e 0x24fe0e28987112b) (w 0x1b9c28d836f0805 0xe7c3988717127e 0x110c427887516de 0x100e22480cf0626)) (q (w 0x112416084d906e5 0x4fc18d43738806 0x4ac298440383e2 0x71428b86e70a36) (w 0xe7c39888cd0382 0x1c5c189831b16de 0xc6e06b86908257 0x11264ff812b8256))))))) (q (q (q (q (q (q (w 0x4ac224894b0069 0x136409182648257 0x1364620810b04aa 0x42c1b988e10582) (w 0x992224c2550256 0x110c5aa88e109b2 0x99612a812b06e6 0x10c0bb83f11139)) (q (w 0x18c08481590cf6 0x23ec0f784d1027e 0x2843df82550bc2 0x32c44ac40438d76) (w 0x5c448833f162a 0x10c12a85ef0142 0x112400b82a904ca 0xdcc09585e90d76))) (q (q (w 0xc4c22182c104aa 0x2a7c5b785ba8087 0x13aa095c6b704b2 0x10c002855906de) (w 0x2b82021c44304b2 0x4840938acb1546 0x12dc26c84ef0216 0x99602180b10582)) (q (w 0xc4e26c810f101d 0x19404f878b0211 0x232c3d780d886e7 0xee401a44498736) (w 0xc4c289855c89d7 0x1aee1b7804304aa 0x59411f80f70459 0x10c05886bb006a)))) (q (q (q (w 0xc4c2b640f784ca 0x3dc2f48035024a 0xdbc02180b104aa 0x3de02180b1004a) (w 0xd409084eb0b15 0x30bc13243138162 0xc4c2be80430242 0x3dc132804304aa)) (q (w 0x138c12a832681ef 0xaa412a85c10a26 0x3dc02180b1004a 0x6ac4bb43138582) (w 0x13ae0d587c8864f 0xe7c07c828f11b1 0x13ac03180650e62 0x3dc1d58313006a))) (q (q (w 0x3de13280430162 0x36a189c16d1885 0x2f7c437857d05f2 0xf3418985e91002) (w 0xb041e28b5d0bda 0x6ac01280f70bd6 0x95402182650162 0x5c40fd839089d7)) (q (w 0x2c44208439024e 0x22642f641fb8356 0xdbc40184eb03f6 0x3dc13284d90f7e) (w 0x7ee02182c104aa 0x2384500891b01b5 0xb044bf81ab0afa 0x36e02182650162))))) (q (q (q (q (w 0x95407b85eb03f6 0x6cc0c787428723 0x99412a83910bda 0x240a275c1fb0086) (w 0x17b2289c0b1079a 0x7ec27585130722 0x7ee12a82650086 0x4942be834b0d09)) (q (w 0x95413e810b0242 0x3dc06d85ea8697 0x6cc1a540db84aa 0x10c13280db0bda) (w 0x2ba206dc25503f6 0x36c0fd80430162 0x2b2c085896281b7 0x36c01a82c10242))) (q (q (w 0x7ee02184b70162 0x152a132c0990049 0x49c07b82c10b32 0x10c05880db006a) (w 0x42c16084d91546 0x36c01a81211596 0x247c02184b70162 0x49c08582c109b2)) (q (w 0x36c01a81211596 0x10e02184b70162 0x1d0a07bc1250421 0x204a170c27d05c2) (w 0x10c25384b709da 0x42c058898f0732 0xbc41898ad30416 0xf3455e81710876)))) (q (q (q (w 0x19ba170c2e10162 0x1940ce43139222 0x10c33b434b8286 0x18944e143918cae) (w 0x181412b85d70e2e 0x19dc0fd865689d7 0x95446685ee83f7 0x96427585ba8a27)) (q (w 0x16ea2ccc2550bde 0x2c42eb815704be 0x9542f7821f0b32 0x18c28d45998a26) (w 0x16644fc462580ca 0x7ee0fd82550bde 0x153c32b83710d31 0x42c09081270b22))) (q (q (w 0x146a2ccc0b11952 0x16ec2eb86858e2e 0x181412c825701ae 0x9542f780870b32) (w 0x29c201459983f6 0x3542dd85d70a36 0x181412c825701ae 0x16640fd82550bde)) (q (w 0x19dc0b28bc68d77 0x195c2e580430cd2 0x97c09085bb0b22 0x1aec05885d71952) (w 0x17bc0fd80c30b32 0x172c33441fb84aa 0x30c07c86570f92 0x4842c882550bde)))))) (q (q (q (q (q (w 0x97c2dd81b31952 0x7ec33780b10bae 0x3e4396839081f3 0x1a121c8c2550bde) (w 0x175c28980d701aa 0x181412c82570b76 0xe4612a85ef0722 0x16ec2eb813f1051)) (q (w 0x146c302825904ae 0x35c06a80f9044a 0x7ec33782550bde 0x87c0cc40f98722) (w 0x71431281af09d6 0xe4412a85ef0162 0x7ee0fd866f01f2 0x87e12a81570bdd))) (q (q (w 0xab433b83791545 0x49c2c8854f043e 0x95c08586050242 0x13640fd85d71952) (w 0x3e412a85ef0582 0x96405885d681f3 0x3e607c85bb04be 0x3e4113850114f5)) (q (w 0x2b720fdc5ad0b76 0x194435421f8232 0x49c6578674855b 0x3e417883dd0d1a) (w 0x42c26083f5071a 0x107c330859106f2 0x3e4113866f09ce 0x20721c8c5730c72)))) (q (q (q (w 0xf741c644c1882a 0xde426083910246 0x8e408580f9044e 0x19dc2f786390b22) (w 0x9ec09084a30b5a 0xc4a11cc4b7042a 0x318411882390366 0x89c31c80190c0a)) (q (w 0x16b425481fb01f2 0x8e609983e08033 0x8e41f08c0b14a1 0x6bc0fd42398462) (w 0x6433b8bb30472 0x6628085ad0862 0x244211cc6cd0ce9 0x16b428080f9044e))) (q (q (w 0xf3415a43798c72 0x21bc330439191fe 0x2df41d086690722 0x192432b863903f6) (w 0x1814617859087bb 0x7ec085811b0226 0x19bc1ee823887c3 0x16b432483e106f2)) (q (w 0x289a11cc63905f2 0x6cc01e43dd8142 0x18409385a4807b 0xf860fd82390a9e) (w 0x4cc218c8d70cd1 0xe3c44d82f10cee 0x195c31c80f9044e 0x6d43248b310b5a))))) (q (q (q (q (w 0x46411c854f03f6 0xde433783e10c0a 0x30c00c41338ae6 0x1f2464d85ef0212) (w 0x4cc0918061135a 0x7ec5fb8153036a 0x89c21882390a9e 0x16b432b863901f2)) (q (w 0x18e428085ad0626 0x8a200cc0f9044e 0x3e60a0819702e6 0x50435081c51515) (w 0x4ce0b280f90162 0x2940588a8b0eb9 0x17dc46041fb8e26 0x2c438981fb02ce))) (q (q (w 0x180c27885f883f7 0x7d40ad8197035e 0x1d0409985dd0282 0x4ce05885a70162) (w 0x2c40cb81911069 0x5dc3a341918282 0x7ec1cd819102d6 0x4ce05885a70266)) (q (w 0x110c0c8c1f51191 0x2c4099859f03f7 0x2e2a113c0b10e82 0x169c0a082270162) (w 0x6bc48e42278162 0x89c54d875c8473 0x89e05885a70282 0x15a2189c0c50afd)))) (q (q (q (w 0x1bb21bcc5770086 0xc7c22b43e18276 0x50402544318656 0xf7c4fa80448947) (w 0x1144d989b4808b 0x27f40c586d500e6 0x1845ff8bf7036a 0x15bc03b856d0ae2)) (q (w 0x106c211841f082a 0x139a022c4e50aca 0xab46334073864a 0x2eac24184e7064a) (w 0x257c58d418b8ab6 0x42c37542ad867e 0x139a1efcab300c2 0x243409f81430732))) (q (q (w 0x33c4ed832504aa 0x166c02284fb0212 0x2acc03082610216 0x29c0c544a987be) (w 0x11427d83df0952 0x159c130810b1566 0x2bf426183ea8317 0xbac55c89a101de)) (q (w 0x319c28087ad0492 0x13ec08584e711e6 0xa40138103000e 0x159c053855b0906) (w 0x29c2ad848300e6 0x2acc2cd804509f6 0x62c63c85670216 0x11411d402984c2)))))))) (q (q (q (q (q (q (q (w 0xc940c58c790ace 0x166c0858109019e 0x2acc014805d04c2 0x8dc668857680e7) (w 0x2160428be10ade 0xe4c2b782cb1421 0x11fc2b683c31342 0x25ac0e08213010a)) (q (w 0x1cc2ad81ef03e2 0x159c516804509f6 0x240c585590aca 0x33c19289db0186) (w 0x17408580290212 0x1ce130859b1566 0x5cc19688a50aed 0x7bc0f98847033e))) (q (q (w 0x11d424185750ab6 0x159c27d84e71146 0x114039801f0216 0x276c0c58c790ab2) (w 0xa408480cf064a 0x166c559805d0216 0x2a1c2b3401f84c2 0x21645e855a80e7)) (q (w 0x7c039856d028a 0xa408480cf064a 0x166c02284fb00ba 0x31e42b3810b1566) (w 0xeea00fc2610316 0x31e40858ab3008a 0x342014c2610316 0x23cc63385010492)))) (q (q (q (w 0x1ce2cd8563064a 0x15dc068c36f06c9 0x28bc4ed82c919a2 0x28b42cd839b11e2) (w 0x156c23a85751146 0x7c03980290906 0x1fa2077c56704c2 0x3442bb86c106d2)) (q (w 0x11d42ba88a313b6 0x159c00f80730052 0x1594077856f0596 0x3122068c261145a) (w 0x228c06880cf10b2 0x159c2cd85630052 0xa6130801f00e6 0x31e42b38b6f0109))) (q (q (w 0x30c02284fb04c2 0x2acc02284fb118e 0x62c63c85670216 0xa4130801f00e6) (w 0x13ec46340858ada 0xdb438e40d18ace 0xb2451740ef86d6 0x5542b7839b06c2)) (q (w 0x139a0aac5590aca 0x4d40778155066a 0xaac01b84fd0a42 0x15ac2b08557054e) (w 0x15b463c85650ace 0xde22080c9018e 0xbcc185805705dd 0xd7c1ad838705ea))))) (q (q (q (q (w 0x28b427d856b0aae 0x15e2b2856704c2 0xb2416581830add 0x32ec2bb40c78aca) (w 0x15c1b0836906de 0x31c06484fb006e 0x30c2ac8c7901a2 0x42c1308a2d0ada)) (q (w 0xba41988360806f 0x31c01b83850706 0xa404289db01a2 0x2acc2cd80450ada) (w 0x15942b38a2d0216 0x7c039818b18f2 0x7c0398a8704c2 0x13ec2b3818b18f2))) (q (q (w 0x42c5598261008a 0x15d45e88570803f 0x15dc014c4f309ee 0x1a64299403789da) (w 0x90c52440458216 0x114c05880f680af 0x9ec02b828f051a 0x15e0d5824304ee)) (q (w 0x1ce147828b07e5 0x15e0588057191d 0x112042c4f70ba9 0x139c5678ac9179e) (w 0x9457a88a30032 0x116085859f0ef6 0xa427b8bcf0ca9 0x944628045010a)))) (q (q (q (w 0x57c134801900ae 0x9dc5cb820b06d2 0x24041218ad302d6 0xa60588a9502e2) (w 0x1b740b5846116cd 0x1fd2022c2430162 0x90c058827b0dfa 0x32602b8004818f)) (q (w 0x1143fe80fb018d 0x1952014c0290192 0x2642ea404589ee 0x208c18340c78ae2) (w 0x2f4427b83fe8193 0x442068cbb71852 0x13b423840ef89ee 0x3460c081f501a2))) (q (q (w 0x18ec42482ed0cc5 0x4d649681f48223 0x1dcc12186ef04f5 0x2c4068813508be) (w 0x117a09ac15303ea 0x19920aac1f50052 0x13b42a9418b89da 0x3ec3fe81f483e3)) (q (w 0x34609a80d102a6 0x7d209ac23f03e9 0x13b42ed4037806e 0x7d211dc1f50162) (w 0xaae22f82a78372 0x7d4058816b1309 0x1dcc19681cf065a 0xaac15381f50162)))))) (q (q (q (q (q (w 0x4943e68036854f 0x7cc3a984d909aa 0x2f440fa80b1004a 0x7d413b827b0382) (w 0x4f422942ed854e 0xfd40aa81cd0116 0x3bc26b84d315aa 0x22e0fa87730162)) (q (w 0xbb40458029039d 0x22e0fa80d10162 0x7c409ec05518a9 0x7d4153827b024e) (w 0x135c0c642ed8116 0xb7c064418d89b2 0x4e409d818b11fe 0x8ec09382ed031a))) (q (q (w 0x7d413d845f1622 0x22e04582a701a2 0x17ca064c4f30be1 0x93422f418d89da) (w 0x301406442a783ea 0x704269824317a2 0x2c42064c1f50462 0x30140c642ed95ee)) (q (w 0x4d411881c109a6 0x34404582a70192 0x3bc09e83e08117 0x49c0f8818d0476) (w 0x304a064c13503ea 0x12540c7413d89a6 0x9f40fa80b106ba 0x641d583a31622)))) (q (q (q (w 0x4d40c680c9027a 0x34411d81f50462 0xbb40c540c982e6 0x81c1f140c98192) (w 0x3be07784d709a6 0x8ec0fa80b104c9 0x4940f9803703be 0x4ec0dc827b04ee)) (q (w 0x7d411d84d909aa 0xe4c07740c98192 0x2c4064818b1776 0x7d458880d10302) (w 0x3be22c80188193 0x1d6209ac4f30c51 0x7d209ec1f5024a 0xa40fa418f849a))) (q (q (w 0x2ef409e821083bf 0x7d40648bd10162 0x4f60b58bc68193 0x163a0f8c4f70bd9) (w 0xcb400c420789ee 0x9f627b865e8423 0x26da153c0c50089 0x81c2d581f5092a)) (q (w 0x22c09e81f1054e 0x25a410e80c903ea 0x7c40e185b304fa 0x67c06880b109a6) (w 0x32419683a10032 0x7d40c0808b027a 0x4f6153821c81a3 0x1b8c62b831f146d))))) (q (q (q (q (w 0x4845a1801908c2 0x77c0f8802503ea 0x9dc0f9820b006e 0x7d405880d104f6) (w 0x186a045c0c90116 0x22c04240d188a2 0x93406481f50162 0x117c064877303ea)) (q (w 0x1b8c00c408b8192 0x77e276865a8193 0x196a10ec4ed0c59 0x640c684ed0fce) (w 0x12541518463147e 0x2f4410e823b07a6 0x7d4058802508b6 0x7d40dc893684fb))) (q (q (w 0x9f6045827d054f 0x125416b878104ed 0x7d40dc82a718fe 0x874045827d0542) (w 0xda13ec1f517a2 0x127c4ba802503c2 0x135453a80190386 0x4ec13e821d0162)) (q (w 0x28fc0c6823b0316 0x5b41f882d717a2 0x100421d8b0504ee 0x26e40fa81b90116) (w 0xa9c1e284d709aa 0x6e4582818b0276 0x2f4411d808b0802 0x13544dc403783ea)))) (q (q (q (w 0x1ef400c41e189ae 0x7844e78a75031a 0x62c09d803703e6 0x10041538b05078a) (w 0x2f4411d827d0372 0xde04581f50162 0x118400c87e70089 0x22c042847908b6)) (q (w 0xa40f880b1004a 0xde01b81f508be 0x1dcc0c781b914a5 0xdc58881f50116) (w 0x6cc09a8904806f 0x136401b80770ee6 0x1163b9840b03ea 0xdc03b81ab1001))) (q (q (w 0x65a045c1f509b2 0x2ccc0f980851606 0x1dc0d580b117a2 0x1140fa84d9006e) (w 0x1145e881f10032 0x10b41d1413583ea 0x1dc058835d0e96 0x11840fa84d9006e)) (q (w 0x4d42308c570f86 0x1dc0d580450116 0x4d60fa84d9006e 0x22c10384d30279) (w 0x1145e880850386 0x2b5400c81f50162 0x7c409a815302e2 0x5540fa804517a2))))))) (q (q (q (q (q (q (w 0x1160fa804517a2 0x39c03482d900a1 0x5fc36d83f1099e 0x6ac0ad84050332) (w 0xdc03b80450e1a 0x7d412681f509b2 0x218c028cb11008b 0x6cc22f406983ea)) (q (w 0x136401b807700d2 0xaaa034c04503ea 0x11422f4085808a 0x2c4621827a8117) (w 0x22c042805103ea 0x40426c803700ee 0xdc03b80850332 0x5b413d408589b2))) (q (q (w 0x1dc0fa81b3010a 0xe22073c4d9006e 0x77c56582e10e5e 0x56c21d843905e2) (w 0x42c034812102e2 0x7d404581b301ce 0x11426c803700ee 0x2cfc01bc08500a2)) (q (w 0x17240db8ade808b 0xdc27340518162 0x204011852e80d3 0x35c35f875d110e) (w 0x1fec44340238d8a 0x1b42011c0230d8a 0x8bc11686a9151a 0x2a3411640818c52)))) (q (q (q (w 0x7140408984810b 0x139a045c0850a5e 0xdc42580e78046 0x1bc209ac0810a02) (w 0x90412181250d16 0xd4221810b024e 0x1764045813504ae 0xdc042852f038a)) (q (w 0x21418d8a24810b 0x8c43f40858102 0xdc040884b010a 0x129c0734023845e) (w 0x20601b86590086 0x3cc5bc83b7087d 0x31dc33887810db6 0x5ec0cb8081082a))) (q (q (w 0x20631d822d02e6 0x19e2042cc7709cd 0x59401189f90102 0x2060328a5c8047) (w 0x1b7c32c40238046 0x1842a8866b00a6 0x1c4c0be408b8046 0x71405284f916de)) (q (w 0x8c63b80810116 0xdc03180650a5e 0x24c446b86588103 0x22c33580810bb2) (w 0x8e01b80230c76 0x62040c03718bd 0xc04042408b92ca 0x89c2ff4085806e))))) (q (q (q (q (w 0x17ec383847f01d2 0x3ce01b883e81cf 0x24613844f1441 0x56c12d41358736) (w 0x118436b87e88277 0x14106413d8632 0x5dc2078a491086 0xa3c12383490996)) (q (w 0x113418c81558052 0x13e401981c7027a 0x5f64628738827b 0x62e067824115b5) (w 0x157a0c6c005097d 0x39c273418f803e 0x10740c7811903bf 0x1dc002818d172a))) (q (q (w 0x42c0e38035027a 0x29cc29e418d806e 0x63c4e98119022e 0x19408b87ee83c3) (w 0x7842d286a91582 0x6b456b41e18216 0x42411280cf0332 0x1f2a0f8c10b013e)) (q (w 0x24ac4e981f10a5a 0x42c0c681cb03c2 0x72e0a189fa831b 0x309c4e983a30a22) (w 0x1f440c686a90fd6 0x77a0f0c18d0216 0x63c08c8bc50886 0x5f20efc037000a)))) (q (q (q (w 0x7840ef80050b2e 0x17520bec13d031a 0x120c06f83030fb2 0x9ec273819f0162) (w 0x1b1c637824b08d2 0x2c42778039027a 0x5f45db87d30216 0x4f4273418d806e)) (q (w 0x14942e041df806e 0x37c53883030af6 0x63438884e70906 0x4f405884ef0fa6) (w 0x5f45db80390216 0x235a0c6c037000a 0x7862fc85fd01ce 0x2e540c786b70232))) (q (q (w 0xdc0be8005031a 0x46412a81e0831b 0xdc5ca818f13b6 0x7c60858c2e83c3) (w 0x29dc06dc0db0be5 0xf3442041f584aa 0x8764c78a0b040f 0x77c0f8848307ad)) (q (w 0x78405881f5043a 0x6340be80390216 0x173434f84fe83bf 0x9e42ea82310496) (w 0x82c06f83030366 0x120c08580b112ee 0x9742ea41e18072 0x173429c82371706)))))) (q (q (q (q (q (w 0x37c61183030b82 0x46c01c848302fa 0x6340ef81e101ce 0x186c41c85488477) (w 0x8ec10483dd0ffe 0x784073811b022a 0x77c0c6803908fe 0x1be442286f483c3)) (q (w 0x6b40cc867b106a 0x1844c7850f0212 0x2c41ee80a111f6 0x5f408582090d4e) (w 0x8ee0f081df031a 0x90637b811b0a81 0x23ec4e98109019a 0x1a9c11d8ad70142))) (q (q (w 0x63408580b10412 0x235c5bd423b83be 0x7841308b8116ea 0xdc0be823b03ea) (w 0x64410e84e68487 0x42c09e81f50486 0xdc11d81e102fa 0x8760d889768323)) (q (w 0x139c4c7825d1415 0x8ec0c8821d1346 0x5f40c681df03c2 0x63601b810b027a) (w 0xe820c8c0371179 0x77e5148b050802 0x78601b8415085d 0x9210ec7811305)))) (q (q (q (w 0x221a11dc01711e2 0x1e7a121c6bf0736 0x143fa425d836e 0x98612680b10302) (w 0x178c02a81270a75 0x1c6c29d427d8052 0xa9e12685e300aa 0x9f415386fd04c1)) (q (w 0x24c427342618162 0x219c12e427d806e 0x14412f81b9190e 0x6e465642a7806e) (w 0x18da155c03704be 0xa9c2a942d78fe6 0xb660db821504c2 0x15416c850909cd))) (q (q (w 0x97c0db81b9190e 0x139a16cc03700a2 0xdc12f8c87013a 0x984153863c813b) (w 0x6e416c809d042a 0x276028893100a2 0x1a74130c7470031 0xaac02842a788fa)) (q (w 0x12dc05684e68557 0xa9c12f81b9190e 0x2740b580b100a2 0xdc0db805502ee) (w 0x2b54119884885b3 0x5cc0cf82d90aa6 0x1d1c2a481b905ae 0x1540bb809d02d6))))) (q (q (q (q (w 0x6dc0dc8469036e 0xb5e01b8c448467 0x8cc4c284af09cd 0x5dc0588055054e) (w 0x6e4643817302d6 0x2740db805104be 0x129c31e4233806e 0x976119802904ba)) (q (w 0x99613280050ac9 0xdc2f18c530c61 0xa9c12e82aa854f 0x97611981b9190e) (w 0x97423e826117c5 0x5ac028809d0466 0x2032028c0b102ee 0xdc47a409d8f9e))) (q (q (w 0x74e22081d28467 0x6212ec4570031 0x110423542a78736 0xb66220846c8557) (w 0x62170c4410741 0xdc13642ed889a 0xbbe01b838e84db 0x62179c0370715)) (q (w 0x119400c42f588c2 0xcb601b84908617 0xc52198c0370919 0xdc21543158882) (w 0xd2601b838c866b 0x621adc037070d 0x11040e741c7838e 0xd7e2318018839f)))) (q (q (q (w 0x99a0e4c1c90031 0x11041cf4267806e 0xdae22087e486cb 0x621b6c8190031) (w 0x110449e43838fee 0xe1e01b88d6870b 0x306a1c4c8fb0031 0xdc0ea438b806e)) (q (w 0xe36220896c83ab 0x1aba0a7c14f0031 0x254c00c438f8882 0xe7e4f980188737) (w 0x28921d0ca750031 0x110426343bb8882 0xf4e3a280188787 0x2ada1ebca890031))) (q (q (w 0x2e4c00c43df8882 0xf8e5c8801887c3 0x621f5c9490031 0x22c400c43ff95aa) (w 0x103e2208b968803 0x62215cbc10031 0x263400c442d9442 0x10fe22089ae885f)) (q (w 0x62226c72b0031 0x206c00c444f984e 0x23ac00c4453806e 0x116601b8c5288af) (w 0x6222fccb30031 0xdc343446193ce 0x11962208c7c88c7 0x2612235c441110d))))))))) (q (q (q (q (q (q (q (q (w 0x11041f3446d8882 0xfee22083fa87cf 0x621aec35d0031 0x22bc00c41838306) (w 0x9a6220826888e3 0x20b2246c9a90031 0xdc34d4491806e 0x12be55380188953)) (q (w 0x316225fc0371545 0x334400c44c7806e 0x1356665801889a7 0x2eb226bcb450031) (w 0x11043e744d9806e 0x13ae01b8c8a89cf 0x62276c7fb0031 0x235400c44f194b6))) (q (q (w 0x13de3a5801889e7 0x6227dc4411949 0xdc38f44fd8b9e 0x144e55680188a13) (w 0x4a228dc0371395 0xdc3204129806e 0x149601b8ba68a43 0x14b62208037118d)) (q (w 0x6214fc037053d 0x1104280454f8dae 0x9be13780188a03 0xc322abcb6f0031) (w 0x11042cf430d8882 0x4de01b81368ab3 0x622b5c4411529 0xfe400c45738fd2)))) (q (q (q (w 0x164601b888c87f3 0x622cbc85f0031 0x11040e8417982f2 0x110407641d1806e) (w 0x86e10d801881db 0x621a1c0370685 0x112400c45999086 0x15e622085788893)) (q (w 0x6210fc037043d 0xdc359459b91b2 0x169e47880188b3f 0xde01b844110fd) (w 0x622d5cb890031 0x10c400c4487890e 0x4d609a80188863 0x622d6c70b0031))) (q (q (w 0x4f400c415582aa 0x5f60be8018827b 0x77a0c6c18d0031 0x228400c41df8882) (w 0x876220821c8b67 0x27200cc23b0031 0x322429e409d8882 0x1a4c0fc83e48477)) (q (w 0xfc44283ec8883 0x56c0ce8afb07e2 0x2b5c136403f8282 0x1f408080eb047a) (w 0x5d401f8bb1010e 0x65c0cf81ad02e6 0x504058815b033a 0x289c0f981810266))))) (q (q (q (q (w 0x3ae35685ec807f 0xc2136cc8700d1 0x2405d80bd0246 0x20e0f1808300fa) (w 0x74c041807d058d 0x26fa041c2090942 0x56c66c40bd8232 0xbca0e9ca55080a)) (q (w 0x10c54042c79596 0x95c22143ed8d1e 0x16ee4c7806884af 0x1a22e5c25700d1) (w 0x10c2ed45cf8cfe 0x282c03445d78b9a 0x194c021866c8bdf 0x189620d80688c0b))) (q (q (w 0x263a22ec45d0661 0x15da31cca0b079a 0x59c05746419136 0x1a2324c00700c6) (w 0x106c2f5465797a6 0x20dc0cc46618bc6 0x59c17088648cd3 0x19b638a899482cf)) (q (w 0x9423d83870b91 0x9540ab85c08cdf 0x19de23d83868ceb 0x19be2e986750cdd) (w 0x1da33dc7d300d1 0x16c220ec4e5083a 0x1a162df80770086 0x36e12a80db0bcd)))) (q (q (q (w 0x1492343cb290be1 0x8d462e468b86e2 0x2efc160468d818a 0xda4179469984aa) (w 0x1a7608c801e8d37 0x17b234fc7a905e5 0x1ab612a82c114da 0x1abe2f68a6d0bc5)) (q (w 0x174c2ea89f10b91 0x1ade386820e8d67 0xbca35dc4eb0b99 0x244c2e846c1867e) (w 0x1b361b882f28d8f 0x16c085833f0b9a 0xbe417746d18af6 0x1b5e0ab856a8dab))) (q (q (w 0x9436880150d75 0x1b4601485da8d77 0x4642e1824b17bd 0x1b8e45a857a8dbf) (w 0x2fe2376c3690691 0x170c29c857b049e 0x42c08c8117021e 0x44c29c46ef8ab6)) (q (w 0x1bc608a85c30e7a 0x141c10586b70009 0x1bbc085811b0b86 0x1c22283c6f10af6) (w 0x37403781090092 0x1240d6806c80df 0x12603081090e12 0x12407081030e99)))))) (q (q (q (q (q (w 0x14030806f0d02 0x14e42e388db005e 0x1bbc378857b0a0e 0x271c65d40498216) (w 0x6b4423406f805a 0x42c037800500c2 0x1cf42e140498092 0x124037c57b022a)) (q (w 0x376127871a8093 0x156c06e81190b85 0x14e2024c06f0092 0x12024c0490a0e) (w 0x156c29c806f84c6 0x15ec085810f0226 0x37408a85c281bb 0x214403440dd8af6))) (q (q (w 0x98e1e281e081c3 0x37216bc47b05ad 0x20dc5e641f183e2 0x17c0cd81990a0f) (w 0x217408585c7035a 0x170c08d853900c2 0x7c606e800503e2 0x45c29c81b70dbd)) (q (w 0x156c08c85c301ba 0x2d642d140dd83e2 0x107c03441f18baa 0x175420a80e08b47) (w 0x171e15385d081c3 0x21da35bc2a70529 0x1a436fcbcb06e2 0x2b5c49886b90692)))) (q (q (q (w 0x135c1788b0b0f6e 0x9343bf816d1346 0xc2c2678aaf190a 0x85c61883008ddf) (w 0x3264072886c8de3 0x135c5158381035e 0x39600582890532 0x236c56b86f100d1)) (q (w 0x25a43e983cf086a 0x6bc4738257153e 0x39448281bb0372 0xbd437787970616) (w 0x8ea1e7c2f50d8a 0x13a45ab86b105f2 0x88c034423b868a 0x18ec0888423054e))) (q (q (w 0x1458f83528223 0x9440b68ad717ee 0x42c3ac83df0447 0x42c3ac8222886b) (w 0x241414780e48447 0xc2c26781bb0e1e 0x181a072c40b0996 0x108c1928ab30466)) (q (w 0x5ac54f800505d6 0x29545ba87b1035e 0x95c11180e515ae 0x42c20581d70eb2) (w 0x88e444860681cb 0xd4a072c43501c9 0x21e40c78025068e 0x5cc1288af717a2))))) (q (q (q (q (w 0x4542be423382da 0x75c11943538bba 0x3c034423381ca 0x140421280110562) (w 0x2e62007c40b07fe 0x6bc52c8005041a 0x295400788b90546 0x102c265846717a2)) (q (w 0xe040dd874e801f 0x132c233800f15ae 0x24c420581d7099e 0x8cc0728bd104ae) (w 0x2c140d78bba801f 0xd9447385ba81cb 0x95c49888ff0467 0x102c1ff850117a2))) (q (q (w 0x8ca21acaaf04a2 0x94420583ff0a02 0x51c0038b788467 0x6bc17081d912c2) (w 0x1d4458280e511b6 0x24c40eb84350466 0x95c128840b07fe 0x25720a3caaf17a2)) (q (w 0x2f2c03441d9874a 0x51c12883de8467 0x940fc84e8874b 0x1a421ac1d7042e) (w 0x944265845b1262 0x2a7c5da82570816 0x2040eb814712a2 0x75c4a88a9f176a)))) (q (q (q (w 0x20612b81471262 0xbc41768111153d 0x1f1c0ec8025035e 0x18a420483cb1172) (w 0x94420584cb0436 0x76612b867a8223 0x132c0eb828f079d 0x86e2058251074a)) (q (w 0x22e40ec81af153d 0x20408884350436 0x116c0a3893103ae 0x102c12883a50996) (w 0x1ed432b408184ae 0x8a451c411184ae 0x98412b81111896 0x154425f863a8223))) (q (q (w 0x5ac3db82ed0222 0x204529819f0376 0xda40a3800f1262 0x9441d284cb099e) (w 0x2ef2040c6e50816 0x75c5e8875901ee 0x1a41968c7681ef 0x10740344111878a)) (q (w 0x172a0ecc1af028f 0x86e280893101ee 0x91c5da8bc9153d 0x8a62f4861b153a) (w 0x6bc56285191271 0x86c1148421153e 0x8a61b280f703ae 0x108454f8ac5131d))))))) (q (q (q (q (q (q (w 0x162c3c485fe874b 0x2040eb83a511ee 0x8a6114836501ee 0x95c1d2c50104f9) (w 0x17f2114c0f70452 0x250c26743138626 0xf3457b82e10dc2 0x1962072c40b01ca)) (q (w 0xbc437640c5818a 0x20407283df0efe 0xf3e0eb800f0452 0x102635883310c75) (w 0x108c45f8bf7153d 0xf7c3bf821b02da 0x394205838501ee 0xf3c0eb80810452))) (q (q (w 0xf3c412845b0812 0xf7c0b98439078a 0x102c0eb822901ca 0x39607b80811262) (w 0x164a10dc1f90661 0x8a610d80c5818a 0x135c1ba85a3075d 0xd22198c5730066)) (q (w 0xdd61788593134a 0xdd410d80a30691 0x3dc040800f1262 0x10ec1788439078a) (w 0x1dfc1ff43758816 0x20140e643858816 0xe041d184310b2e 0xbd41c282dd06ba)))) (q (q (q (w 0x75c1ba8b050ae6 0x85407280810816 0x94c11d8928839b 0xf1454f82150812) (w 0x6ec0078931086e 0x2f5c1b480f7035e 0x3941ff82dd004a 0x133c265832b0702)) (q (w 0x20420581cd02e6 0x8a4189421583ae 0x24c421b83c5042a 0xb7407283ff01ee) (w 0x204265832b0702 0x102c0e68173099e 0x5cc3d5821a839b 0x102c64284cf0be2))) (q (q (w 0x7643d542159262 0x17c42f586b90436 0x86c33541d984ae 0x10dc03483c5083a) (w 0xa6416e8bc90de2 0x91c265832b0702 0x3c498840b03b2 0x85407b82570102)) (q (w 0x5cc38741d9839a 0xc2c18f8b0708e2 0x8540ec8bd70702 0x7660e680e50102) (w 0x2f5c3008217028d 0x2f24265832b0702 0x17dc2ee8247099e 0x204498840b03b2))))) (q (q (q (q (w 0x2060e680f704ae 0x91c0b983310bd1 0x73404083ff15ee 0x95c498840b03ae) (w 0x1bb2040c0e501ee 0x5cc21d82f1001e 0x116c20584c9059a 0x97c034400f8102)) (q (w 0x51e0d98a528103 0x28c20e6c3d109ed 0x2eac0e841d9856e 0x1d642b88baf0162) (w 0x1fd210ac10b031e 0x2c4127810b17a2 0x19543ee89948437 0x7cc45988ce8453))) (q (q (w 0x105c03b8beb04f2 0x93c08584e50452 0x2c402480990052 0x2fac46742298072) (w 0x2c4085825509de 0xa410d822900d2 0x85423d8501049e 0x2c2c1c7421b8072)) (q (w 0x2d341c384930c02 0x17dc51685010bf2 0x2f605e85f70546 0x2f2114c0cd0211) (w 0x85410d869d0886 0xdf41bd803908f6 0x63c08c8b62817b 0x1b2210dc0bd042b)))) (q (q (q (w 0x43c2c48039102a 0x86c05e80b10092 0x157441085688093 0x1242aa80390052) (w 0x12610d80bd06d2 0x2f62be81130a75 0x9b210dca0b09d5 0x202405d423b8a02)) (q (w 0x25403f80ee849f 0xbba03fc32f1926 0x11ec012409585e2 0x1cdc33a82ea81df) (w 0x9542eb85c10052 0x3bc00a80690d76 0x3be1d280158a02 0xd40fa850d0a75))) (q (q (w 0xb0412b82f90242 0xbbc00a80ef04aa 0xa6418240ef867e 0x141c0a583b71452) (w 0x66c02f8071005e 0x6b402788470332 0x14250806110ba 0xb6403f80ba80bf)) (q (w 0xa6441b88f90136 0x31c41db83050542 0x1fe24f84a1000a 0x94e05082d30a1d) (w 0x93e091824f10a9 0x1e619780ab00f1 0x5c40a5807f00e1 0x1f140cc819b02de)))))) (q (q (q (q (q (w 0xbc04f8253035a 0x18412780790182 0xbe091849f000a 0x2cb203cca0b03a1) (w 0xbcc03fc7dd082a 0x9423d850100d2 0x30662788248157 0x6640a5c4990155)) (q (w 0x1334265836902e2 0x2c4060827304e2 0x3065e880290216 0xb840bf815b0295) (w 0x130c1c089b505c6 0xb820b7c3691286 0x5c40cc8969080a 0x9c424a816f099e))) (q (q (w 0xa408580b104e6 0x5be060846717a2 0x5fe262817704ed 0x5fe0bf824d099d) (w 0xf0c13b81ab0295 0x3040b7817f06d2 0x49408580b117a2 0x30601481210202)) (q (w 0x52e24c826d176d 0x5be56381ab0cd1 0x2340b782690295 0xaac14d8321065e) (w 0x404012847b0a02 0x73c06080ff01f6 0x662060c0b10052 0x9a40a581ab0dba)))) (q (q (q (w 0x9423d85010182 0x30601481010162 0x26520a5c1d10049 0x5be31885c904ca) (w 0x5fe2e6882f06ad 0x49c090810b026d 0x2c1405541378182 0x1f2c0cc81f502e2)) (q (w 0x2c409b8b1f0356 0x3ec08081250216 0x4de09080c11596 0x77a127cacb0155) (w 0x93a129c8d10372 0x97c2eb424f8162 0x10e415e884c84cb 0xf3447f82530372))) (q (q (w 0x49c090810b049e 0x4dc3428265024a 0x18ea127c0b10182 0x108c318863d197a) (w 0x1a14132824f0296 0x9408580c1026e 0x6cc59d40c18162 0xbca127c0b1026f)) (q (w 0x15c2136cacb163e 0x1cbc59682530982 0x9423d833f068e 0x2b2c28082f30162) (w 0x9b639c825384da 0x1eec12780f30d09 0x1eea127c711169a 0x93c38d8af7169a))))) (q (q (q (q (w 0x9423d85010e22 0x94c13680c10162 0x94e01a80da849f 0xe1c2c289070bc5) (w 0x1632136c47b061e 0x8cc187826d1276 0x14495847b0a02 0x3041298acb049e)) (q (w 0x12119c0b1004a 0x13042f6426d96fa 0x30fa138c5f30bc6 0x196a139c47b1042) (w 0x9cc32a86310982 0x24ac119826d04e2 0x1404565824f000a 0x304129802508f6))) (q (q (w 0x2c242e442338162 0x30bc119424f81ba 0x31bc64342738182 0x9cc342806904ef) (w 0x1404012847b0466 0x8ce05880c104a6 0x141b480490155 0x9a4058870d0dfe)) (q (w 0x13ba129c2330182 0x30411982530e1a 0x14045a640c18162 0x11ec5a6423388f6) (w 0x94c5be85ec84a7 0x143df83870bd6 0x14042f385e30aba 0x27aa139c01708f6)))) (q (q (q (w 0x9e6187836105ca 0x4a14dc50109d6 0x1841bb89ad10ba 0x305c35a8223033e) (w 0x216c2c9866b0c52 0xa6c1a287150386 0x11ec1c380050182 0x9e45a5422384aa)) (q (w 0x14041118607068a 0xb82111c2550182 0x5043898865007e 0xa6e002838d0142) (w 0x1e1c07884150b1d 0x5d40828101074e 0x6741f8882102e6 0x11ec1cb8afb032e))) (q (q (w 0xaae5be815b04aa 0xaac09c87bd01c1 0x95400b847b16fa 0xb841c8821a81c3) (w 0x88c00b825501c2 0x5c00281f30536 0x86e12a852c81c3 0x19ca070c36f01c1)) (q (w 0x1a463d841516fa 0x5c23d850101c2 0x1952070c00504aa 0x88e20a8bcb16fa) (w 0x11ec28080e10716 0x19a2070c005002e 0x18442e84fb035a 0x2dd460b42ab800a)))))))) (q (q (q (q (q (q (w 0x70c42d85850556 0x18342fc85c90c7a 0x30414d80e10c62 0x25542b840e183e6) (w 0x1a413c8415163e 0x15dc2b2856906de 0x1404070818f0abe 0x95400b847b0182)) (q (w 0x2df42b840e184e6 0x106c20a80770ade 0xb8415a429b8846 0xad61e68a531066) (w 0x11ec280829b00d1 0x74a15bc255002e 0x282c07584050db6 0x86c00b40eb882a))) (q (q (w 0x56c17041d38a02 0xaf60cd81971562 0x30428080eb00d1 0x1412a801708f6) (w 0x10543de85d481d7 0x258417041d383a6 0x4e40ce83bf10d2 0x132c267849503a6)) (q (w 0x3ac0b5800502ee 0x3ae11881f30412 0xb5c20a85a10c05 0x74e12a80c1033e) (w 0x10542ea8b030579 0x140407581d300d2 0x95400b847b03e6 0xad2075c209000a)))) (q (q (q (w 0x3ac0d781d395ee 0x38413982b7000a 0x2fec0b9840e81d7 0xad600280c1041e) (w 0x83c15bc1410579 0x342166c0050182 0xb32169c29707b2 0x13d42ba42b5856a)) (q (w 0x3ac15a855f0536 0x5c23d80c10a02 0x3ae070827304aa 0x14945ba82ab0a09) (w 0xa6e060860d06d2 0x284389811d01d9 0x2794107858502ea 0x18ec1a2829b059a))) (q (q (w 0x3042fc8631002e 0x12cc2a140ed800a 0x183412a82ab16ea 0x39431b80c10bf2) (w 0x394346858481cb 0x159407682090b92 0x38407586310bf2 0x7cc060850104e6)) (q (w 0xb040ab84c681c3 0x17e412285050c1a 0x8b4082875c81cb 0x3040ab80e508da) (w 0x3840f98565000a 0x1c4c112875c81cb 0x6640b9846c81d7 0x40c08280eb02ae))))) (q (q (q (q (w 0x76c35d40ed800a 0xedc16882a106d6 0x4e403c8731043a 0x91c0b982bd0e32) (w 0x70411687bf03e6 0xeec060820f045e 0x9423d80ed000a 0x5d6076822d048a)) (q (w 0x5d40edc1730e01 0x55c0768005045a 0x2de449240ed800a 0x2bdc17087b902be) (w 0x2dda0bac8ff0722 0x31e42bc82470f46 0x5d42b8825306f2 0x158c2b3820d0426))) (q (q (w 0x140407080e501da 0x2ec426840e18182 0x95c63c855b0d52 0x14b42b340e58ac6) (w 0x392076c571082a 0x2502072c379048e 0x91c12285771596 0xf7c320421d8462)) (q (w 0x5d458f8575043a 0x38428080e501da 0x15a42b280c1031e 0x29b444d867281cb) (w 0xf740ab81750ad6 0x29b40ba8655000a 0x48c02f802e81db 0x151c0d481e0805f)))) (q (q (q (w 0xfb202fc5fd0caa 0xd0c3a441e18dae 0x11a402f8b4d0dae 0x94280847b078a) (w 0xcfc250802f03c2 0xf7406083ab01da 0x11b202fc00502ea 0x3134505823102ca)) (q (w 0x1b5c31e40ed8f0e 0x18dc0d482c101da 0x29ca076c63108f6 0x17e4076854300c2) (w 0x94060817500be 0xeea02fc00507ba 0x50c54c40ed81ae 0x2da0d4c0090016))) (q (q (w 0x41c466830d00fa 0x27dc49981050202 0x6a40ab81af17ee 0xb820f0c00507ba) (w 0x19449381430d42 0xb4408083c8843b 0x8bc03e87810f96 0x144406a809b1406)) (q (w 0x1f600281650e62 0x184011846911dd 0x1e2011c025000a 0x4c04d80231642) (w 0x1f4170858305a6 0xeac02f81e1043a 0x141ee80ed004a 0xd428085ee8047)))))) (q (q (q (q (q (w 0xf74012847b0216 0x27ba02fc023000a 0x1840828ad7048a 0x17c01180c10d42) (w 0x91c21f4079800a 0x1f4501849d0942 0x1e41db81430026 0x17c03981650e62)) (q (w 0x17e00283dd01da 0x2fdc56b80cf171d 0x14011805f02ae 0x8e07080c101ca) (w 0x90202fc7d70211 0x1e60a1819510ba 0xd8a03ec6d310c9 0x88c31840ed8f52))) (q (q (w 0x1404034800503c3 0x30400b847b1346 0x38400283dd0046 0x2df42c7421d8152) (w 0x161420d84150b1a 0x2c9c0ad8660844b 0x1a400b830f044a 0x141ee89a30a02)) (q (w 0x87423d80c101c2 0x4740548023002e 0x140411280688483 0x89600b847b1346) (w 0x128450583b704b5 0x1a1c360827398e2 0xa6e1b8830f0d16 0x268c280822500d2)))) (q (q (q (w 0x11ec06080e107ba 0x8740548023002e 0x9040ce811d0216 0xac2120c0050202) (w 0x4c17c80d104c6 0x17a131c3ab0ed6 0x4e40a18263019a 0xf744d1819d10ba)) (q (w 0x11ec06080e1000a 0x9040548023002e 0x53418a4263833e 0x23604d808f011a) (w 0x18c0c9851110c9 0x4e43eb414d80ca 0x2340a6819d0212 0x90400b847b1346))) (q (q (w 0x8c00283dd039e 0x23606080a901c2 0x67413181430a81 0x23408280cd0196) (w 0xa6c275408d800a 0x268c00b819d044a 0x8c070800507ba 0x30456b821d0152)) (q (w 0x73c0c9807c839f 0x5c10e800506e6 0x1f612080a90046 0x2ec05b81d90061) (w 0x41c0c9814d011e 0x1bda0c9c00500ca 0x17c06689350d2e 0x67442e81390286))))) (q (q (q (w 0x70c03e808d0326 0x38400283dd1346 0x8c00b847b0182 0x1a202fc2410152) (w 0x42404b866d04e6 0x64c0ce8143138e 0x11ec06089a30a02 0x90410e8023002e)) (q (w 0x38400283dd002a 0x17c2e186e30152 0x38400283dd0182 0x31c202fc19f0152) (w 0x1a2c2f686870d82 0x1a42be87a9082a 0xc3c23d89a30a02 0x177429d811b0bc6))) (q (w 0xcfc139890a80fb 0x11ec2808069132a 0x3340848097002e 0x67442e81430026) (w 0x17c2f0807d0326 0x141ee89a3002e 0x2a401180c101c2 0x2fc241043a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1425561),(7,16980516919),(10,119309226369078),(11,1523798),(12,15167537238),(13,96768768417927),(15,83567246057496),(16,534852967607865303783185719431),(17,127006143307800),(18,1491030),(20,16980123835),(21,1117021910607003767),(23,9187451427394153554065),(25,16711630971),(26,102816552321087),(27,64878904459326),(28,704545),(30,1085473625417834649),(31,76170997645868412746195094),(33,8389353535),(34,1116992771334193214),(36,1139532211961094177),(37,1121499123901980838),(40,106114750734351),(43,139101174456495),(45,100066296062006),(47,8523192992656614621299),(51,139104396075234),(52,67078129041470),(53,14026924169),(55,106113610752145),(57,129205704024239),(59,11677450286),(60,38385353034264048441410118232545771553),(63,131951596789849),(64,549504033107664943),(65,5050854837628040146489009100734579),(66,1117021358502363198),(69,842266599142613106),(73,1121528811051483319),(74,14026473504),(78,623996737665291319379556417592),(81,105563586011200),(85,72542264476330952212594720),(86,138548129783824),(87,8486322025257252274310),(88,1581239),(92,7859263322892843270280),(94,837755302262030369),(96,15503728755),(98,1116978477548396571),(99,8855256894083166822423),(100,1139547609016713330),(104,15570853990),(105,7158178969948368552070),(109,16912957503),(110,12214255649),(111,128655075237994),(112,127006009090072),(114,1040434328461271064),(115,12885876800),(116,12281446447),(117,69822365989283351690920078),(118,56220806545720441825607706),(119,65590941117152717175636000),(121,549504031027347503),(123,139104395730999),(124,8523238035801391882410),(126,864758206584176687),(136,614088990242728314536968306744),(148,549495785227149374),(149,864786796302450751),(150,12953297049),(151,62871263855890825760309384),(153,1058472918306521134),(154,8671010148424208146546),(155,74962293016045332221657240),(157,15772434607),(158,136904902140018),(163,9335137998012799221935),(164,8486344547653704138899),(165,100063276548158),(166,1040428832446890127),(167,134155586928754),(168,4464643547224429158422),(170,76473745668177118855872626),(179,69821923213377438257037427),(183,6715398532393264144462),(186,1121528813870080115),(188,1117021915707727986),(190,1121524962625994785),(191,819740901806399542),(193,129208120066162),(194,138554169442397),(196,31903764036454275558433567751264149518),(197,106115422748829),(198,1135044010999431201),(199,105563317084184),(200,549499633517707319),(208,4058639516323945988113),(211,8892375585306732527791),(212,132506654728327),(227,102816619585650),(228,100617327632498),(229,127005338222727),(230,9335174024612338540658),(232,63229301284926),(233,9335174030110903107699),(234,170161456621576387110593497139729249402946),(237,1040435430053765290),(239,9187564043224569217139),(240,11744960602),(248,72542264575382653808066592),(250,138550948839487),(251,864774697379110967),(253,1053947874109210688),(255,1085473625686122641),(257,508956790973792285),(258,83570467741777),(259,1121528813870129312),(264,1139547607540310130),(266,105563586494497),(267,128655746359360),(268,101167352037519),(269,549502383840485435),(270,127003861606490),(271,544971292194054161),(272,16643973198),(273,96214717251663),(275,127005874454574),(276,720662262109552779),(281,517976085393694782),(284,1085494516138827951),(285,1080928789472985135),(286,1135009371148263485),(288,127004398788723),(289,136355214286967),(295,131953609867318),(297,4501523530070524289086),(298,516155),(299,12885418039),(300,12885418031),(301,129207784300714),(302,134154512908402),(304,1062978720179241074),(306,138550679429167),(307,292768064666533920),(308,139104395731059),(309,127008761110703),(310,16175161497),(311,6899906522572792053874),(312,76171181910613627410825274),(315,869282699549728815),(316,2535603292586757341266633493766223),(318,67077591777335),(330,129207784399023),(335,1134990674820202528),(339,129208120270962),(342,8560154041395446489175),(343,9150639008438073278528),(347,1040432131049119859),(348,770174366729855055),(351,4243233078744013488178),(352,639039),(354,55616491349509745386061958),(355,138548934803488),(359,563016478237351961),(360,13691871370),(361,136355549569126),(362,50032745603101),(363,63229301284923),(365,8670987644720930898090),(367,1121528813870227632),(368,15705333875),(373,139100771664029),(374,134705409581170),(375,5906235424),(377,6174736416),(378,139104933027954),(379,508963937799643183),(384,136355146326136),(385,138550679928951),(388,128655343706179),(392,9187564043223495475352),(395,14228807826),(396,16913350779),(397,842273747377414207),(398,545000431937011782),(401,9150666051479267631239),(402,864793393238073377),(403,1121502421832695961),(406,545000433077911608),(410,508967238281003056),(412,15705071739),(413,4464643538427194843158),(414,35667554893689309088047126),(416,549504033107746875),(420,6174670880),(421,127005338452103),(422,517962341498339350),(423,9335174031757284933784),(425,864793393505976353),(426,16644776088),(429,6174736464),(430,1099002566376079474),(431,136905641074802),(434,15436898419),(435,4501523517975896342554),(437,9298280537014675341427),(438,1017928977057505394),(441,6862977013326143496327),(443,1040428282691068039),(447,596747853951963501626255376520),(449,842273746773524594),(451,531483586009358398),(452,101167351881842),(453,67078129041467),(459,129204361674891),(460,15436529783),(461,124259378307186),(462,136902150979737),(463,1058472920589443186),(464,1099007516862759026),(465,15705358563),(467,14832722058),(470,35667370430758769427931215),(471,1139547611097399374),(472,52593992161863209826377774),(474,129207784259722),(476,8671010148973494411327),(477,6899902034917157068915),(485,626470506366937841476809498769),(489,1139547610090455154),(491,1135043460707270770),(494,1040432681274695833),(496,842274297670066290),(497,846779546565165170),(498,12483256440),(499,15436013683),(500,8486150840086859743246),(501,842274297670320242),(503,1117019713463271574),(505,1058470170803527855),(508,1058472917770256498),(509,85769893863452),(511,1139547610761625714),(512,138555109695602),(513,475425499119963077404219588671),(515,129206375235754),(518,4464404833902378016800),(526,11677851755),(531,302093037066671931799896522784),(532,1135012665119735840),(533,1139547610493157490),(534,8338874179505261527154),(535,1058449279075934322),(537,4353895520541424082966),(542,160629894382547443879281153818676974141446),(544,837769594503962681),(545,12885426239),(546,132506721837198),(547,1022413333821800586),(548,8671010148422463479922),(549,74962256289176073404088348),(550,1139547609419415666),(551,124256760512626),(552,15571148995),(553,53801811172330366824841242),(554,139104932028494),(555,9335174026812368273522),(556,64878568759355),(558,4612231018861204144184),(559,6899911046513921441906),(560,9298181398442399359055),(561,292764765259038737),(562,8486285963469381099566),(564,16107307089),(565,16643973235),(572,139104597401793),(578,103366643802273),(579,1058472917166243954),(580,9335137998011658223760),(581,136355079987412),(582,9335174029561080250482),(583,71031291808897980530016319),(584,594258372572307204928996835390),(585,1080969473886650401),(587,69822365957758153963716671),(588,102266796621887),(593,9187518983037966016687),(596,453131393597983050157349142554),(597,100617059156103),(598,138553901146214),(599,124255217016946),(605,4612235521361185693788),(606,15704973435),(607,50582836740113),(616,7158165463547801387146),(617,1139547610694262898),(618,1139539910891855986),(619,107214867447922),(620,563014831990071355),(627,1135043453391888462),(628,545000433883209784),(629,517974436394754110),(630,842273747041992818),(632,1139547610090733682),(633,16376160370),(634,4501550554418610970686),(635,1139547610493419634),(636,15704932475),(637,1040427732331274355),(638,1058472917434712178),(639,563012083009683516),(640,1007731),(641,102264782938136),(644,6862873390397438509088),(645,783706608773414958),(647,1121496924475826326),(648,124804368777350),(649,1058473471284396146),(650,121510599155912),(651,1035908187906162790),(653,47834124779545),(654,3800470679781707800623),(655,1080944184179867760),(656,581890458266250487958012887072),(657,111608014168134),(659,15436013658),(660,138555109081181),(661,136352328261695),(663,1116972981198831736),(664,1053922586415644778),(672,657604719695413264),(679,134155587002482),(683,102816619380850),(684,15704481907),(697,139104932823154),(700,1053969318680060019),(705,1117024664487215270),(712,85771571363872),(715,1139547610694631538),(716,76473745564581683512410226),(717,581890458266250536891381235826),(719,48383813427217),(720,292768064666533936),(721,549504032638099518),(722,106114617442446),(723,124257364795506),(725,100616455217266),(726,1085496718316232818),(729,131956629979247),(732,7084333434208688529440),(733,1053968764830138430),(739,8670992131822111735862),(743,1080990362594361406),(747,138550679429174),(754,1085493966584332463),(770,138554169442367),(785,139100905914414),(786,549504032906534974),(793,1058472368484516015),(796,136904903041135),(800,9297843610326659235864),(804,1058472368484507787),(807,16912957563),(816,128655343607866),(822,74960115948913829874155542),(823,70728875850522587749376054),(827,4243233072146943696958),(830,62127709175878),(831,16108011631),(832,121510599205058),(833,544997684231815238),(834,16912859182),(835,9150422815860589289554),(836,35667370426252419142180911),(839,105565330817087),(840,6899906538516784439359),(841,102266796204086),(842,16174669963),(843,544971292731129894),(844,69520097334600588331769919),(845,14831779872),(846,10201079841),(847,837755298503933984),(848,1058448728514674830),(849,1080966727188471920),(850,606627495841284146276619214903),(851,828762948495417479),(852,12550791307),(853,131951865233501),(854,1080966171056398368),(855,1080966171056357408),(857,8855491097755055079478),(859,1058472918575865970),(860,15704998011),(862,15436030071),(863,16644882551),(865,136351656632407),(866,16644489335),(867,569507428439228404984684601398),(868,4243161012903638130713),(869,102266258858047),(870,50033684906013),(871,1139543212648169617),(872,869297544634531894),(874,48383813484561),(876,132506923163787),(878,16980541611),(879,128653330341981),(883,80273610948694),(884,1121530463808970936),(885,6457081085311338004614),(886,14831714336),(889,80273610948698),(890,1134987379708313724),(892,837749804301860922),(893,126459004706894),(895,139102986444960),(897,1085497268072161425),(898,85767141728281),(902,139101174358176),(904,85772108152865),(905,1040432131183337622),(907,102816619552903),(909,12953550993),(912,463924643527909414),(913,136351925067834),(914,105560700477504),(915,131954281144384),(916,58639839069356077190865030),(919,138548666663001),(920,1058470169796796554),(921,463919145969770518),(922,102814740168794),(923,105565331505215),(924,85772108693537),(925,4464575984432314523670),(927,138553901154423),(936,136905372786883),(938,1121524411997741135),(939,549505682375368766),(940,139104395731104),(941,837736055506984977),(942,1040432130981970062),(943,16912195662),(944,12483256398),(945,105564794118208),(946,15503745190),(947,1035911484024758359),(948,15435948118),(949,80273610948686),(950,1135035757279961163),(951,1117025214578606256),(952,1135039063197188110),(954,102816686727315),(955,16643973210),(956,132505715417264),(958,1116998272919207993),(961,131957099815024),(962,463918595677020185),(963,563014831990071358),(966,8634112156672665083962),(967,103366643761203),(968,1053928082161393692),(969,35667554709024130031992854),(970,481935193411149850),(972,30575793745681680264998916001652392071),(973,131953878589552),(974,594269253052257689181245603902),(976,571996609764109536384279568406),(977,139103993028785),(978,4501523500381562552346),(979,9150665990447110414368),(982,139100771729565),(983,129207784136843),(985,129207784038539),(987,1139543212648317098),(989,1080949682677350433),(990,517946396499173414),(991,12416393279),(992,1117024657037000736),(994,12685009038),(996,1058448728581857422),(1001,15704383535),(1002,136905372786769),(1005,7084252354570109820987),(1006,131951596798041),(1007,132505111371936),(1008,128653061865561),(1009,121510196502728),(1014,8486326530506415587462),(1015,684627416971264024),(1016,131956831346800),(1020,8855139765306268057628),(1025,102264782659642),(1027,14564253830),(1029,15906332826),(1032,553993337540182041),(1034,85772108242972),(1035,128655075270710),(1039,4501523518525920698394),(1042,16980541660),(1043,1080913394498396192),(1045,8523269561548874596490),(1048,62127709175822),(1049,1121528813870252208),(1051,8523269556600267137170),(1053,544997684231471129),(1054,106665581437103),(1056,132506721984672),(1061,136354877866095),(1065,292768064666533913),(1066,693638465322098830),(1067,100615448510488),(1070,86321931640974),(1072,1121530463808970968),(1074,127008760971398),(1076,14832722063),(1078,103366643802266),(1079,3948067152569081397327),(1080,54103895071279337860964374),(1081,481939042305957930),(1084,1035927981665894553),(1085,463918595676954641),(1086,1121530462130856089),(1088,864776895597092923),(1089,9335169500118231785624),(1093,8634098644228005576842),(1095,116009685147786),(1096,517963990832963654),(1097,3837386685927263756335),(1098,463043378348817685419123589183),(1099,684626314170916880),(1101,68725584363552),(1103,563017029738184778),(1107,1116981228810993680),(1108,1116981226327212048),(1109,9335174029561080512725),(1110,106113677271068),(1115,1121528812595069073),(1117,47833453879321),(1119,14295900304),(1120,106664910053514),(1121,128655075172406),(1126,12550815898),(1129,4353827965996921970713),(1133,1139532215182966941),(1134,4612231017210325721117),(1135,544971293200973849),(1137,4353895526037841174575),(1138,132506923434129),(1140,124806851911818),(1142,47834259185689),(1145,138548666654744),(1147,1035913683047768091),(1148,9335115465721481019580),(1150,7158178974346951868550),(1151,136905372786896),(1156,1080969471873433647),(1157,136351924822074),(1159,824254399454986286),(1161,4243215057748501389391),(1162,864786796168028223),(1163,864758206583922735),(1164,109407245885465),(1168,85769356927004),(1169,481935193277063238),(1171,9150666051479267565703),(1173,106115422871712),(1174,132504104689824),(1175,138553901154415),(1176,974903),(1177,1085464276884332678),(1178,1116979029653635192),(1185,14832705692),(1186,9335115446472846041134),(1187,139103993299101),(1190,126452226637917),(1192,1139547061341700271),(1194,616566985867709920896671506464),(1195,1134992873239355453),(1196,100617260572735),(1199,9187523502581048852632),(1200,15772238001),(1201,62128581632032),(1204,1044962122311057582),(1207,106115490054319),(1208,9187564032779745771696),(1210,1121515617918664857),(1213,4169459600052776476686),(1214,139103993299146),(1219,842273746773524627),(1220,6604483882421463040082),(1223,15705358447),(1226,517963990832963606),(1227,1085494517279621265),(1228,126456320450662),(1230,136355548889177),(1233,105565600006207),(1234,136347495669789),(1242,127558852821192),(1251,819741454247182390),(1252,102816619479187),(1254,68725382848541),(1255,132506923581627),(1256,1116992773347090489),(1257,864787345521631265),(1258,1058448728716075162),(1259,563016479981961241),(1261,864793393237540897),(1262,129205167079563),(1263,1080969475363045439),(1270,1085463728873414798),(1274,72846377854976078946623630),(1275,132502896590990),(1277,11745411214),(1278,1085463728604979342),(1282,1121528814138876080),(1283,85771571306524),(1284,126456320352314),(1285,16108044399),(1287,102814740168732),(1289,3984978655114472939567),(1292,105563317993505),(1294,6899906535768877908119),(1295,873796744135131270),(1297,35667554925223303646330918),(1301,8523413684433464967302),(1302,105563317551137),(1303,15772434634),(1305,7449788463),(1306,837749804301860987),(1308,105565599522880),(1309,720660613043462279),(1313,56825306493165181198278796),(1317,100615448510550),(1321,1139543212648005808),(1322,16980222109),(1326,1116995522328051832),(1331,75264635363083714307678358),(1333,126456722677824),(1334,62128313196576),(1336,12214788186),(1337,102816082436238),(1343,16980074635),(1346,824256600088977543),(1352,9664413777),(1356,1085474174569595026),(1358,139103993348283),(1359,105565331505198),(1364,128102769434758),(1365,139103993348271),(1367,139104395952285),(1368,127008760971407),(1370,792729752423284875),(1374,1035927981665935530),(1377,409875948830457885),(1378,132506923581615),(1381,16912711773),(1387,105563586428961),(1388,9298275971834007191584),(1393,96768768655499),(1400,842261101517365390),(1403,136905372786877),(1405,15906234534),(1408,292768064398032928),(1413,1085484072456175761),(1419,74959009283906837427200087),(1422,10201538649),(1423,16644243545),(1424,56523739179593322934091839),(1426,1080966725309087856),(1427,50033282474013),(1430,10201276494),(1431,1053925882802675799),(1433,139101174431919),(1435,292188609947429303471884066854),(1436,4169446102449443758159),(1443,977396031527518352),(1444,132506923163790),(1446,549504033309188158),(1447,4612235521359776063548),(1452,508942495779250208),(1453,596758433233301061579059953696),(1455,15705284811),(1458,131957099716687),(1462,1085481871218172046),(1465,106115422945455),(1466,105562780581921),(1469,105562780680225),(1470,16175161519),(1472,1053921484755968033),(1473,563012083009675324),(1474,1135033558256771143),(1478,702645110793838625),(1482,1053947876122378273),(1484,136903225057464),(1486,562997786405216281),(1488,571996609764109536384212213782),(1490,1040432681274720431),(1499,12483674158),(1505,15435948079),(1506,128655746261056),(1509,15704383578),(1512,139104932995265),(1513,126456723005504),(1514,15435948122),(1516,9187582063123052830896),(1518,1022383643450728518),(1525,869298093920878737),(1531,132502896590993),(1533,130307631538351),(1534,16106864721),(1535,1085494517279613073),(1539,837770698042949747),(1548,1121528813869990059),(1552,106114617417881),(1554,15704383574),(1557,1080914493875806240),(1562,1080949679992610849),(1564,12953444509),(1566,1080963974113919063),(1574,292768064666468384),(1587,128653062004760),(1590,139104126623791),(1591,132504104468637),(1592,1121528813870317752),(1595,136355146301551),(1596,864786796167815192),(1597,138554169589871),(1603,16107036719),(1614,105564793913407),(1616,136904768684089),(1627,644075225155715142),(1629,9335043381186522202257),(1633,58639802162356030840946826),(1634,69822365953250156289835071),(1636,9150639005139001606187),(1641,977344347165614102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f63b281670025 0x282a02fc16b00bd 0x1a40b88a2f0876 0xa5c1458299060e) (w 0x14040ac80130a22 0x30407083dd1346 0x2a4011801708f6 0x1402f809f0136)) (q (w 0x19b423d8792811b 0x268c669808d005e 0x25c10e80170182 0x2a407083dd0046) (w 0x26c04f807d0272 0x178441b408d800a 0x26c04f807d011a 0x1f60548023000a))) (q (q (w 0x17c05f801b1551 0xf7401784a10482 0x6e05480e1000a 0x4c04783450d0d) (w 0x2fc55480d1156a 0xeac120805f0176 0x87418780e1000a 0x6c0548023002e)) (q (w 0xb405f408d80fa 0x50c0cd805f0246 0x2a4070800500ca 0x64e3d286f882cf) (w 0x1ec06c81c3938e 0x215405d80c30082 0x14280812300c2 0x2b5c2c8407b82a6)))) (q (q (q (w 0x344009808f01b3 0x2ec05f8ab51552 0xeac120805f011a 0x2a406080e1000a) (w 0x59c03d807d02ce 0x38400283dd0046 0x3b203dc07d0152 0x1040c980cb0f4a)) (q (w 0x54c18785010186 0x2dc55483c08083 0x21740478061032a 0x1a7a046c005023a) (w 0x18442a40bb86a6 0x5402080d901db 0x5c10e807b067e 0x2a401180e107ba))) (q (q (w 0x366002807d0182 0x36455a808d0a21 0x17c08481951562 0x201c02080ed0482) (w 0x1f410e8023002e 0x141ee807b002a 0x17a020c0a901c2 0x50c0cd807b835a)) (q (w 0x106002804100ca 0x14020807b0331 0x122c31c80ee80f7 0x3441da8031017e) (w 0x4c4e98511052e 0xb14031808f0122 0x140308101020e 0x2c9c3fc858480fb))))) (q (q (q (q (w 0x1d4416f82a2811b 0x2343bc80d186a2 0xc3c19f83290176 0xd1404640d9802e) (w 0xef4170897d04e2 0x250c15d868705a2 0x2aa44998031053a 0x2b5c06c801b017e)) (q (w 0x41c02f82c500fa 0x1ec03180610202 0x87418780410696 0xf7400b89a308f6) (w 0x2a400280e10046 0x6e06085010756 0x23440a83710155 0xc6012830f1346))) (q (q (w 0x1952020c8030d5d 0x10401886310466 0x214a018c9a3004a 0x15a40fb8589046a) (w 0x146a020c5cd0bfa 0xc3c5938555140e 0x1060128a190082 0x9458f83cd0559)) (q (w 0x14ec17c850880bf 0x28644d180410bc6 0x26545484041804a 0x122203dc09905de) (w 0x176c03b85d302ca 0x172444d84230836 0xd450c807b0b9a 0x52c03d824f0262)))) (q (q (q (w 0x4c401a80251432 0x9402080e5068e 0xdaa020c01b0182 0xf3441988bf03a6) (w 0x1f6074822680f7 0x2cb45a682b71229 0x11ec58f807b0fba 0x2ae08188cc811b)) (q (w 0x1040468a190b21 0x10628080c10036 0x15143178371097d 0x286402085870c7e) (w 0x20c2020c0c10036 0x192c03d86470312 0x327402a81a3043e 0x151431782b70b5e))) (q (q (w 0x1f400d863f0ace 0x87c31d40558182 0x1a421185650a86 0x96423d807d0a02) (w 0x11ec12c823b00f6 0x23623482ee80f7 0x16e417581711289 0x1dc34285b1176e)) (q (w 0x286402a807b056e 0x10602080c10036 0xd408080ff092d 0x2d343ee40559346) (w 0x9423d805f165a 0x1ee36a853280bf 0x1b542a386c90a71 0x234a03dc02500f6)))))) (q (q (q (q (q (w 0x18c42b285c9061e 0x2864280805f00f6 0x154012847b0036 0x14f203dc0c10082) (w 0xbe4419855109ea 0x108c17782f108d2 0x1cdc02f816f1432 0x9423d807b153e)) (q (w 0x30400d85010082 0xbc441984688083 0x30450c82ee80bf 0x1041aa805f067e) (w 0x2abc2c240418036 0xbcc1b483710ebe 0x11ec28080fd0846 0x17c079863080bf))) (q (q (w 0x17e23d8a190a02 0x18bc079817508d5 0x6040df8501002e 0x257a03dc0410182) (w 0xf340f9846301d2 0xcfc58f889718e2 0x6040df807b00be 0x104060801b1432)) (q (w 0x5cc1a5872880bf 0x5c0a0816b0096 0x1f741298611004a 0x140458f8b2d035e) (w 0x17c03b80410036 0x6c50c808c80f7 0x146a03dc07b0182 0x6bc03d40d985f2)))) (q (q (q (w 0x17e020805f00ee 0x10c2bc87a30c99 0x9431f80170b5e 0x30402f82590082) (w 0x29c474886480f7 0xfc43484ce81cb 0x1d745fd817312c2 0xe5c072871302d6)) (q (w 0xfe02085790282 0xfc63c80d90a6d 0x964160801b1432 0xfe03d80c100be) (w 0xee4662866f0339 0x1a3c02d810101fe 0x96401f8a9f1346 0xfe060805f04ae))) (q (q (w 0xfc06081ad00a9 0xc610a80308083 0xc202ac1ad007d 0x70a018c06114e6) (w 0x2ad406180cf0196 0x54c280811f0212 0x2ea02fc0610332 0x1ee58f877d0f7a)) (q (w 0x2ea06ccc190331 0x4e458f807b02fe 0xddc02f80610336 0x30400d803f00aa) (w 0xb8408889b480f7 0x2c7c3be807b0f92 0x17c0188bff01b2 0x1404020805506ee))))) (q (q (q (q (w 0x9423d801b0182 0x1baa018c03f00c2 0xc407f805506ee 0xc601f801b00c2) (w 0x10623d85011211 0x3040188a9f004a 0x18c4211803680ab 0x3f202fc02508f6)) (q (w 0x265203dc02508f6 0x17c03d8423165a 0x2a7c01285010132 0x1a94374405f8e6e) (w 0x38401185690aba 0x11ec00d850100be 0x1540608031004a 0x17c00a895e80bf))) (q (q (w 0x30400d8055079a 0x176421184f4802b 0x3f202ac5c90b86 0xd3202fc47b0a02) (w 0x15404c805f0846 0x2a7c012847b0a02 0x86a02acb1f0e6e 0x8c2b2855d0846)) (q (w 0xc454f80250a02 0x5402a801b0182 0x5600d80c10062 0xdc447c82510b09) (w 0x46410082f316b6 0x18c4306863b0e06 0x3f4643842318da 0xc658f846b0a02)))) (q (q (q (w 0x18ec273820109d1 0x11ac01880370846 0xc4079862e8063 0x18ba018c50108d6) (w 0x33c65d4055922e 0xdbc1fd864d023e 0x30ac00b836906e2 0x5c317805502ea)) (q (w 0xc4280863f0072 0x6c01f801500fa 0x6ec18840558182 0x1044cb81de80bf) (w 0x6c01f803100aa 0xc6060801500fa 0x140401881bb1211 0x15423d80c1007e))) (q (q (w 0xfc0a084fa8063 0x108c16b403f802a 0x8c2b285670aba 0xfc00d80770062) (w 0x202c4a285b88047 0x16c41d886850d96 0x31e408c8259193a 0x1f400d8023007e)) (q (w 0x1daa00ac0c1002a 0x1cd41b385310596 0x8e2ac80c301aa 0xc611e87db0c11) (w 0x1a201fc41900d1 0x104c0344041894a 0x1ee27c806880ab 0xc6018823d0bb9))))))) (q (q (q (q (q (q (w 0x23ca05dc64f00d1 0x31ba060c5030052 0x12c430940d98242 0x11dc12f804081c3) (w 0x16a2020c181083a 0xa43158041107a 0x6cc0d3404184fe 0x97c0c8860e81df)) (q (w 0x129407785a9083a 0x189c5e883cd0c56 0x182a020c27f0082 0xf6c18480690836) (w 0x1042ef893104aa 0xf6c184827c8083 0x120c30740ef8836 0x95c070862501e7))) (q (q (w 0x2812020c60b0082 0x8c452940fd8366 0x7e4580840d033e 0x129c033862a81ff) (w 0x1872088c2a70c26 0x1e1a08fc0410b5a 0x19c2d4862b0846 0x24c43058613158a)) (q (w 0xa9c08f85df04aa 0x10600a80410c3a 0x47e1428283113d 0x48e14282810639) (w 0x107c1418cb71691 0x10430c860b0502 0x4c447185a88263 0x186424082870502)))) (q (q (q (w 0xa0447141318082 0x1a242d4414b850e 0x15845ce858082cf 0x494090860f0c56) (w 0x15c315416f8052 0x24b40b785a3094a 0x187402086190902 0x95407740578262)) (q (w 0x4c430e80570bbe 0x95c070803e80af 0x10430c848100ae 0x59c30581310c3a) (w 0x1204098861d0832 0xa1c14080410c32 0x1063418626807f 0x1a202bc78f0d2d))) (q (q (w 0x188412f841701c2 0x202077c0f3007e 0xfc3108081882e 0x4c62d4850108fa) (w 0x184a0a5c14b0c31 0x75c22b862b094e 0x16a4077861d0262 0x52e26d85a90296)) (q (w 0x188414382810d05 0xf1419a4167807e 0x188420b81390a26 0x9841fa8057007e) (w 0xfc31081a502a6 0x16a430e81670c32 0x4e42c140578462 0x105c12f8057030e))))) (q (q (q (q (w 0xa9c01f8621034a 0x16a431381670c32 0x69412f85a10c3a 0x189c0fc803f0c42) (w 0x3bc2fa814b0b52 0x16a202bc1310b52 0x3cc01f86210102 0x187202bc0570103)) (q (w 0x1e1c30940e181c2 0xa0c140867c81df 0x120c077862a8263 0x105c12f860f0052) (w 0x15c01f86210b52 0x3be25a861280af 0x15e02b85df0102 0xe2a020c0330081))) (q (q (w 0xfc31086190826 0xa1c14085df0082 0x10601f86210c32 0xfc31080550c31) (w 0xa0c65b86a080ab 0x4e4020860b00ae 0xfc31084130766 0x20630c8281050e)) (q (w 0x75c12b816f0069 0x15404080e08297 0x54020c0410296 0x1adc07785de80ab) (w 0x10402a80e100ae 0x9540a585de8083 0x1a420a860a80ab 0x10402a803f0c42)))) (q (q (q (w 0xa0419b403f81e6 0x71c03d4041850a 0x171405885a904b2 0x129c08f4055807e) (w 0xf3427b80578c56 0xa04491407b8c26 0x20630e860b0c26 0xfc2e281110979)) (q (w 0x171415385a681c3 0x58c07240ef807e 0x1540a080f90e26 0x182c30e841b038e) (w 0x183c23a803f0b8a 0x15603d862701de 0x2b12072c4750715 0x18742d480ef854e))) (q (q (w 0x183c072841b0846 0x177c305862701c2 0x20202ac07b00aa 0x1ee1788055073e) (w 0x2c2c29f811b05dd 0x2c42fa827f00f6 0xbc419f803f0b8a 0x11d4020407b80aa)) (q (w 0x189c02a833f0c1e 0x48a02ac07b11fe 0x21f42b0407b88fe 0xfc2e2833f068e) (w 0x1ec31382f5087a 0x167430b82930502 0x184c14880030002 0x183c02a861908fe)))))) (q (q (q (q (q (w 0x1882000c61300ae 0x630580010262 0x4307847b0081 0x143c28089888007) (w 0xd1c31385610142 0xa141438003068a 0x183c23d803f0b8a 0xdb451540018002)) (q (w 0xa34144833900e6 0x17b2001c28f0016 0x8d4254403f8d46 0x164c0588607018a) (w 0x15653686308083 0x194082808b0025 0x15e03987c902ca 0x22ea03dc39b09e1))) (q (q (w 0x27741d14081970a 0xe242d381c708be 0x19e443883d6818b 0xf440af82da81c3) (w 0xa9c1d0896906be 0x18b415380e101cb 0x75c18c864f0a02 0x193426d81810132)) (q (w 0xa542df864d0102 0x1932070c3190c9e 0x140418c82a70102 0x2ff2040c4df01c2) (w 0x112c17982ef06e2 0x2c401f89de81c3 0x3dc2e0403f84aa 0x3ce06d80b104aa)))) (q (q (q (w 0x3cc01a823f0909 0x99434240f38162 0x126401480b101e6 0x1422079c0b101e6) (w 0x14ec3df810b05f6 0x93438d8b330e1a 0x17b424c80250582 0xa4058825501e6)) (q (w 0x3dc05881f481ef 0x494234829e81f3 0x3e401a810b024e 0x3cc058802501ee) (w 0x276c40186ac806b 0xd412a87bf084a 0x2df443785ea81e7 0x5c16082550bce))) (q (q (w 0xbc401a84430d96 0x17b40d7840b0876 0xd422186cb01e6 0x18c4fd40f384aa) (w 0x50400a85ab088e 0x170422186cb04d6 0x3de01a825704aa 0xe8c1618515080d)) (q (w 0x10ac22686dd0b32 0x3e617a85730a9e 0x4e4555878d0e41 0x1b2c07c8c0706ca) (w 0x170400b85e10886 0x3dc2f4803504ae 0xc3c3ca411184aa 0x17a40798110823f))))) (q (q (q (q (w 0x2b0a079c25501ee 0xd412a857d06a6 0x32c29584d08223 0x110c3658111019a) (w 0x3cc48585e70bc2 0xd412b85c101b6 0x25c399411184aa 0x14ec03081110212)) (q (w 0x17c422186cb0eb6 0x5c06d80f31216 0x14aa088c03504aa 0x4442f44123806a) (w 0x8644fd411184aa 0x95c12a85c10246 0x50401a84430d96 0x170422186cb0222))) (q (q (w 0x3cc01a825704aa 0x1a642f340f381b6 0x954485411184aa 0x28404181ee8247) (w 0x48c40189590412 0x170400b8111067e 0x20e12a803504ae 0x2a641b48963007d)) (q (w 0x110c36582c10ae6 0x9542e085ab0bc2 0x20c06d803504ae 0x36a088c0f30216) (w 0xe242688695091a 0x9542e080830bc2 0xd422186cb04ae 0x165c4a187e28247)))) (q (q (q (w 0x15cc1d180c909a6 0x48c0f180db07a6 0x95c2e080830222 0x1ab2041c255006a) (w 0x1b2c48580db12a2 0xd4079810b0886 0x20e07b82550106 0x142c06b815d1439)) (q (w 0xe241f081ed174a 0x96400a81c707d6 0x14da064c083006a 0x1394029805912f6) (w 0x36e01a82590582 0x42c002891514d9 0x1edc01f80db0212 0xc3c15f85b702d2))) (q (q (w 0x16d42d782a90b62 0x35c1b282c104b2 0x1fb40e080350106 0x96434280070192) (w 0x288c2db403f806a 0x138c01f81e913ba 0x16bc154808309ca 0x32401a82590b6a)) (q (w 0x16da01fc1390582 0x16c418782bf153a 0x243c0f681c10d0a 0x16d42d78083007e) (w 0x3241b2803504b2 0x28419d8c78807f 0x12c0f785bd012e 0xaa404184e3007e)))))))) (q (q (q (q (q (q (q (w 0xd412c85b50b5e 0x4aa01fc2c10192 0x9641f0850b01ae 0xfe01f8083006a) (w 0x20c01f80a50291 0xc3c30a403f8192 0x7040e38531057e 0x2c308861b00e6)) (q (w 0x32418d8cc303da 0x2e041803f0eea 0x145c2988b3706d9 0x1394271888f1496) (w 0x4e405387750582 0x20c01f89d50746 0x1ce064800b03d2 0x19345c28a230cc9))) (q (q (w 0x36e27284e30086 0x36c3288b370c7d 0x58c53f84ed0c0a 0x139427189d500e6) (w 0x4e406480830582 0x1ce00581e9007e 0xdb418787950c3d 0x223c52584d10e62)) (q (w 0x30c06b873511d2 0x20c01f877500e6 0x145a039c00b014e 0x297452588570e76) (w 0x25c3ba80c901ae 0x20c025800b014e 0x265430a40c980e6 0x1dd450f8a4b162e)))) (q (q (q (w 0x2c05080a7012e 0x7ac04183eb0096 0x20c064869100e6 0xcf42d3400b807e) (w 0x25c05388e90e6a 0x20c06b82c109c6 0x20c06b8022807f 0x2c3df87e08047)) (q (w 0xaa4061811f1122 0x35c1d583650e62 0x15a2025c2c10106 0x1ce00587bf068e) (w 0xbe45fe89fd0a8d 0x4fc03282ef0582 0x8c0258b8d00e6 0x1efc22183650e62))) (q (q (w 0x20c06780d70016 0x100a011c3ab006a 0xd401f8023038e 0x13541d140238106) (w 0x96434283ab0b4e 0x245201fc083006a 0x244c01a800b0f7e 0x8c2d8803f0097)) (q (w 0x8e01a82590582 0xd412c80150b69 0x434561403f8046 0x3ac2b686510b16) (w 0x1efc22180a700ca 0xd404180cf0016 0x35c00a851680e7 0x1d9a04bc08301aa))))) (q (q (q (q (w 0x29c032807301d6 0x1efc041803f012e 0x16d201fc0230016 0x23a41c18403028a) (w 0xfc0e385a70a22 0x35406b82590046 0x672011c0350106 0x190c1ca82c10572)) (q (w 0x123c07583830c8a 0x292c31f8065027e 0x35401185af0dce 0xd4041825901ae) (w 0xfe38b80828047 0x2c84039c9870dcd 0x16bc01f80830636 0x8ba04bc03504b2))) (q (q (w 0x25c05281e501a6 0xfc30880230106 0xd400582590b5e 0x292c01f8072812f) (w 0x9642d7809700c6 0x8ba039c0350106 0x25c03188fd0046 0x16bc01f80830c22)) (q (w 0x1ca052c03504b2 0x16bc04b80a5032a 0x9ba039c03504b2 0x20c0b1803f0b56) (w 0xe5443986f2812f 0x54c16085310a2e 0x58c01f80151392 0x25e04b808302ca)))) (q (q (q (w 0x8c04184650aad 0x245401a825900e6 0xd40418557002a 0x25c011800b0f7e) (w 0xb0402585b0812f 0x13b401a825900e6 0x16d404b80230106 0x13b400a803504b2)) (q (w 0x12e0418023012e 0x1bcc02182470de9 0x8bc11681c50636 0xfc0118083012e) (w 0xfc44a40438096 0x2c02181e703c6 0x8aa01fc0230106 0x20c01a82590c46))) (q (q (w 0x2c02181e30046 0x96401f8685007e 0x91c436400b806a 0x175c39b80fb0047) (w 0x95c005805b0106 0xd633b800b806a 0x1974324815b0769 0x11ec2d1801506ca)) (q (w 0x2c0128501006a 0xfe0058128806b 0x33c08d8acb0691 0x21b423480ad0c12) (w 0x5cc0d781ad0f46 0x4f43248057094e 0x19243d180568087 0x129c02183010cf2)))))) (q (q (q (q (q (w 0x941a2803f07ca 0x25c2021c3ab006a 0x5e4042404b85e2 0x941a286630d8a) (w 0x16e0058043006a 0x6140d389550bd5 0x13dc0d7818d18f6 0x18e4505841b08a2)) (q (w 0x1acc3ea892280e7 0x9424180df0666 0x21600580688107 0xcfc039808300d1) (w 0x7ea039c00b027a 0x16c09e807301ce 0x263c0424073806a 0x4f403983990107))) (q (q (w 0x4ea039c03500b6 0x1e1c3324097854e 0x5cc0bb867f07fe 0x25c1cc863316fa) (w 0xd4021805b00e6 0x6bc5b640358016 0x16e00587868087 0x1f741e688930ecd)) (q (w 0x156c58f83c505ee 0x157c4af8025068e 0x2a7c0028b1f068e 0xd6012833f006a) (w 0xd9428086fb00d1 0x942e48483002a 0x33c43640738016 0x255c11b85e3014b)))) (q (q (q (w 0x2d3c053c63d0462 0x32631e875f094e 0x126c22d807309ee 0x17e2069c0050bf2) (w 0xd042f140c98192 0x3c2a785b302aa 0x125406484550ae6 0x942e484830bf2)) (q (w 0x67c04b86328193 0x2dd43c38c4d0c72 0x1134017863d014e 0x172424185f90192) (w 0x2c0698005004a 0x2c5be85ce805f 0x18da064c00b0b76 0x25c1e6863509fe))) (q (q (w 0x1d7c05384a70192 0x942e484830c7a 0x153c2d98068814f 0x29c22a8573001e) (w 0x120c2fc802f08b6 0x34c00280250b92 0xd14039800b0c76 0x9419f8035165a)) (q (w 0x14042d18650805f 0x2c3188a71002a 0xf546508b00806b 0x25845bd82d1053a) (w 0x2df4319819f035a 0x2c2fe80970c92 0x1cc09e808480e7 0x1401a822314e2))))) (q (q (q (q (w 0xd141a386590ad2 0xcfc012802f0c62 0xd645584f0805f 0x1f140238b5f01e1) (w 0x134031811d019a 0x752023c00502b2 0xfdc17e84bb0752 0xbc415988ff0fba)) (q (w 0xd243f08b1d163e 0x129c03e869d05e6 0x114a000c00106de 0x10bc46682310186) (w 0x1d9c321404d838e 0x29e20f8b2c80e7 0xeea064c07300b6 0x263c03b87310f5e))) (q (q (w 0x34e00583650846 0x9e40398c21005d 0xed40a987a511ee 0x14042e886490c86) (w 0x34c2f4842300ee 0x19fc033892f06de 0x2c3288365131e 0x36e00581dc81a7)) (q (w 0xd6a075c1b10c05 0x2c2e740f185e2 0x3de234834881e7 0x1a433f84491415) (w 0x30c32a8483103e 0x1aac323800b0f36 0x267461a80e08187 0x2c428787130c06)))) (q (q (q (w 0x97422d80c30baa 0x19fc27540c3800a 0x2c9406580c3002a 0x195400480870112) (w 0x21e00586470136 0x140423d801501e5 0x1e6c03440898c8e 0x1fc443786670b36)) (q (w 0x3400880090cbe 0x22431b86470caa 0x26c04380ed08d2 0x16aa034c00b000a) (w 0x166c3cd40c38282 0x3400880090f06 0x2140618c3c821b 0x224086864700d2))) (q (q (w 0x282a034c005010e 0x224034867f07f2 0x15c2006c00d000a 0x1532034c6470a36) (w 0x1eec08b824b17d6 0x15c4034810b0926 0x22ec3234069801a 0x342b8863705ce)) (q (w 0x19fc03480c30baa 0x1a4643807680d3 0x2c20640698016 0x2260058190810f) (w 0x99a086c00b03a1 0x2c5a641118016 0x48e0058386823f 0x237a093c00b16b5))))))) (q (q (q (q (q (q (w 0x2c03b41298016 0x4ae00587a080ef 0x1242098c00b10a5 0x2c21341398016) (w 0x52e00584f48293 0x2e820a9c00b0f39 0x2c275415d8016 0x58e005875682bf)) (q (w 0xda0b2c00b0a41 0x2c02240378016 0x3fe00580fe808b 0xd2005c00b0175) (w 0xd61d1818d00f6 0x36a03dca0b0109 0x11d427440bb8382 0x546239815081b7))) (q (q (w 0x10ca04bc015012d 0xf9c042416788fe 0x5be208808482d3 0x4420bac0330109) (w 0x2c4304842f0462 0x71c05581ec8223 0x40c44583828157 0x233408880d701aa)) (q (w 0x71c2d380ab03e6 0x33c08a85948157 0x2c430480ab0aae 0x49449580048157) (w 0x193439781668223 0x44432685770132 0x44633280b10bb6 0x75c088802f05dd)))) (q (q (q (w 0x17cc22c865a8223 0x107c1d582f90222 0x1db2088c64d08fe 0xba403b82c907e6) (w 0xbe4055836510f6 0x1934154841f0756 0x107c00581110bb6 0x2aa088c64d08fe)) (q (w 0x3ca0b3c64f0a02 0x107c04241778d7e 0x5a6280816882ff 0x61e2a481170ad9) (w 0x214211813700ed 0x11dc085811f0ae2 0x23cc0c780dd0aea 0x64603085428313))) (q (q (w 0x150c20a8c6f0a99 0x2a40858a190e72 0x2d242494193822e 0x18408c80a9178a) (w 0x56c5b2419d882a 0x42c0cc819d18de 0x3aa0cec19300c2 0x16942bf40eb836a)) (q (w 0x42c20a80eb033a 0x64c0308119021e 0x42407181fe833b 0x74013867f00da) (w 0x1bac0d880610286 0x67438285f900c2 0x464054810b0326 0x6c439280ea803b))))) (q (q (q (q (w 0x150a013c0610336 0x46400e8027022e 0x153407e813680db 0x107c20a854b030e) (w 0x2864058806d0836 0x2a4085801d004e 0x1da00ec119022e 0x2a4085871104ee)) (q (w 0x1d8c00e80770846 0x15c200ec01d0232 0x4b42b2841518de 0x1dac20a851e804f) (w 0x74085802680db 0x98446e8546804f 0x6442d240a98aa6 0x2a42a5841d0836))) (q (q (w 0x5ec3ac85350aa2 0x2a60dc827b02da 0x24842c6845d04c1 0x2a408985930b2a) (w 0x2f40bd816d0ede 0x2104496827b078a 0x7cc10587590372 0x42c013873909c2)) (q (w 0x2a401e80048153 0x150a01ec0270e72 0xf4054c54d082a 0x163c20a8584817b) (w 0x9c01e80bd0226 0x1c9c08d80a8804f 0x654243403d804e 0x150442e801b09fa)))) (q (q (q (w 0x2a403281ca8153 0x107c2a585490db2 0x19656b8b750836 0x19403b84230a85) (w 0xf4013801d031e 0x2a600a82a680cb 0x1e443281330269 0x604398801b09fa)) (q (w 0x2a456b87630db2 0x19408d8bd3178a 0x74013818f007a 0x23c1bf82a28037) (w 0x2532008c0110136 0x9e3af892f083e 0xf60b581730459 0x132a032cbc300ed))) (q (q (w 0x50457d86dd03b6 0x2a600e808480f3 0x21205ec18b0b11 0x1ae404240e391e6) (w 0x3f651c808481d7 0x46e35c80290631 0xc64124886d0009 0x4542c686b9019e)) (q (w 0x4b608d8601172a 0x12099c6a90009 0x4cc2988af100c2 0x12099c0cf1476) (w 0x11c298413581da 0x14c209ac1350136 0x33609a80cd0196 0x244c21680b9062d)))))) (q (q (q (q (q (w 0x194c0a183a30cba 0x14255802f13f6 0x27c02e802d0c6a 0x163409980cd0012) (w 0x18045ca8b81022a 0x199a004c0390216 0x2c2c016c635023e 0x27e125800880bb)) (q (w 0x42c13a81bd0059 0x27c05880df025a 0x2d4097402d8012 0xec29840b58d02) (w 0x2d407880710042 0x187c52180f506d2 0x19ac1a2804f0216 0xb40db80390416))) (q (q (w 0x1d2010c009013e 0x8404880b300ba 0x42c30f802d036e 0x2405880df025a) (w 0x32c5214021809e 0x27c0278021011e 0x84054856e8043 0x2405880df025a)) (q (w 0x8400d80848043 0x2405880df025a 0x152c037856e8043 0x842c68113021e) (w 0x1ba004c10b0012 0x3c2e94021824a 0xbfc33381850162 0x152c00482ef05e6)))) (q (q (q (w 0xe7433540098042 0x240928645068a 0x36436f82f28013 0x17f44e6865a8043) (w 0x1241a4402d8b12 0x2c7c17a820506d2 0x42c37f818e8077 0x251c0b78b2e8093)) (q (w 0x14041a483710aaa 0x8142b3847b0ad2 0xec0248b1f05ea 0x63c376403b8e5e) (w 0x225c17c82f504d2 0x159c2b18467116e 0x12619f8b1f075e 0x133c0b98bd90125))) (q (q (w 0x3c205855b0092 0x1cbc58f803b0fba 0x15a40af85668077 0x159420f80728093) (w 0x1da024c049002a 0x218403c87dd16b2 0xec24f872f03e6 0x157c0c7833f163e)) (q (w 0x11fc1d6404f8162 0x159c2b2804f00e6 0x153c1c9849b078a 0x1cbc01d88250092) (w 0x2c7a027cb1f067e 0x13c2ad848302ea 0x5c41f1404f8ace 0x153c12384cb02aa))))) (q (q (q (q (w 0x18e45be875480bb 0x153c24d85650b66 0x124412805d009e 0xcfc58f872f0076) (w 0x60c29187dc8077 0x11fc03989550002 0x2c42af805b0666 0x15a41b78567163e)) (q (w 0x13e2b280490076 0x1c62ad848300b5 0x15a401d8567009e 0x1fbc0a28072809f) (w 0x40c06b847f0706 0x71c466805b01aa 0x1242b4803b0ace 0x159c038804f1006))) (q (q (w 0x1fa027c5690076 0x2c4064855f12aa 0x2c7c01d856906de 0x281202dc04f09c2) (w 0x1f743f080730372 0x159420a841b083e 0x13c58f805b005e 0x324153800080b7)) (q (w 0x20f403b40718b4e 0x1c401785650846 0x13c270805b1006 0x1242b4803b0ac6) (w 0xec25b80e28093 0x63c058855b0906 0x1f7201dc5670092 0x105438d807315ee)))) (q (q (q (w 0x159401d801b014e 0x6e58f8049031e 0x1404042801507cd 0x12608680388077) (w 0x13e2b982f500b9 0x134445405b802e 0x35408180d70706 0x233431f85a706de)) (q (w 0x1cbc00b8025038e 0x2c7c00d834700b6 0x22406e401b8076 0x1f840d78a04809b) (w 0x106c3ee807700e6 0x2cb420a8423083e 0xda00dc01b163e 0x464535405b88d6))) (q (q (w 0x6c51680151122 0x192c0a585fa80bb 0x172436385cc80e3 0x1d6366858680e7) (w 0x1fe02d80151095 0x146c1fe82f1024d 0x246167892e8113 0x19fc5048bd300ce)) (q (w 0x16c00a8365131e 0x19fa049c07f0162 0x541b2898f139e 0x2f4a049c05b0126) (w 0x34a04fc0b100fa 0x19c0fe809d083e 0xd944c7867f00e6 0x11ac00d807f002a))))))))) (q (q (q (q (q (q (q (w 0x16e049802500b6 0x432687ad00e9 0x192c00d86bd0486 0x1932039c017038e) (w 0x1c444d84bd09aa 0x5c00c863f00e6 0x1c6058805b0036 0x1ce202816104c1)) (q (w 0x42422781e910c9 0x1544454839300b2 0x1dc66481a110e6 0x1c2c989350cd6) (w 0x18a40f983891056 0x1d611c87a680b3 0xb2c03a82d500b1 0x42202cc1f30cd6))) (q (q (w 0x7a402084bf114e 0x121c039844f0a52 0x164121802b0f66 0x7cc1c4882b000e) (w 0x88435f877709b6 0x1e23a86290e46 0xc8c29781c907dd 0x90c03980671182)) (q (w 0x1d2015c6290d7e 0x106058801b0426 0x284c2a883f50795 0x4c202cc6290342) (w 0x2d6433880590462 0x19ac02080771992 0x19ac16582d50b26 0x1afc3bb84750056)))) (q (q (q (w 0x39c00387230442 0x6c02d80710162 0x6c23a877715b2 0x48c335400780e2) (w 0x19e417885510d9e 0x18ec44d82ef0b3e 0x180a015c6590f82 0x17e403b8a6d12a2)) (q (w 0x2c410080e900fa 0x30c51a40418056 0x1e6c5ac832300ee 0x12f4153807300ce) (w 0xff404a812680b3 0x266441d879b00eb 0x3f40a584bd00b2 0x1c01580b10082))) (q (q (w 0x1c005801b00b6 0x1eb43668592800f 0x90c000802b8156 0x6c23a87770d7e) (w 0x312020c5a7038e 0xaa02cc2a70426 0x71c00d86591136 0x169c05880588057)) (q (w 0xe8c0a5807c80b3 0x169c0e3805909f2 0x1c400380410056 0x2b1403b400780b6) (w 0x1f04015c423054e 0x106425863b18ee 0x1b2038c2010111 0x321c0398077124e))))) (q (q (q (q (w 0x1c4034867f0b66 0x137410084e10292 0x1dc109823880d3 0x1a450587d3131e) (w 0x18f2034c0b10036 0x2822036c5e3059e 0x3bc2c140718122 0x31ea039c141054e)) (q (w 0x1c40398bcb0002 0x1a4036842300ee 0x1cc03b407f802e 0x1ce5198c250ed2) (w 0x155c03b813f141d 0xa9c4748bc30706 0x2f2a044c1c713ba 0x2734044898f0002))) (q (q (w 0x169c03980690156 0x1c020809f00fe 0x36a003c05b0036 0x21410081290972) (w 0xc9401f406988ea 0x1f42ff85f90072 0x1dc0308a730162 0x4640588a1901d2)) (q (w 0x212003c00700e7 0x1c022407f87ca 0x3fc536879a808b 0x58c3b0864f0d26) (w 0x94361801b00fe 0x22b44414089800e 0xbbc33c89a50b26 0x1964303889b05e6)))) (q (q (q (w 0x24640ae40918036 0x26404ac2a70127 0x27e153812a813b 0x22ec0a882a51332) (w 0x29e3b081fd0132 0x22404880450d26 0x3ac003802500b6 0x11600380250d86)) (q (w 0x102044c2a700cd 0x106022805b0036 0x1724033803f0b8d 0x24a048c025049e) (w 0x24407f867f0b66 0x171a048c4dd004a 0x31c2e48067083e 0x52401280910132))) (q (q (w 0x24a048c4dd0036 0x1b403884610132 0x6c44d80910bb6 0x254328406d804a) (w 0x18c42e6841f0132 0x94361805b00da 0x10400389d1008a 0x31ec00788c28083)) (q (w 0x1045e58a0b1136 0x3e02280070036 0x18ec3e0802b1095 0x1065be80768057) (w 0x1b612785c90846 0x1c6003801b03fa 0x24ba049c24d028d 0x2f4c03b809313ae)))))) (q (q (q (q (q (w 0xa9404f8bc30cfe 0x25601280991176 0x18c421181e100ed 0xac038806d012a) (w 0x114003805b0036 0x845e2402b801e 0x114007802b1416 0x2d64338400f8036)) (q (w 0x8614a806700ee 0x8415387850cc5 0x176431d889b0cf2 0x7c2010c0250cb2) (w 0x1752015c29500ce 0xa9c2e8883b00ea 0x9403485db0056 0x23b41ac88108057))) (q (q (w 0x6c01281630056 0xa9404f86508057 0x173404c88bb02a2 0x6c010802b0c62) (w 0x2744007802500b6 0xa5403b4021800e 0x18ec4258423054e 0x1dc35b85d08057)) (q (w 0x1162e48423083e 0xa940b2809f00c9 0x1b0c04888bb0802 0x11404c802b13a2) (w 0x9402d800f0042 0xc040424021800e 0x26405d402b8d86 0xac0b1881709f2)))) (q (q (q (w 0x1c4e880250d86 0x8c63d402b8042 0xbcc36f836f019e 0xac5e587d300ee) (w 0x86007801b0042 0x181c44d80290cf1 0x170a015c6590047 0xa45c240458da2)) (q (w 0x22ec152809f14d6 0x226c022809903fa 0x5443284065804a 0x18c42e68099013a) (w 0x84015805b00ca 0x6c0038025001e 0x19601482ae8057 0x10a456581210315))) (q (q (w 0x3c01082f300ca 0xae015801b000e 0x1c00d889b0089 0x15a022c021001e) (w 0x2f4c03b81b30c92 0xa9404f8bc30cfe 0x11404c81fd1176 0x9402d801b0046)) (q (w 0xac010800f000e 0x2f140148c7a8047 0x6c01182f306de 0x3e0158021001e) (w 0x9402d809d17a9 0x2f2c00385cd0cb2 0x22ea007c02b001e 0x1fa010c02914d6))))) (q (q (q (q (w 0x1b0c2c986070316 0x7400380250216 0x8e0078119021e 0x1c01280dd013a) (w 0x82015c00f00b6 0x2f451640218232 0x3740858081094e 0x116007810f000e)) (q (w 0x29c022802b0041 0x1b0c02d8023010a 0x74003802501ba 0x46c10b4021801e) (w 0x7408c8021010a 0x1c012800f0d86 0x17fc253803e800f 0x3e2fe85f90c12))) (q (q (w 0x6c48980150ad9 0x862b485650ace 0x19c153803f0ad9 0x1642818a6d0ae2) (w 0x157c00f85670036 0x190400380210aca 0x15a42af801f0036 0x3fc2b84023800e)) (q (w 0x7c2ba801b14da 0x1c2ad85650abe 0x7c2b486410046 0x7e003801b0abe) (w 0xa9c03b851d0ad9 0x15c403380930726 0x11d42818021023e 0x2c42ad85670aea)))) (q (q (q (w 0x1594003801f0052 0x62444d4023800e 0x7c058801b0ad2 0x159400380230aee) (w 0x319c042401f800e 0x159c2ba84750836 0x1594003801f0ade 0x2e645a34007800e)) (q (w 0x1c47f805f18e2 0x8e3ea851a803f 0x19fc033802705e5 0xd9400d803b131e) (w 0x13c3264027802a 0x18fc00c82a70002 0x60038025002e 0x6c00cc69b0ae5))) (q (q (w 0x8c003402b800e 0xbc447f86728047 0x1c01582ef14da 0x18f201dc01b1136) (w 0x6c44d803b0056 0x8c000403b804e 0xec318801b104e 0x25c03b4001804e)) (q (w 0x1cfa011ca0b190e 0x21201dc01b1136 0x6c01d889b02ce 0xbc447285468077) (w 0x11600d82ef0b3e 0x4f402280550ca9 0xec3188527010a 0x401580070036))))))) (q (q (q (q (q (q (w 0x20401f403b804e 0x9433285db0c7a 0x19443c285cc807f 0xac01f889b0c62) (w 0x401d80250036 0x2f0c0204027804e 0x4013898f0cfe 0x1f2013c0490003)) (q (w 0xd3a01dc0010232 0xfe00382f504a2 0x17e430484a7023d 0x7c01f81190926) (w 0xec06e8483041a 0xe45168027042a 0x7e000801d0002 0x9e000805d0071))) (q (q (w 0x3a01dc0730001 0xec106803f0232 0x401c8215004e 0x25c072400f803e) (w 0x5409e80330006 0x7e0d586328007 0x374241801d006d 0x3c05880250002)) (q (w 0x934108827a804f 0xc0268024806f 0x1c00780010162 0x3c00382070046) (w 0x5d2011c0010216 0x9406e8483125a 0x1c000810b0162 0x2c400f4039801e)))) (q (q (q (w 0xee17a8478803f 0x6dc234811707d1 0x4e201fc07700a2 0x92c11f8acb0066) (w 0x7c01d803f04f6 0x374241810b0036 0x3c05880250002 0xe401380070046)) (q (w 0x8c01b818c8047 0x1c00780010216 0x6000801d004e 0xac2bb400f8042) (w 0x63c00d85691136 0x15da00ec00f0002 0x15a400d889b0032 0x3e003800f0002))) (q (q (w 0x81c001811f0ae1 0x74058855b0906 0x3c2b2810b0ace 0x5fa001c001000e) (w 0x1594001856d0182 0x74058855b0906 0x128a000c0010ace 0xd9456240038412)) (q (w 0x1e0008005002a 0x54003867f02d1 0x541f38082800f 0x25ba003c0070ab2) (w 0x5c40b6876f0416 0x140d980b110f2 0x25d40e6400f8002 0x42b98a5511b6))))) (q (q (q (q (w 0x1d9454c4015800e 0x6600381410186 0x1e4200dc0070111 0x31dc0438881046a) (w 0x3ac5e288c30cc2 0x6400b86c30036 0xbc1638001000a 0x6e00080050032)) (q (w 0x27d404d84af01d9 0x27f40218445106e 0x6c56b806113da 0x4002801909ae) (w 0x184162401b800e 0x4c04d885d011e 0x47410781a90d2a 0x1c00c84d70036))) (q (q (w 0x1ea00dc001000a 0x5344fd401d8d72 0x30c2c1844715c6 0x5e2010c0070282) (w 0x11c0094023800e 0x1840d6885d06ee 0x72012c001000a 0x6c01086c30046)) (q (w 0x6e00b8001000a 0x1afc041826d0001 0x2544327401d8036 0x6c0008005003a) (w 0xd141a08606803b 0x382010c0171216 0x209422d844b022a 0x840a983690146)))) (q (q (q (w 0x6c00e867f0d7e 0x4ec1548bdc804f 0x1d8435c89990f36 0x4002802707ca) (w 0x9e00e801b002e 0x193c565802102a5 0x7433f86bf004e 0x8a41d340218036)) (q (w 0x10144a383f110d2 0x9e000811d02b6 0x19c43318b390cd5 0x5da015c63b0cb2) (w 0x9a01bc01b003a 0xcb2013c0010142 0xd141e380270882 0xf9435c89990f36))) (q (q (w 0x400280371472 0x7400d86bf002e 0x19fc35f800b0042 0x53a005c01b003a) (w 0x210445f83b708de 0x65c38680070fbe 0x140d5827b02da 0x13fc006401b8002)) (q (w 0x8c4009801b0ee2 0x2b2c13d805300c6 0x1c340d585a50012 0x1c26b806f0046) (w 0x1461c83730162 0x26000800b024a 0x7c32781630055 0x24007867f0e1a)))))) (q (q (q (q (q (w 0x4002800b024a 0x2b5c1634009802e 0x18420588bf0022 0x4c03582df0202) (w 0x6bc2228439005e 0x1a543a881a911fe 0x400283cd0032 0x80c2ea400b8012)) (q (w 0x29c406e85c90af6 0x1e401781530906 0x15cc2798369002a 0x5c000800505ea) (w 0x2c00380090066 0x3e10483dc801b 0x37c1818b830ba9 0xc40a9848314e2))) (q (q (w 0xbc01980171596 0x4002800f012e 0x46006800b0012 0x63400880250119) (w 0xbc00384d7001a 0x4002800f012e 0x3ca005c00b0012 0x82455e8399035e)) (q (w 0xbd427986dd01f2 0x240198001000a 0x1362006c00b000e 0x1be437986f508fe) (w 0x82435383890a2e 0x3e00b80070002 0xd74177835f0095 0x63400784d7005e)))) (q (q (q (w 0x2df40d783a3131e 0x2c00080050d2a 0x460038009001a 0x66401a81ad01ed) (w 0x18c0ac82ed04b6 0x284007850f14ce 0x2400080050412 0x2c008867f000e)) (q (w 0x54a00ac00d1596 0x2b2c00a802f0732 0x4400680090066 0x11c00740158016) (w 0x143c53382ed0276 0x400282090142 0x19fc0038009001a 0x3600a800b0022))) (q (q (w 0x44006839901e5 0x2e00580090066 0x240058125064d 0x342004c001000a) (w 0x2fc05b87790652 0x27dc4998101020e 0x6a40ab81af17ee 0x1400c8009041e)) (q (w 0x354045400b8002 0xb4c0ab834b0026 0x2c35483ab000e 0x2e0048001000a) (w 0xbca006c007009d 0x25c0068acb02fa 0x2c0018007005e 0xe0008009000a))))) (q (q (q (w 0xc005c2450149 0xe0048001000a 0x2a1427680d50a21 0x1c00085a7038e) (w 0x3ec3cc80ae801f 0xf406a81050206 0x55c007820f157a 0x400286a90002)) (q (w 0x18f2008c0030012 0x12b405684a70222 0x6b40a9802d15ae 0x17940178abd1596) (w 0x1aa40078399001a 0x4002801102ae 0x1400580030012 0x1002001c0090002))) (q (w 0x45b9883d0416 0x240018029000e 0x1000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  intro h48 h79 h84 h86 h90 h95 h109 h111 h123 h128 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1413,(R u86 Z2783 86),Z4074⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),(R u63 Z3036 63),(R u65 Z443 65)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2053,Z3325,(R u111 (R u79 Z759 79) 111)⟩,⟨Z1129,(R (R Z2377 u109 109) u112 112),Z3947,Z1129⟩⟩,⟨⟨(R u65 Z125 65),Z1479,(R u63 Z2824 63),Z4095⟩,⟨(R u79 Z544 79),(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),(R u79 Z544 79)⟩,⟨(R u79 Z806 79),(R u98 Z2151 98),Z3773,(R u79 Z806 79)⟩,⟨Z1187,(R (R Z2539 u81 81) u114 114),(R Z3997 u109 109),Z1187⟩⟩,⟨⟨(R u65 Z237 65),Z1529,Z2912,(R Z4116 u107 107)⟩,⟨Z617,(R u98 Z1838 98),(R Z3201 u190 190),Z617⟩,⟨Z961,(R u48 Z2224 48),Z3905,Z961⟩,⟨Z1235,(R (R Z2645 u119 119) u123 123),Z4034,Z1235⟩⟩,⟨⟨(R u79 Z334 79),Z1606,Z2992,Z4155⟩,⟨Z704,(R u98 Z1948 98),(R u63 Z3241 63),Z704⟩,⟨(R u86 Z1059 86),(R (R Z2297 u47 47) u173 173),Z3926,(R u86 Z1059 86)⟩,⟨(R Z1367 u155 155),(R Z2724 u181 181),Z4052,(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1430,Z2793,Z4078⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1689 65) 98),Z3081,(R u65 Z450 65)⟩,⟨(R (R u79 Z771 79) u95 95),Z2064,Z3489,(R (R u79 Z771 79) u95 95)⟩,⟨(R Z1153 u151 151),(R (R u48 (R Z2457 u47 47) 48) u176 176),(R Z3951 u109 109),(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1495 u95 95) u125 125),(R Z2880 u184 184),Z4100⟩,⟨Z565,Z1763,(R u63 Z3128 63),Z565⟩,⟨Z814,(R u98 Z2158 98),Z3817,Z814⟩,⟨Z1202,(R u34 (R u18 Z2561 18) 34),Z4020,Z1202⟩⟩,⟨⟨Z275,Z1536,(R Z2938 u185 185),(R Z4121 u107 107)⟩,⟨Z638,Z1852,(R (R Z3224 u125 125) u128 128),Z638⟩,⟨(R (R Z966 u81 81) u84 84),Z2233,Z3912,(R (R Z966 u81 81) u84 84)⟩,⟨Z1277,Z2670,(R Z4038 u103 103),Z1277⟩⟩,⟨⟨Z381,(R Z1630 u160 160),(R (R Z3013 u90 90) u114 114),Z4159⟩,⟨Z713,(R (R Z1979 u47 47) u167 167),(R u63 Z3265 63),Z713⟩,⟨Z1069,Z2329,(R Z3930 u109 109),Z1069⟩,⟨Z1381,Z2745,Z4059,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1444 u84 84) u90 90),(R u63 Z2808 63),(R Z4082 u107 107)⟩,⟨Z498,(R u34 Z1714 34),(R Z3096 u188 188),Z498⟩,⟨Z791,Z2077,Z3613,Z791⟩,⟨Z1158,(R (R u48 Z2461 48) u176 176),Z3958,Z1158⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1500,Z2897,(R (R Z4104 u103 103) u109 109)⟩,⟨Z604,Z1799,(R u63 Z3138 63),Z604⟩,⟨(R Z829 u112 112),Z2172,Z3868,(R Z829 u112 112)⟩,⟨Z1216,(R Z2619 u179 179),(R Z4024 u109 109),Z1216⟩⟩,⟨⟨(R Z295 u66 66),(R u86 Z1546 86),Z2958,(R Z4127 u109 109)⟩,⟨Z650,(R (R Z1900 u103 103) u109 109),(R Z3229 u128 128),Z650⟩,⟨(R u18 Z985 18),(R (R Z2270 u107 107) u112 112),Z3916,(R u18 Z985 18)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2681,Z4044,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z403,Z1644,(R u63 Z3019 63),Z4163⟩,⟨Z721,Z2011,(R u63 Z3269 63),Z721⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u48 Z2333 48),Z3936,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z4063,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1470 u157 157),(R u63 Z2817 63),Z4091⟩,⟨Z522,(R u98 Z1731 98),Z3117,Z522⟩,⟨(R u48 Z796 48),Z2117,Z3639,(R u48 Z796 48)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2513,Z3983,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1510,(R (R Z2907 u119 119) u128 128),(R Z4111 u103 103)⟩,⟨Z613,(R u98 Z1828 98),Z3184,Z613⟩,⟨Z917,(R (R Z2193 u47 47) u171 171),Z3901,Z917⟩,⟨(R u86 Z1223 86),Z2630,Z4030,(R u86 Z1223 86)⟩⟩,⟨⟨(R u79 Z328 79),(R u63 Z1562 63),(R (R Z2964 u123 123) u125 125),(R Z4131 u109 109)⟩,⟨(R Z669 u109 109),(R u98 Z1936 98),(R u63 Z3236 63),(R Z669 u109 109)⟩,⟨(R u86 Z1052 86),Z2282,Z3922,(R u86 Z1052 86)⟩,⟨Z1356,(R (R Z2699 u84 84) u114 114),Z4048,Z1356⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1655 u95 95) u128 128),(R u63 Z3029 63),Z4167⟩,⟨(R u79 Z752 79),(R u48 Z2020 48),(R u63 Z3273 63),(R u79 Z752 79)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u48 Z2345 48),Z3943,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1401,(R Z2776 u22 22),(R Z4067 u103 103),Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1418,Z2787,Z4075⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z3037 63),(R u65 Z446 65)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2056,Z3327,(R u111 (R u79 Z763 79) 111)⟩,⟨Z1133,(R u48 Z2448 48),Z3948,Z1133⟩⟩,⟨⟨(R u65 Z126 65),Z1481,(R u63 Z2826 63),Z4096⟩,⟨Z546,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3125 63),Z546⟩,⟨(R u79 Z808 79),(R u98 Z2152 98),Z3794,(R u79 Z808 79)⟩,⟨Z1190,(R u34 (R u18 Z2551 18) 34),Z4017,Z1190⟩⟩,⟨⟨(R u65 Z238 65),Z1530,(R Z2933 u185 185),(R Z4118 u107 107)⟩,⟨Z618,(R u98 Z1839 98),Z3220,Z618⟩,⟨Z962,(R u48 Z2228 48),(R Z3906 u103 103),Z962⟩,⟨Z1248,(R (R Z2646 u119 119) u123 123),Z4035,Z1248⟩⟩,⟨⟨(R u79 Z340 79),Z1620,Z2994,Z4156⟩,⟨Z705,(R u98 Z1949 98),(R u63 Z3243 63),Z705⟩,⟨Z1063,(R (R Z2299 u47 47) u173 173),Z3927,Z1063⟩,⟨Z1369,(R Z2726 u181 181),(R Z4053 u103 103),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1439,(R u86 Z2794 86),(R Z4079 u103 103)⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1692 65) 98),(R Z3092 u188 188),(R u65 Z452 65)⟩,⟨Z777,Z2065,Z3496,Z777⟩,⟨(R Z1154 u151 151),(R (R u48 (R Z2458 u47 47) 48) u176 176),Z3955,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1496 u95 95) u125 125),(R Z2881 u184 184),Z4101⟩,⟨Z593,Z1764,(R u63 Z3135 63),Z593⟩,⟨Z815,(R u98 Z2160 98),Z3848,Z815⟩,⟨(R u86 Z1210 86),Z2594,Z4021,(R u86 Z1210 86)⟩⟩,⟨⟨(R u86 Z276 86),(R u86 Z1540 86),Z2946,(R Z4122 u107 107)⟩,⟨(R u79 Z645 79),Z1866,(R (R Z3225 u125 125) u128 128),(R u79 Z645 79)⟩,⟨(R (R Z967 u81 81) u84 84),(R u48 Z2242 48),Z3913,(R (R Z967 u81 81) u84 84)⟩,⟨Z1280,Z2673,(R Z4039 u107 107),Z1280⟩⟩,⟨⟨Z386,(R Z1631 u160 160),(R (R Z3015 u90 90) u114 114),Z4160⟩,⟨Z718,(R (R Z1982 u47 47) u167 167),(R u63 Z3266 63),Z718⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u48 Z2330 48),Z3932,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z4060,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1446 u84 84) u90 90),(R u63 Z2811 63),(R Z4083 u109 109)⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1715 34),Z3111,(R (R Z509 u66 66) u90 90)⟩,⟨(R u48 Z792 48),Z2089,Z3632,(R u48 Z792 48)⟩,⟨Z1161,Z2488,Z3959,Z1161⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1501,Z2901,(R Z4108 u103 103)⟩,⟨Z605,(R u34 Z1810 34),(R u63 Z3139 63),Z605⟩,⟨(R u18 (R u1 Z833 1) 18),Z2178,Z3895,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1217,(R Z2620 u179 179),Z4026,Z1217⟩⟩,⟨⟨Z300,(R Z1549 u90 90),(R (R Z2959 u123 123) u125 125),(R Z4128 u109 109)⟩,⟨Z652,Z1905,(R u63 Z3232 63),Z652⟩,⟨Z1023,(R (R Z2271 u107 107) u112 112),Z3917,Z1023⟩,⟨(R (R Z1286 u81 81) u90 90),Z2690,Z4045,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z404,Z1649,(R u63 Z3023 63),Z4164⟩,⟨Z722,(R u48 Z2013 48),(R u63 (R u48 Z3270 48) 63),Z722⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2339,Z3937,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1394,(R (R Z2752 u119 119) u125 125),Z4064,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1471 u157 157),(R u63 Z2820 63),Z4092⟩,⟨(R u79 Z539 79),(R u98 Z1732 98),(R (R Z3118 u123 123) u128 128),(R u79 Z539 79)⟩,⟨(R u48 Z797 48),(R u34 Z2131 34),Z3649,(R u48 Z797 48)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2525,Z3987,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1512,(R (R Z2909 u119 119) u128 128),(R Z4112 u103 103)⟩,⟨Z614,(R u98 Z1829 98),(R Z3198 u190 190),Z614⟩,⟨Z935,(R (R Z2195 u47 47) u171 171),Z3902,Z935⟩,⟨(R u86 Z1224 86),Z2636,Z4031,(R u86 Z1224 86)⟩⟩,⟨⟨Z329,(R u63 Z1566 63),Z2965,(R Z4132 u109 109)⟩,⟨Z671,(R u98 Z1937 98),(R u63 Z3237 63),Z671⟩,⟨(R u86 Z1053 86),Z2283,Z3923,(R u86 Z1053 86)⟩,⟨(R Z1363 u155 155),Z2700,Z4049,(R Z1363 u155 155)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1656 u95 95) u128 128),(R u63 Z3030 63),(R u65 Z437 65)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2021,(R u63 (R u48 Z3274 48) 63),(R u111 (R u79 Z754 79) 111)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2374,Z3944,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1402,(R Z2779 u22 22),(R Z4068 u107 107),Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1426,(R u86 Z2788 86),Z4076⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),Z3071,(R u65 Z447 65)⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2058 u103 103) u112 112),Z3328,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1136,(R u48 Z2453 48),(R Z3949 u103 103),Z1136⟩⟩,⟨⟨(R u65 Z127 65),Z1490,Z2859,Z4098⟩,⟨(R u79 Z550 79),Z1746,(R u63 Z3126 63),(R u79 Z550 79)⟩,⟨(R u79 Z809 79),(R u98 Z2154 98),Z3799,(R u79 Z809 79)⟩,⟨Z1191,(R u34 (R u18 Z2557 18) 34),Z4018,Z1191⟩⟩,⟨⟨(R u65 Z239 65),(R u86 Z1534 86),(R Z2934 u185 185),(R Z4119 u107 107)⟩,⟨Z628,(R u98 Z1840 98),Z3221,Z628⟩,⟨Z963,(R u48 Z2229 48),(R Z3907 u107 107),Z963⟩,⟨Z1273,Z2647,Z4036,Z1273⟩⟩,⟨⟨(R u79 Z343 79),(R Z1628 u160 160),Z2997,Z4157⟩,⟨Z706,Z1961,(R u63 Z3245 63),Z706⟩,⟨Z1064,(R (R Z2300 u47 47) u173 173),(R Z3928 u103 103),Z1064⟩,⟨Z1370,Z2732,(R Z4054 u107 107),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1441 u84 84) u90 90),(R u86 Z2795 86),(R Z4080 u103 103)⟩,⟨Z455,(R u98 (R u65 Z1694 65) 98),(R Z3093 u188 188),Z455⟩,⟨Z789,Z2070,Z3498,Z789⟩,⟨(R Z1155 u151 151),(R (R u48 (R Z2459 u47 47) 48) u176 176),Z3956,(R Z1155 u151 151)⟩⟩,⟨⟨Z172,(R (R Z1497 u95 95) u125 125),(R Z2883 u184 184),Z4102⟩,⟨Z594,Z1770,(R u63 Z3136 63),Z594⟩,⟨Z817,(R u98 Z2161 98),Z3854,Z817⟩,⟨(R u86 Z1211 86),(R Z2615 u179 179),(R Z4022 u103 103),(R u86 Z1211 86)⟩⟩,⟨⟨(R u86 Z281 86),(R u86 Z1541 86),Z2947,(R Z4123 u107 107)⟩,⟨(R u79 Z646 79),Z1888,(R (R Z3226 u125 125) u128 128),(R u79 Z646 79)⟩,⟨(R u18 Z972 18),Z2265,Z3914,(R u18 Z972 18)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2678,(R Z4040 u109 109),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z400,(R Z1632 u160 160),(R (R Z3016 u90 90) u114 114),Z4161⟩,⟨Z719,(R (R Z1983 u47 47) u167 167),(R u63 (R u48 Z3267 48) 63),Z719⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u48 Z2331 48),Z3934,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z4061,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1447,(R u63 Z2814 63),(R Z4084 u109 109)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),Z3112,(R (R Z510 u66 66) u90 90)⟩,⟨(R u48 Z793 48),(R (R Z2111 u107 107) u109 109),Z3633,(R u48 Z793 48)⟩,⟨Z1167,Z2499,Z3960,Z1167⟩⟩,⟨⟨(R u1 Z207 1),Z1503,Z2904,(R Z4109 u103 103)⟩,⟨Z611,(R u98 Z1826 98),(R u63 Z3140 63),Z611⟩,⟨(R u18 (R u1 Z840 1) 18),Z2184,Z3896,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1218,Z2623,Z4028,Z1218⟩⟩,⟨⟨Z310,(R u63 Z1557 63),(R (R Z2960 u123 123) u125 125),(R Z4129 u109 109)⟩,⟨(R u79 Z656 79),(R u34 Z1911 34),(R u63 Z3233 63),(R u79 Z656 79)⟩,⟨Z1038,(R (R Z2272 u107 107) u112 112),Z3918,Z1038⟩,⟨(R u18 Z1306 18),(R (R Z2696 u84 84) u114 114),Z4046,(R u18 Z1306 18)⟩⟩,⟨⟨Z405,(R Z1653 u95 95),(R u63 Z3024 63),Z4165⟩,⟨Z723,(R u48 Z2016 48),(R u63 Z3271 63),Z723⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u48 Z2341 48),Z3938,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1397,Z2753,Z4065,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1473 u157 157),(R u63 Z2821 63),Z4093⟩,⟨Z541,(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),Z541⟩,⟨(R u79 Z804 79),(R u98 Z2145 98),Z3706,(R u79 Z804 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2537 u81 81) u114 114),Z3989,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1516,(R (R Z2910 u119 119) u128 128),(R Z4113 u103 103)⟩,⟨Z615,(R u98 Z1836 98),(R Z3199 u190 190),Z615⟩,⟨Z941,(R (R Z2196 u47 47) u171 171),Z3903,Z941⟩,⟨Z1228,(R (R Z2641 u119 119) u123 123),Z4032,Z1228⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1568 63),Z2966,Z4153⟩,⟨Z701,(R u98 Z1942 98),(R u63 Z3238 63),Z701⟩,⟨(R u86 Z1057 86),Z2284,Z3924,(R u86 Z1057 86)⟩,⟨(R Z1364 u155 155),(R Z2721 u181 181),Z4050,(R Z1364 u155 155)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3031 63),(R u65 Z440 65)⟩,⟨(R u79 Z755 79),(R u48 Z2025 48),Z3317,(R u79 Z755 79)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2375,Z3945,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1404,Z2781,(R Z4069 u109 109),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,(R u86 Z2789 86),Z4077⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),Z3075,(R u65 Z449 65)⟩,⟨(R u111 (R u79 Z768 79) 111),(R (R Z2059 u103 103) u112 112),Z3488,(R u111 (R u79 Z768 79) 111)⟩,⟨(R Z1151 u151 151),(R (R u48 (R Z2456 u47 47) 48) u176 176),(R Z3950 u107 107),(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1494 u95 95),Z2869,Z4099⟩,⟨(R u79 Z555 79),Z1751,(R u63 Z3127 63),(R u79 Z555 79)⟩,⟨(R u79 Z811 79),(R u98 Z2157 98),Z3813,(R u79 Z811 79)⟩,⟨Z1192,(R u34 (R u18 Z2560 18) 34),Z4019,Z1192⟩⟩,⟨⟨Z244,(R u86 Z1535 86),(R Z2935 u185 185),(R Z4120 u107 107)⟩,⟨Z637,(R u98 Z1841 98),Z3222,Z637⟩,⟨(R (R Z964 u81 81) u84 84),(R u48 Z2230 48),(R Z3908 u109 109),(R (R Z964 u81 81) u84 84)⟩,⟨Z1274,Z2652,Z4037,Z1274⟩⟩,⟨⟨Z353,(R Z1629 u160 160),Z3003,Z4158⟩,⟨Z712,Z1964,(R (R u63 (R Z3247 u47 47) 63) u191 191),Z712⟩,⟨Z1065,(R (R Z2302 u47 47) u173 173),(R Z3929 u107 107),Z1065⟩,⟨Z1375,Z2733,(R Z4055 u109 109),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1442 u84 84) u90 90),(R u86 Z2799 86),(R Z4081 u107 107)⟩,⟨Z486,(R u98 (R u65 Z1695 65) 98),(R Z3094 u188 188),Z486⟩,⟨(R u48 Z790 48),Z2076,Z3582,(R u48 Z790 48)⟩,⟨Z1156,(R (R u48 (R Z2460 u47 47) 48) u176 176),Z3957,Z1156⟩⟩,⟨⟨Z185,(R (R Z1499 u95 95) u125 125),(R Z2884 u184 184),(R (R Z4103 u103 103) u107 107)⟩,⟨Z599,(R (R Z1794 u103 103) u107 107),(R u63 Z3137 63),Z599⟩,⟨Z820,(R u98 Z2163 98),Z3866,Z820⟩,⟨(R u86 Z1212 86),(R Z2616 u179 179),(R Z4023 u107 107),(R u86 Z1212 86)⟩⟩,⟨⟨(R u86 Z287 86),Z1542,Z2948,(R Z4125 u109 109)⟩,⟨(R u79 Z647 79),(R (R Z1899 u103 103) u109 109),(R (R Z3227 u125 125) u128 128),(R u79 Z647 79)⟩,⟨(R u18 Z974 18),Z2269,Z3915,(R u18 Z974 18)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2679,Z4042,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z401,Z1643,(R (R Z3017 u90 90) u114 114),Z4162⟩,⟨Z720,(R (R Z1984 u47 47) u167 167),(R u63 Z3268 63),Z720⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u48 Z2332 48),Z3935,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2749 u119 119),Z4062,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1469 u157 157),(R u63 Z2815 63),Z4087⟩,⟨Z512,(R u98 Z1730 98),Z3113,Z512⟩,⟨(R u48 Z795 48),(R (R Z2112 u107 107) u109 109),Z3635,(R u48 Z795 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2512,Z3981,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1504,(R (R Z2906 u119 119) u128 128),(R Z4110 u103 103)⟩,⟨Z612,(R u98 Z1827 98),Z3177,Z612⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R Z2191 u47 47) u171 171),Z3900,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R u86 Z1222 86),Z2624,Z4029,(R u86 Z1222 86)⟩⟩,⟨⟨Z319,(R u63 Z1560 63),(R (R Z2961 u123 123) u125 125),(R Z4130 u109 109)⟩,⟨(R u79 Z658 79),(R u98 Z1932 98),(R u63 Z3234 63),(R u79 Z658 79)⟩,⟨(R u86 Z1051 86),(R (R Z2274 u107 107) u112 112),Z3920,(R u86 Z1051 86)⟩,⟨Z1341,(R (R Z2697 u84 84) u114 114),Z4047,Z1341⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1654 u95 95) u128 128),(R u63 Z3025 63),Z4166⟩,⟨(R u79 Z751 79),(R u48 Z2019 48),(R u63 (R u48 Z3272 48) 63),(R u79 Z751 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u48 Z2343 48),Z3939,(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1400,Z2755,Z4066,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1478,(R u63 Z2823 63),Z4094⟩,⟨(R u79 Z543 79),(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),(R u79 Z543 79)⟩,⟨(R u79 Z805 79),(R u98 Z2148 98),Z3756,(R u79 Z805 79)⟩,⟨Z1182,(R (R Z2538 u81 81) u114 114),(R Z3995 u107 107),Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u86 Z1528 86),(R Z2911 u128 128),(R (R Z4114 u107 107) u109 109)⟩,⟨Z616,(R u98 Z1837 98),(R Z3200 u190 190),Z616⟩,⟨Z960,Z2223,Z3904,Z960⟩,⟨(R Z1233 u84 84),(R (R Z2642 u119 119) u123 123),Z4033,(R Z1233 u84 84)⟩⟩,⟨⟨Z332,(R u63 Z1571 63),Z2989,Z4154⟩,⟨Z702,(R u98 Z1943 98),(R u63 Z3240 63),Z702⟩,⟨(R u86 Z1058 86),Z2294,Z3925,(R u86 Z1058 86)⟩,⟨(R Z1366 u155 155),(R Z2722 u181 181),Z4051,(R Z1366 u155 155)⟩⟩,⟨⟨(R u65 Z441 65),Z1659,(R u63 Z3035 63),(R u65 Z441 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u48 Z2031 48),Z3318,(R u111 (R u79 Z757 79) 111)⟩,⟨(R u86 Z1126 86),(R (R Z2376 u109 109) u112 112),Z3946,(R u86 Z1126 86)⟩,⟨Z1412,Z2782,Z4073,Z1412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
