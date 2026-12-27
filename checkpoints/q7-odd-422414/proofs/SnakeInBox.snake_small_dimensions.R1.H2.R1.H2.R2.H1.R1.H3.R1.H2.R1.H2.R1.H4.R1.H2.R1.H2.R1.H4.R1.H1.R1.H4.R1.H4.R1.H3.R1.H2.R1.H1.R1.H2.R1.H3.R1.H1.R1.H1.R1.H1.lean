import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816485367955) (lf 495454789460115498) (lf 14362001475)) (node (lf 1187857) (lf 68723839311901) (lf 66528305946681) (lf 1187857)) (node (lf 120407194820755) (lf 15638012041) (lf 3285391) (lf 120407194820755)) (node (lf 15637749897) (lf 51683154083866) (lf 138549069316126) (lf 15637749897))) (node (node (lf 13356032135) (lf 65424767508519) (lf 7449731119) (lf 14362124374)) (node (lf 14161436819) (lf 9298010295745849426076) (lf 138554707230906) (lf 14161436819)) (node (lf 10671571094) (lf 13893165199) (lf 131951059927056) (lf 10671571094)) (node (lf 12684992683) (lf 138553096568988) (lf 16644333688) (lf 12684992683))) (node (node (lf 13624369291) (lf 106115288604825) (lf 531487984525656114) (lf 15435907174)) (node (lf 118208171548823) (lf 4722659250934311682080) (lf 974943) (lf 118208171548823)) (node (lf 811043) (lf 50033618214931) (lf 131951596797976) (lf 811043)) (node (lf 96218744414351) (lf 1892455) (lf 548918) (lf 96218744414351))) (node (node (lf 96216999387275) (lf 103916399583387) (lf 139104933028053) (lf 96216999387275)) (node (lf 32437673631771) (lf 118211393167559) (lf 3350935) (lf 32437673631771)) (node (lf 56628540203047) (lf 2007253) (lf 133051376877596) (lf 56628540203047)) (node (lf 97318524493969) (lf 66528037642313) (lf 126456320278586) (lf 97318524493969)))) (node (node (node (lf 1204363) (lf 1482805) (lf 68727060930605) (lf 16107044931)) (node (lf 792713258540826760) (lf 139101174472891) (lf 4722911483302723125304) (lf 792713258540826760)) (node (lf 120409073868947) (lf 58829979607051) (lf 85771570872336) (lf 120409073868947)) (node (lf 58827026554891) (lf 14698569883) (lf 12483584058) (lf 58827026554891))) (node (node (lf 110511187435657) (lf 4353710855362368028694) (lf 4722875450107926216752) (lf 133055269191766)) (node (lf 99516339658901) (lf 4362592303) (lf 576529479565672508) (lf 99516339658901)) (node (lf 18144022470681) (lf 16174932169) (lf 85772107743256) (lf 18144022470681)) (node (lf 12684992653) (lf 6376054863) (lf 105564793733166) (lf 12684992653))) (node (node (lf 24740957921293) (lf 864792845361676440) (lf 134706483716275) (lf 138553901154406)) (node (lf 711652314142883974) (lf 12953551032) (lf 778303) (lf 711652314142883974)) (node (lf 1859747) (lf 118211795902611) (lf 86871887822876) (lf 1859747)) (node (lf 96768768655502) (lf 4353927053985891008550) (lf 827446) (lf 96768768655502))) (node (node (lf 113811198713999) (lf 12550758555) (lf 8121147507) (lf 113811198713999)) (node (lf 32437673615371) (lf 127008023109831) (lf 3326251) (lf 32437673615371)) (node (lf 1035920284480454790) (lf 4353854988144777674774) (lf 95668115193886) (lf 1035920284480454790)) (node (lf 106114751766673) (lf 132506789404841) (lf 136351925076026) (lf 106114751766673)))) (node (node (node (lf 1105927) (lf 16443154611) (lf 7584211047) (lf 119860592590926)) (node (lf 10403094675) (lf 106115557138589) (lf 16712007864) (lf 10403094675)) (node (lf 10537361557) (lf 14631395466) (lf 9664118800) (lf 10537361557)) (node (lf 102816082649227) (lf 14698504347) (lf 14362632278) (lf 102816082649227))) (node (node (lf 2885787659) (lf 35737953558569) (lf 16175145137) (lf 14630600794)) (node (lf 1237015) (lf 4228341791) (lf 2072765) (lf 1237015)) (node (lf 35736342749209) (lf 1974473) (lf 10200989720) (lf 35736342749209)) (node (lf 61026049810471) (lf 106993846205060452603936802) (lf 126455514972206) (lf 61026049810471))) (node (node (lf 94568470126730) (lf 1116998273120665752) (lf 68727597867123) (lf 16912449642)) (node (lf 1253401) (lf 614467) (lf 8658067521) (lf 1253401)) (node (lf 1482915) (lf 133605092909203) (lf 102265050841116) (lf 1482915)) (node (lf 35737416622097) (lf 127008828350631) (lf 16241279030) (lf 35737416622097))) (node (node (lf 96217938911367) (lf 35738222026797) (lf 7986896999) (lf 96217938911367)) (node (lf 102815008792731) (lf 963883583378350214) (lf 3342661) (lf 102815008792731)) (node (lf 11879653543) (lf 118211594469526) (lf 113260301500446) (lf 11879653543)) (node (lf 132504104607889) (lf 136905372803241) (lf 119859653066816) (lf 132504104607889)))) (node (node (node (lf 11208351879) (lf 12685058197) (lf 7449960527) (lf 133054732320846)) (node (lf 12013723795) (lf 139101174472861) (lf 2072763) (lf 12013723795)) (node (lf 846763051944411276) (lf 495447641359466510) (lf 117657408552976) (lf 846763051944411276)) (node (lf 3020251149) (lf 14698586269) (lf 16107462768) (lf 3020251149))) (node (node (lf 10403045515) (lf 66524816023577) (lf 64329148424243) (lf 138553095848026)) (node (lf 47832447049751) (lf 1581121) (lf 1056879) (lf 47832447049751)) (node (lf 35736342732817) (lf 131955221397648) (lf 117657945423896) (lf 35736342732817)) (node (lf 4058562945234340462606) (lf 827491) (lf 136351119769646) (lf 4058562945234340462606))) (node (node (lf 43433863553039) (lf 279256166205571098) (lf 139104933028083) (lf 136355683172466)) (node (lf 84122707067016) (lf 1745097) (lf 3162371) (lf 84122707067016)) (node (lf 98967590600866) (lf 1744981) (lf 119857237147676) (lf 98967590600866)) (node (lf 106114751783085) (lf 127558852591782) (lf 12482797626) (lf 106114751783085))) (node (node (lf 7600770206283894702214) (lf 68723570860077) (lf 7986798647) (lf 7600770206283894702214)) (node (lf 102814874558603) (lf 1646791) (lf 3318163) (lf 102814874558603)) (node (lf 11879653513) (lf 66526426882121) (lf 10604068894) (lf 11879653513)) (node (lf 63225610018867) (lf 61030211084363) (lf 133053792796736) (lf 63225610018867))))) (node (node (node (node (lf 1138823) (lf 837768498751226002) (lf 1941613) (lf 14630469699)) (node (lf 9731956873) (lf 106115557187765) (lf 4722911483303528562776) (lf 9731956873)) (node (lf 102815008776331) (lf 1663051) (lf 3342709) (lf 102815008776331)) (node (lf 1400875) (lf 51683154018330) (lf 11678277678) (lf 1400875))) (node (node (lf 7305658333200028598407) (lf 65424633258023) (lf 1974385) (lf 126458199326806)) (node (lf 7748434236364146507923) (lf 9298023808193998979228) (lf 2072701) (lf 7748434236364146507923)) (node (lf 10671571086) (lf 113813078204559) (lf 133050571571216) (lf 10671571086)) (node (lf 15906218155) (lf 6376087639) (lf 16912769148) (lf 15906218155))) (node (node (lf 13624500363) (lf 136902151184553) (lf 16443662563) (lf 131956831289446)) (node (lf 118207768879239) (lf 4722659250934043246624) (lf 974911) (lf 118207768879239)) (node (lf 1368227) (lf 102158438002440724053245970) (lf 133051108442136) (lf 1368227)) (node (lf 792729753094504590) (lf 4353927054535982596166) (lf 13825065014) (lf 792729753094504590))) (node (node (lf 87420906365063) (lf 12685107371) (lf 139104933028021) (lf 87420906365063)) (node (lf 50029859676187) (lf 127007486189767) (lf 3178789) (lf 50029859676187)) (node (lf 127005338443943) (lf 1745045) (lf 136349911810076) (lf 127005338443943)) (node (lf 132503030849705) (lf 66528037642281) (lf 12483117114) (lf 132503030849705)))) (node (node (node (lf 1335435) (lf 7852204085) (lf 110016382146554406048989228) (lf 16241279043)) (node (lf 1204243) (lf 103916399665309) (lf 16712106216) (lf 1204243)) (node (lf 120409073868939) (lf 99740291179273090748661770) (lf 86871082516496) (lf 120409073868939)) (node (lf 90068884478223274941366282) (lf 14698504347) (lf 12886237248) (lf 90068884478223274941366282))) (node (node (lf 110512261243017) (lf 4353710854812276670486) (lf 576522882093252656) (lf 136353804124246)) (node (lf 117108525703317) (lf 4362592287) (lf 70377133735996) (lf 117108525703317)) (node (lf 18144022470673) (lf 1974479) (lf 86871619387416) (lf 18144022470673)) (node (lf 15906349229) (lf 6376054815) (lf 113261375242286) (lf 15906349229))) (node (node (lf 42333143965709) (lf 1116998273120764072) (lf 16309313747) (lf 16107044970)) (node (lf 963857191877664914) (lf 12953551024) (lf 576525630872207422) (lf 963857191877664914)) (node (lf 10773348927599370633250) (lf 133605361361107) (lf 10940022812) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 128108608643271) (lf 15435874358) (lf 96218677297294))) (node (node (lf 96217938911371) (lf 846779546229620890) (lf 8121147495) (lf 96217938911371)) (node (lf 50031738740763) (lf 118211393151111) (lf 3277107) (lf 50031738740763)) (node (lf 1035923583015338118) (lf 4353854987594686316566) (lf 10603642910) (lf 1035923583015338118)) (node (lf 132504104607917) (lf 136904835915977) (lf 138550948364346) (lf 132504104607917)))) (node (node (node (lf 9597689991) (lf 12685090997) (lf 7584211023) (lf 126457662455886)) (node (lf 12013707411) (lf 139101174472885) (lf 136905574121656) (lf 12013707411)) (node (lf 12684861595) (lf 1695823) (lf 102264245534736) (lf 12684861595)) (node (lf 783720904639398026) (lf 1794261) (lf 14631067738) (lf 783720904639398026))) (node (node (lf 5033287691) (lf 35737953558553) (lf 132506990739632) (lf 131956025983066)) (node (lf 30238650343447) (lf 4228309039) (lf 16980549821) (lf 30238650343447)) (node (lf 35736342749201) (lf 1646737) (lf 102264782405656) (lf 35736342749201)) (node (lf 4058562945784431853606) (lf 106994141352965631956762658) (lf 11677810734) (lf 4058562945784431853606))) (node (node (lf 1171471) (lf 1531963) (lf 68727597867093) (lf 133057014022256)) (node (lf 84122774184073) (lf 680003) (lf 8658034801) (lf 84122774184073)) (node (lf 1417385) (lf 1089990970954121427) (lf 105563585773596) (lf 1417385)) (node (lf 62126769446959) (lf 127558852821190) (lf 16643981366) (lf 62126769446959))) (node (node (lf 113810124955783) (lf 35738222026781) (lf 7986896983) (lf 113810124955783)) (node (lf 120407194837147) (lf 1035941177416278150) (lf 3342667) (lf 120407194837147)) (node (lf 12416524455) (lf 14430126230) (lf 117658348077086) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 1080992019110232232) (lf 126456722931776) (lf 8855234388183685070992)))) (node (node (node (lf 13355835527) (lf 16443220149) (lf 7449960495) (lf 136353267253326)) (node (lf 14161207443) (lf 9298023808194401697964) (lf 1990875) (lf 14161207443)) (node (lf 1302559) (lf 495447641359433742) (lf 119856431841296) (lf 1302559)) (node (lf 7315234859) (lf 2072789) (lf 16241279011) (lf 7315234859))) (node (node (lf 11476787339) (lf 106115288703129) (lf 531488535422451794) (lf 16107044965)) (node (lf 87421443301523) (lf 2398355985748246003744) (lf 1056863) (lf 87421443301523)) (node (lf 35736342700049) (lf 1728595) (lf 119856968712216) (lf 35736342700049)) (node (lf 97318524510375) (lf 860261) (lf 138550143057966) (lf 97318524510375))) (node (node (lf 43432789794823) (lf 279255615845777434) (lf 136905641320661) (lf 138554706460786)) (node (lf 101165338640520) (lf 1736904) (lf 3187075) (lf 101165338640520)) (node (lf 1368103) (lf 7852433491) (lf 126454307012636) (lf 1368103)) (node (lf 97318524526737) (lf 127008761233574) (lf 113262180548666) (lf 97318524526737))) (node (node (lf 7600842263877932630150) (lf 68723570860061) (lf 7986667575) (lf 7600842263877932630150)) (node (lf 120407060603019) (lf 15638012103) (lf 3162467) (lf 120407060603019)) (node (lf 15637815465) (lf 66526426882073) (lf 131951999451166) (lf 15637815465)) (node (lf 63225878470707) (lf 59930564976683) (lf 136352327729216) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 1089973376486105250) (lf 68727060930667) (lf 15435874371)) (node (lf 11879456909) (lf 106115557187757) (lf 4722911483303528562744) (lf 11879456909)) (node (lf 120407194820747) (lf 50033081294923) (lf 3187075) (lf 120407194820747)) (node (lf 58827026571307) (lf 423388398255423514) (lf 442403) (lf 58827026571307))) (node (node (lf 84122371432583) (lf 4353710855362368127014) (lf 70926084186161) (lf 14362165334)) (node (lf 86321931657363) (lf 4362592315) (lf 68727329366077) (lf 86321931657363)) (node (lf 10671538318) (lf 113813011087502) (lf 136349106503696) (lf 10671538318)) (node (lf 12685025453) (lf 6376087631) (lf 11677384750) (lf 12685025453))) (node (node (lf 7453250302387237781643) (lf 136902151184537) (lf 16443662547) (lf 133056342933606)) (node (lf 118208171532435) (lf 106115557171377) (lf 909407) (lf 118208171532435)) (node (lf 1400995) (lf 120410953392339) (lf 136349643374616) (lf 1400995)) (node (lf 96768768688294) (lf 4353927054535982596134) (lf 14362001462) (lf 96768768688294))) (node (node (lf 96217938927759) (lf 12685107355) (lf 136905641074869) (lf 96217938927759)) (node (lf 50031738724379) (lf 127008023060679) (lf 3260709) (lf 50031738724379)) (node (lf 127005338427527) (lf 1761367) (lf 138548935098396) (lf 127005338427527)) (node (lf 106114751783057) (lf 136905372803303) (lf 131953878499386) (lf 106114751783057)))) (node (node (node (lf 1335443) (lf 12416622771) (lf 16913375404) (lf 16912449603)) (node (lf 5570453523) (lf 103916399599773) (lf 136905574121656) (lf 5570453523)) (node (lf 8043618171440365453450) (lf 120410416439435) (lf 10939924496) (lf 8043618171440365453450)) (node (lf 102816082665643) (lf 14698569931) (lf 13825761358) (lf 102816082665643))) (node (node (lf 900812294115631238) (lf 1515577) (lf 576522882093219888) (lf 138552827412566)) (node (lf 954862087250813074) (lf 4228341815) (lf 70377133670460) (lf 954862087250813074)) (node (lf 35736342749213) (lf 1695889) (lf 10939990040) (lf 35736342749213)) (node (lf 8707709976289488486540) (lf 6375989279) (lf 117659421818926) (lf 8707709976289488486540))) (node (node (lf 95117487743115) (lf 1116998273120764056) (lf 1099011914909499570) (lf 16241279082)) (node (lf 963853893275631750) (lf 12953518256) (lf 8658067577) (lf 963853893275631750)) (node (lf 1384611) (lf 133605361377491) (lf 95667980976156) (lf 1384611)) (node (lf 1450033) (lf 128108608643239) (lf 868406) (lf 1450033))) (node (node (lf 113810124955787) (lf 1548349) (lf 8121147479) (lf 113810124955787)) (node (lf 87421711769747) (lf 127007486173319) (lf 3350935) (lf 87421711769747)) (node (lf 1384489) (lf 118211661586583) (lf 102265185058846) (lf 1384489)) (node (lf 106114751733905) (lf 136904835915945) (lf 113262583201856) (lf 106114751733905)))) (node (node (node (lf 10134560903) (lf 12416622741) (lf 7584210991) (lf 13825294414)) (node (lf 14161191059) (lf 106115557073053) (lf 2072819) (lf 14161191059)) (node (lf 10537312397) (lf 61028197556295) (lf 105562780467216) (lf 10537312397)) (node (lf 837764100167843978) (lf 2072795) (lf 15436374118) (lf 837764100167843978))) (node (node (lf 9597722763) (lf 66524816023607) (lf 1990771) (lf 133055537627226)) (node (lf 47830836387863) (lf 4228309023) (lf 16980484285) (lf 47830836387863)) (node (lf 18143888220177) (lf 16174882961) (lf 105563317338136) (lf 18143888220177)) (node (lf 4058562945784431853582) (lf 15436898466) (lf 131953073193006) (lf 4058562945784431853582))) (node (node (lf 25840603766799) (lf 279256166205636650) (lf 68727597867061) (lf 136355548954736)) (node (lf 101715094462613) (lf 811075) (lf 8658034753) (lf 101715094462613)) (node (lf 1482921) (lf 981902380739747986) (lf 113260167282716) (lf 1482921)) (node (lf 62125695688721) (lf 127558852821158) (lf 16912449590) (lf 62125695688721))) (node (node (lf 113811198697607) (lf 68723839311931) (lf 7986896951) (lf 113811198697607)) (node (lf 102814874558611) (lf 1035945575462789254) (lf 3277139) (lf 102814874558611)) (node (lf 15637749927) (lf 14430027926) (lf 119857371365406) (lf 15637749927)) (node (lf 8855301943827363070096) (lf 1117020816129196200) (lf 12885770304) (lf 8855301943827363070096)))) (node (node (node (lf 11208417415) (lf 9002857885867424759956) (lf 7449927759) (lf 138552290541646)) (node (lf 12013756563) (lf 9298023808194401697948) (lf 1990843) (lf 12013756563)) (node (lf 18144022454287) (lf 4058707078016750108686) (lf 126453501706256) (lf 18144022454287)) (node (lf 7315365933) (lf 1745053) (lf 16241680498) (lf 7315365933))) (node (node (lf 13624270987) (lf 136902151184565) (lf 531488535422451762) (lf 16643981413)) (node (lf 118207768879251) (lf 4722659250934311747632) (lf 1056831) (lf 118207768879251)) (node (lf 319523) (lf 50033618231379) (lf 126454038577176) (lf 319523)) (node (lf 97318524510351) (lf 893029) (lf 12482723894) (lf 97318524510351))) (node (node (lf 43433863667727) (lf 103916399648923) (lf 136905641320629) (lf 138555109113976)) (node (lf 101165338624136) (lf 1630279) (lf 3285391) (lf 101165338624136)) (node (lf 30239724216359) (lf 1745107) (lf 10469851164) (lf 30239724216359)) (node (lf 132503030849709) (lf 1908841) (lf 117660227125306) (lf 132503030849709))) (node (node (lf 7600842271574581174410) (lf 68723839311925) (lf 2039929) (lf 7600842271574581174410)) (node (lf 120409073885339) (lf 1908937) (lf 3342691) (lf 120409073885339)) (node (lf 12416524425) (lf 1794139) (lf 133051511095326) (lf 12416524425)) (node (lf 63225610002451) (lf 495455339820105802) (lf 138551351017536) (lf 63225610002451))))) (node (node (node (node (lf 1335431) (lf 1089970077883973778) (lf 68727060930637) (lf 868419)) (node (lf 11879456905) (lf 106115557187741) (lf 4722911483303528431672) (lf 11879456905)) (node (lf 120409073901723) (lf 58829979639883) (lf 83572547584016) (lf 120409073901723)) (node (lf 58827831894059) (lf 1794259) (lf 1335350) (lf 58827831894059))) (node (node (lf 92919001325703) (lf 4353710855362368126998) (lf 576522882093252712) (lf 131955757547606)) (node (lf 99516339626131) (lf 4362592311) (lf 70377133736044) (lf 99516339626131)) (node (lf 87421510402190) (lf 1695945) (lf 138548129792016) (lf 87421510402190)) (node (lf 11879686285) (lf 6376087583) (lf 102266258800686) (lf 11879686285))) (node (node (lf 15944059559947) (lf 136901614182553) (lf 134706483716307) (lf 136354877866086)) (node (lf 118208171532423) (lf 106115490054320) (lf 909375) (lf 118208171532423)) (node (lf 1466531) (lf 133605092925651) (lf 138548666662936) (lf 1466531)) (node (lf 96768768688270) (lf 4353927054535982366758) (lf 14630469686) (lf 96768768688270))) (node (node (lf 113810124972175) (lf 12550824091) (lf 1135041812513849524) (lf 113810124972175)) (node (lf 32437673615379) (lf 118210990497927) (lf 3326245) (lf 32437673615379)) (node (lf 783718705347707014) (lf 4353854988144777773078) (lf 10940039198) (lf 783718705347707014)) (node (lf 132504104607919) (lf 132506789404873) (lf 133053390143546) (lf 132504104607919)))) (node (node (node (lf 89070240874630) (lf 12685058227) (lf 7584211051) (lf 117661569302606)) (node (lf 10134659219) (lf 139100906021021) (lf 16712106168) (lf 10134659219)) (node (lf 270233571774644236) (lf 119860593516682) (lf 95667175669776) (lf 270233571774644236)) (node (lf 96218878664843) (lf 14698569883) (lf 14362001443) (lf 96218878664843))) (node (node (lf 900812294652502150) (lf 35737953558581) (lf 16175177961) (lf 126458467762266)) (node (lf 954862087519248530) (lf 4228341807) (lf 2072821) (lf 954862087519248530)) (node (lf 18144022437905) (lf 16174932113) (lf 95667712540696) (lf 18144022437905)) (node (lf 1433647) (lf 63229100089443) (lf 119858445107246) (lf 1433647))) (node (node (lf 94567664820362) (lf 1116994424494424216) (lf 2007157) (lf 16643981418)) (node (lf 963857191877664902) (lf 581699) (lf 8658067569) (lf 963857191877664902)) (node (lf 1417379) (lf 120410953375891) (lf 10469425180) (lf 1417379)) (node (lf 62125695688745) (lf 128108608413863) (lf 16107044918) (lf 62125695688745))) (node (node (lf 113811198697611) (lf 35738222026805) (lf 8121147447) (lf 113811198697611)) (node (lf 87421711769739) (lf 127008023044231) (lf 3293509) (lf 87421711769739)) (node (lf 3825606697) (lf 14430126278) (lf 105563719991326) (lf 3825606697)) (node (lf 132504104607913) (lf 136905372803273) (lf 117660629778496) (lf 132504104607913)))) (node (node (node (lf 10134610055) (lf 16443187381) (lf 7449960551) (lf 131955220676686)) (node (lf 10403111059) (lf 139101174472877) (lf 2072795) (lf 10403111059)) (node (lf 12684861589) (lf 495447641359466566) (lf 113259361976336) (lf 12684861589)) (node (lf 3288703019) (lf 1794205) (lf 1335402) (lf 3288703019))) (node (node (lf 10403029131) (lf 66524279136281) (lf 65428794531891) (lf 136354072559706)) (node (lf 47832447000599) (lf 4228243487) (lf 1056887) (lf 47832447000599)) (node (lf 35736342732825) (lf 1974417) (lf 113259898847256) (lf 35736342732825)) (node (lf 4058562945784431820814) (lf 16242204834) (lf 133052584837166) (lf 4058562945784431820814))) (node (node (lf 43432789811215) (lf 279256166205636634) (lf 112434676557187076642734132) (lf 138554572243056)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 8657969217) (lf 828746454143238280)) (node (lf 1482925) (lf 1089990970819895442) (lf 117658213859356) (lf 1482925)) (node (lf 62126769446929) (lf 1044962122311188646) (lf 105565599039546) (lf 62126769446929))) (node (node (lf 113811198828687) (lf 68723570860085) (lf 7986798679) (lf 113811198828687)) (node (lf 120407060603027) (lf 1646665) (lf 3342675) (lf 120407060603027)) (node (lf 12416589993) (lf 118211594469526) (lf 126454441230366) (lf 12416589993)) (node (lf 1466419) (lf 1117024664621220008) (lf 131954281152576) (lf 1466419)))) (node (node (node (lf 13355901063) (lf 65424767508531) (lf 7449927727) (lf 119861129461846)) (node (lf 14161240211) (lf 9298023808194401632412) (lf 1794235) (lf 14161240211)) (node (lf 87421577519247) (lf 13893198023) (lf 9664544784) (lf 87421577519247)) (node (lf 11879686315) (lf 2072733) (lf 16643981347) (lf 11879686315))) (node (node (lf 11476885643) (lf 136901614280857) (lf 531488535422320690) (lf 16912449637)) (node (lf 87421443301511) (lf 4722659250934311747616) (lf 974959) (lf 87421443301511)) (node (lf 352291) (lf 63228026216531) (lf 10201415704) (lf 352291)) (node (lf 97318524477583) (lf 958565) (lf 12885426230) (lf 97318524477583))) (node (node (lf 87420906365067) (lf 12685107379) (lf 134706483601589) (lf 87420906365067)) (node (lf 1269787) (lf 56630687948871) (lf 3326211) (lf 1269787)) (node (lf 30239724199943) (lf 16443416787) (lf 131951865233436) (lf 30239724199943)) (node (lf 106114751783081) (lf 66528037642343) (lf 119859250413626) (lf 106114751783081))) (node (node (lf 7600842271574581174406) (lf 35738221912093) (lf 66528306077753) (lf 7600842271574581174406)) (node (lf 102815008776339) (lf 1646729) (lf 3309933) (lf 102815008776339)) (node (lf 15637881001) (lf 51683154083914) (lf 136350046027806) (lf 15637881001)) (node (lf 92487031319405306755432466) (lf 495455339819909162) (lf 13825065027) (lf 92487031319405306755432466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16a232fc34d06dd 0x1452330c1d503ae 0x143e330850f03a6 0x198620884130c25) (w 0x198e16782d50785 0x4f609e81410789 0xdba1e2c2f90649 0x1540da466585ba)) (q (w 0x19a60e882c28ccf 0x8cc335c1d70585 0xaa415385a48cdb 0xa9c11a82248cdf) (w 0x19ce0b081b28ce3 0x15ba33ac1d30585 0x16f233bc5bf056a 0x190a33cc2a5054e))) (q (q (w 0x16b233dc40f082e 0x174a33ec5b908da 0x171233fc46d08f6 0x19fe33f862b08de) (w 0x1a06235846f0b95 0x1a042e984790c8d 0x1a0e0c381b48d03 0x1a1628c82e90a39)) (q (w 0xdd2343c2750579 0x834101468985f2 0x1a3613a82be8d17 0x1a3e2f883950bf9) (w 0x562348c3e50865 0x30409246938476 0x1a5e06081208d2b 0x1a6609080c10b89)))) (q (q (q (w 0x3a34dc0770245 0x30406c469d8b22 0x169403b85c28d3f 0x1a8e035800e8d43) (w 0x16ea352c5a50b0e 0xb02351c5a30d46 0xe8c2ba46a7854a 0x1aae156856c8d53)) (q (w 0x177c07b80fb001d 0x164c00740fb8b12 0x3f407a80f90b27 0xe8c31640fb81f6) (w 0x168c00740fd8c72 0x1abe2c5800e8d5b 0x13c2358c589001d 0x13c627382d709c2))) (q (q (w 0xe6c359c32705b5 0x1ade1cd82da8d6b 0x1842349c2410d25 0x187a35cc5af00ee) (w 0x8a235dc3a50752 0xeac30746bd845a 0xea42b946bf8ae2 0x171a35fc6bf075a)) (q (w 0x3a360c5c50746 0x8aa361c101020a 0x11bc2e146c583f6 0x11ec2df46c78c36) (w 0x11ec2b946c98bde 0x161c00746cb8ad6 0x1b3e0c781c68d9b 0xa5c368c1d90595))))) (q (q (q (q (w 0x171411a862a8da7 0x77c0ac46d58bde 0xe4c16d46d78506 0x161c36b85a48db3) (w 0x48a36bc1a50b7a 0x175236dc10300da 0x1b7e2e186dd8d6a 0x168c2dd81d902b1)) (q (w 0x161c14286928dc3 0x1dc0e346e38b7a 0xacc0ec85a68dcb 0x16262c485bd0d26) (w 0x13940ff84dd09d5 0x1b840ef85ba83ff 0x13ae2c8815889bb 0x12642c8c5a302b1))) (q (q (w 0x13722d1c23b0482 0x15fa349c5d50566 0x15c2370c56b08de 0x139a373c57b0826) (w 0x15aa270c14b09c2 0x1ac09144e7854e 0xacc08185a90dd3 0x1bae2eb85bf0d5e)) (q (w 0x3fc376c0bb0241 0x1bae2eb86eb0ddf 0x16f42c386ef001d 0x1bc603686ae8b0f) (w 0x41c08180ff0b25 0x1bd603581268de7 0x16a2378c6f10bd9 0x16fc03b86f78566)))) (q (q (q (w 0xa9c35046f98bda 0x1b3237cc6f90552 0x40c07f86af054e 0x1bf603b81268df7) (w 0x1bfe2fd84690bf1 0x1c062df846f0bf5 0x482381c1e7058d 0xcc435b47058202)) (q (w 0x1c2626685808e0f 0x1c2e2c087070af5 0x1c3626884cd0bf5 0x195a387c33f0701) (w 0x16e2388c61d0656 0x133c266865503ce 0x1c5622c848a8e27 0x1c5e26984d70bf5))) (q (q (w 0x1c6631383e50c45 0x1c6e0b183e907b1 0xa5c38ec1eb0595 0x151c26785408e3f) (w 0xd8c08b80ae8e43 0x15ca391c08f0432 0xe9c30f46a98d52 0x15e21d5c6a90756)) (q (w 0x15e2354c57b081e 0x1592392c5710832 0x179a393c27504e6 0x17e2394c56104e6) (w 0x127c24e85f1067e 0x157414086508e57 0x15fc1d386368e5b 0x1cc615582c28e5f)))))) (q (q (q (q (q (w 0x2ba2c1c583001d 0x1cce04883630222 0x15e22c6c58d001d 0x71a39ac57d075e) (w 0x1ce603787378322 0xdca39dc2b7036d 0xbf41fa473d8692 0x104432543f58866)) (q (w 0x106c2da473f882e 0x103c2d947418c96 0x10aa3a0c741082a 0x1d0e20284c50976) (w 0x9623a2c281057d 0x1d2613d8747830e 0x93612881550499 0x9460a98157049d))) (q (q (w 0x5fc3a5c40d0865 0x1d3e1ef84268e9b 0x1d460a981570495 0x1d4e2e381610c5d) (w 0x129a3aac33b0875 0x7ec21e4757880a 0x1d6e10982a08eb3 0x1d7606380c5001d)) (q (w 0x6e23afc27b0959 0x1d8626484c5030e 0x4271850509b1 0x6140c487638296) (w 0x6261ee8484830b 0x17d23b2c4510afd 0x16023b3c64f046a 0x9ec25547658eca)))) (q (q (q (w 0x136c26c80008ed3 0x136e22884aa89b3 0x8a23b5c4050959 0x67c0ca476d846e) (w 0x1dc60e682c08edf 0x1a3626484bb0d19 0x15123b9c15b0451 0x16e23bac233046a)) (q (w 0x1d623bbc5e9030e 0x5841144779875e 0x1df611b84868ef7 0x492194c32905b5) (w 0x8d4161477f80e6 0x1e0e0ea842c8f03 0x8923c2c273057d 0x8d42b7478783f6))) (q (q (w 0x1e2e02981b48f13 0x89a3c6c161036d 0x71a3c7c2370166 0x71a3c8c1a1034a) (w 0x1e560b4879382e2 0x18723cbc4c50801 0xe4c359479988a2 0x1cc03b85828f37)) (q (w 0x1e7e1ee84888f3b 0x1e8626484bb0cd5 0x1e8e2da81d10a41 0x1e8a3d2c1af03a6) (w 0x1e6c2f647a38a1e 0x17bc1d185f10752 0x1ea611b85fa8f4f 0x1eae039801d024d))))) (q (q (q (q (w 0xdd23d6c0b10455 0x101421547af85c2 0x1ece17483248f63 0x154a3dac6b30bd9) (w 0x2c436247b784f6 0x126c1b985d70bf2 0x56c26484c1093e 0x1eee2df87b98f4e)) (q (w 0x1e9a3dec3df0909 0xfc3c947bf86e6 0x48c0b581690f83 0x1d74378836f05d2) (w 0x1e9c2c587bf018a 0x1eec2f883a70ade 0x841b847bb8626 0x1eee3d387bb003a))) (q (q (w 0x17b41d287b90be1 0x16a23dcc5bf0f76 0x6c357876100d6 0x56c093837500a6) (w 0xeb42b787ad0f4e 0xd3c0ad84c90982 0x175c0fd85f5071e 0xd342fc85bf093e)) (q (w 0xe3e3da87a70f72 0xe3c2f883a50f69 0x17b403986f0871f 0x5a43e081268de3) (w 0xba41b686af02d6 0x15bc37883250042 0x17c41d283a70bda 0x162c1c783450692)))) (q (q (q (w 0xc7c1b6c7b90f4e 0x843618126863f 0x1e540b5438f8b16 0x114424585fa8d87) (w 0x1b142eb4761889e 0x2c424d849f0bf2 0xe942b785f1071e 0x130418f85ed075a)) (q (w 0xc7e2df815b0992 0xf4007834f06e5 0x15bc2f8875d0042 0xf42f683ad074a) (w 0x1e9c2c5831f0646 0xd3c1b7431f86da 0xf4a191c31f0f4e 0xddc0ba8351076e))) (q (q (w 0x15bc03b875d02ce 0x17c41d283a70bda 0xf4007831f0646 0xe3e3d3858b06da) (w 0xc3c1d380770add 0x1e9c3dc834f0be2 0x5ac1b6803d001e 0x17c2187c58b071e)) (q (w 0x40409343238646 0x1ed41a48370869f 0x1d741a785f1074a 0x3c187831f0f4e) (w 0xe9c191434f8b16 0x162c007834f0ade 0x17c41c6836e8647 0x1e9c1b6831f074a))))))) (q (q (q (q (q (q (w 0xd3c19385ec869f 0xe3e0ab81f4871b 0x59c24781c70492 0xedc1e9817507ee) (w 0xdbc060834706be 0xe9c2b786c3024e 0x1ed4195832d0be2 0x1e9c2c58313061a)) (q (w 0x104021830f063e 0x17b41b68323071a 0xdd43d3430f869e 0xc3c00e831f0647) (w 0x1324260876c861f 0xd3e1ae82da863f 0x85c233436d8d12 0x4821c6c48b0922))) (q (q (w 0x1640da46c3813a 0x1db619081248d8b 0xe941d385ed0ade 0xbe416d83930be2) (w 0x7ec21f43238646 0x17d43bc85d6887f 0x17e43b084c1093e 0x17cc24d837d0d1e)) (q (w 0xe1c1b782fb05ca 0x1d861c982db0b7e 0x129c1ee844f0915 0x1de626284bb0852) (w 0xfca18fc161063d 0x1e56245848f02fe 0xf6c2f9831f0bf6 0x10c0e583b70b52)))) (q (q (q (w 0xc8c058830f0b16 0xd7c192832b064e 0x162c3ae836f068e 0x14d42df80c50de2) (w 0xc8c1d3856f0182 0x17c41d285ed0f6a 0x12ec21647ad8ec2 0x10143bc47b9898a)) (q (w 0xf7424584610bfa 0x5ec24847798f72 0x63c0fa81770f77 0x1de23dfc1c90396) (w 0x17dc18787bf0a1e 0x1efe0e6842c8ef3 0xf7c18f85a90392 0x131425d87790bf6))) (q (q (w 0x1bc419180b1061e 0x1ed429a83a70ade 0x17b419585f7065a 0xba42f985f5074a) (w 0x31406085bf0f5a 0xe9c2f6856f0eba 0x162c3b085f1074a 0x1014213430f8646)) (q (w 0xc3e18787a68647 0x3a2c5c0770649 0x84c165452d8a5a 0x55c0f9875d859a) (w 0x83c164476182aa 0x18da3bcc68b0406 0xdca3d3c61b074a 0x53400747ad86ba))))) (q (q (q (q (w 0x164c1d2858c829b 0xb240bb824e8f6b 0xcc416d47c18596 0x1f1602f81228f87) (w 0x1f1e2e383a50b85 0x1f2629b83a50a75 0x1aec30883a30c1d 0x1f3604b81248f97)) (q (w 0x13c40a547cf8246 0xb340d282c889e3 0x1d1e3a386248fa3 0x1f4e30a83a90c49) (w 0x1f562d583a90b59 0x1f5e31383a90c2d 0x1f662ee83a30bbd 0x1f6e30f80e50aad))) (q (q (w 0x1f762d683a30b5d 0x1f7e29c83a30a75 0x18ca3f0c4bb0ed5 0x1a9a3f1c6270746) (w 0x5fc24747e584e6 0x7fc0a547e78916 0x1fa60f281c683ff 0xf623f5c4690995)) (q (w 0x9623f6c2fd05f2 0x13443a247ef81c2 0x1fc626a82be8e8b 0xff23f9c1ef0865) (w 0xe0a1fec40f080a 0x38c1c147f581d6 0xc1c20047f7860e 0x141c09585288803)))) (q (q (q (w 0x1fee17483768ff3 0x132a3c9c7930395 0x7b416647fd8842 0x20061ee83c28fff) (w 0x1692401c2df06d1 0x10bc2454805856a 0x201e16f8316885f 0x202613d80e504ad)) (q (w 0xdca405c39d0a9a 0x1212406c36f003e 0xdec3be480f845a 0x2034179836e9023) (w 0x205607583809027 0x205e2d381070ad1 0xf4c1ea802105e1 0x206e17683da9033))) (q (q (w 0x205a40ec3e50915 0x16ea40bc2ad056a 0x5d41f9481f892a 0x200424848218922) (w 0xb5e27782d69047 0xe0a277c0570631 0x20142b4482581ca 0x201615685a68ad3)) (q (w 0xb1a3eac8130fa9 0xba41b7482784da 0x20ae26784ca9053 0xb0a416c2dd0635) (w 0x5241da482f8466 0x59e0a18166876b 0xeda0b5c14302d5 0x51c10343b78292)))))) (q (q (q (q (q (w 0x6560a28194840f 0x5a20c9c1450325 0x51c10241698286 0x80e0a38202840b) (w 0x1c32345c1470d15 0xae43d147138e26 0x1e76036879c8f47 0x205a3b7c1450edd)) (q (w 0x4fc0c548178566 0xb46168830a8317 0x102a185c3bf08ad 0xb4c1a1440b877a) (w 0xd0e0a083b285a7 0x1cf20a0c1410761 0xa9434343b1817a 0x115e0a387788767))) (q (q (w 0x8aa343c6eb0ced 0xad43c746eb855a 0x61609f81848ef3 0x1fba3c7c2b5044d) (w 0x11ec26547ef8562 0x626f80009063 0x52a26fc4e30295 0x141427d414b89ca)) (q (w 0x52e280814a89c7 0x13a216bc4f905ad 0x13b400044e589da 0x50e0a1800e8003) (w 0x3a0a8c151001d 0x51400741498292 0x51e0a3800e828b 0x3a0a7c14f001d)))) (q (q (q (w 0x165400744e98ace 0x13e62ce800e89db 0x3a27dc599001d 0x168400745018a96) (w 0x152e2cb800e8a0b 0x562007c50d001d 0x2c0ac4007800e 0x3600681588017)) (q (w 0x5020acc2d50685 0xee40ac414185aa 0x5061dc814082b3 0x19c216ac4d10765) (w 0xabc3a4434388de 0xee61d387f48767 0x201a286c3a30e1d 0x16ac2b3c417060e))) (q (q (w 0xab42d245958656 0x165c0fb880a8b2f 0x16ec22685af05b6 0xed424e85a7092a) (w 0xb6c1ae82db06c2 0x165c2d345998936 0x2c00381468b2f 0x1686183837e8b3b)) (q (w 0x9d435346718b56 0x1e3e05c878e8e93 0x16aa403c4190995 0xff42da480b9052) (w 0xd1c3ee43fd8b66 0x20942a6434b8696 0x20ce18385a7073a 0x207241ac8070b65))))) (q (q (q (q (w 0x20cc2d5483788b6 0x16bc24e82db0b66 0x1dac2da48338936 0x16ec19585b304f6) (w 0xb6c419839d0a9a 0x20ce24e85a7092a 0x202e3ee83a51015 0x126c2d788330696)) (q (w 0x20d21a5c2db0b32 0x427b467d8cfa 0x3400385828003 0x1408644f78016) (w 0x20e6202875e9067 0x16e2413c22d104d 0x133c26685b5106e 0xd2c2cc82db103e))) (q (q (w 0x10ee1d7843a8697 0x16660e6826d0595 0x165240fc0c50289 0x165619585ab074a) (w 0x16ba41dc7570b65 0x10e41c0480b9016 0x8f412184f6907b 0x114441d85b4907f)) (q (w 0x16ec1a585b70b72 0x16ca420c2db0736 0x1144234833f0876 0x16c41a585b70b72) (w 0x16b419588128877 0xe4c2d7835d0876 0x210416d839b0b76 0xcfc19586708877)))) (q (q (q (w 0x16cc1a585b70b5a 0x210416d83930b5e 0xc5e18383168ce3 0xb742d988438832) (w 0x19c4414836f0b56 0xe4c2d7835d0876 0xcac3ea443b85b6 0xd74420843b1016)) (q (w 0xe0221dc2db0726 0x1d04191467181ca 0x1f562dd85b50b66 0x20742d885950b65) (w 0x16bc1cd85ad0faa 0x10ec24583dd0726 0x20222cac2db06c2 0x39413d84ab107a))) (q (q (w 0x101420984268fab 0x1e5441485ab0b66 0x202e24583dd0b6a 0xf0a21cc4390955) (w 0x11c42d983af082e 0xb74405881d0b62 0x16ec1ae859506de 0xf741a585b70736)) (q (w 0xb6c1b0843b0916 0x10ee2d182c88787 0x13fa2cac0190285 0x49216bc40b05ae) (w 0x1014254440b80c6 0x102420384f089ff 0x11fc3df82cc880f 0x6940f94409845a)))))))) (q (q (q (q (q (q (q (w 0x122223fc2cd0592 0xb2a204c4830812 0x2062241c1eb050a 0x113c247448987ca) (w 0x168e14087e089e3 0x16ca3dfc0e30701 0x11a441a47e18b42 0xdca405c5b70b72)) (q (w 0x26c1ab483d8182 0xf4a420c37506de 0xf4a1f3c2e507ce 0x3041ba484585ca) (w 0x21262288756908f 0x212e1ed82fb07a9 0xb6a426c2ef06e9 0x1c8c06e484f85ce))) (q (q (w 0x2102391c2c901b6 0x2102428c2d905f2 0x16ba429c2d905ca 0xdbc19d834d0fc2) (w 0x19f4405834b05f2 0x37404780ae8677 0xc1c18c434d81b6 0xe661cc82da8cfb)) (q (w 0x132a3f0c0c71099 0x21362d8880b88e2 0xf541e9802102cd 0x215e1f583d290ab) (w 0xb32422c3eb1089 0xd841c64859848a 0x21761f2881d10b7 0x217e16c83ef0719)))) (q (q (q (w 0x1242430c3eb0719 0xbf41c64863848a 0x202c2db486585b2 0xf0c43085b1083a) (w 0x125c19d85af0726 0x86c233480b8b5e 0x21a616c83c290cf 0x21ae1f9815508cd)) (q (w 0x21a419d88610785 0xebc3e183fc8787 0x16dc2dd83c30b62 0x21a440585b3060e) (w 0xff61f586b68787 0x16b42d8c8530d6d 0xdf42db883508e6 0x106442683c31016))) (q (q (w 0xd2a1e1c5b70b66 0xb1a405c3c305fa 0x20ec2dd4835850a 0xcec405848b089e) (w 0xcec3e185b48677 0xcee1e1849510d2 0xf4a1e1c0670245 0x1194247480b85d2)) (q (w 0xb6417088409077 0x10ee144843a909b 0x48a430c35106e5 0x80a436c3250082) (w 0xf944054203841e 0xbb6176832490df 0xba41ba809b1051 0x27c04b87fa90e3))))) (q (q (q (q (w 0x215e171885690e7 0xbb21b3c33f06cd 0x11443be48758622 0x16ac43486b28efb) (w 0x10d442f433b8676 0x118e231848e90d3 0x143243bc36105b5 0x16b42d3887981ca)) (q (w 0xb3441f8813050a 0xe741ae854d0596 0x16a42d7843107ca 0x13342dc87c309a2) (w 0x16d4198834b0b6e 0x153619d85bb099e 0x16e443dc3610915 0x1f0c2a6833b099a))) (q (q (w 0xcec2dd84cf0b6a 0x21f6257848a8a9b 0xbf419d84d30b72 0x1c1c2a685b50d6e) (w 0x2c4113454d8a9a 0x133c19585b490ff 0x220619d854d0b76 0x2202441c1fb0dd5)) (q (w 0xf4a2a6c54d0d6a 0x126c1c6488187ca 0x221e1c987c2910b 0x16ec2a684cf0b6a) (w 0xcee2a684970676 0x123c164836110cd 0x222625e84da8a9b 0x114e22a8453080d)))) (q (q (q (w 0x12aa445c3dd0859 0xa1441f44f189e2 0x26c0a1488d8b2e 0x10642e1488f803a) (w 0x3b436648918b9a 0x8e611c85d29127 0x72244ac03f0289 0xbac1ba489783ca)) (q (w 0xf841f1840685d7 0xf8e20787b087c3 0x71a203c0ef1125 0x82c25547718ee2) (w 0xb6a105c27d057e 0x2c366427d873a 0xd443fd47b1801a 0x1ec600387b09127))) (q (q (w 0x1b3244cc1dd038d 0xdde1bb80c7018a 0x173244dc06f0649 0x72a44ec5cf081e) (w 0x72a44fc79302d2 0x712450c1c90ede 0x58c1ea48a3832a 0x229e0788122914b)) (q (w 0x22a608180ff0d99 0xb22455c2410599 0x22be14888ad8476 0x22c614a82910f61) (w 0x121a459c17502d1 0x58c0e244878986 0xa1414187b0916b 0xd9e2398366916f)))))) (q (q (q (q (q (w 0xc6245cc0e50765 0x1a841838419074a 0xe0a45dc5cd00a6 0x22fe2e188bd860e) (w 0x230611d82410f61 0x122a461c15b036d 0x21ac3ca485b90b6 0x223c1ba438d871a)) (q (w 0xedc1ed486b86de 0x26400b8146911f 0x54c0ee83f4918b 0x222e44583d8918f) (w 0x51a464c233044d 0x54c0ca48cb8132 0xfc450889f02d2 0xc442c548cd913e))) (q (q (w 0xf261d783c8919f 0x23460e5803f1141 0x2322382c0c50e09 0x1d22464c4c10992) (w 0x56c11548d383ae 0x5140a181ca91ab 0xbae06382ea91af 0x21b246cc1a30865)) (q (w 0x5d40b3486d80da 0x1f9246dc3d307b6 0x4ec3d047e58272 0x130426482288f43) (w 0xbb603982ec91bb 0x14b246fc0c50241 0xf6a470c539018a 0x41409148e385d2)))) (q (q (q (w 0xb9617282da91cb 0x236a473c15b0fd9 0x75428948e985d2 0x10a61ee842891d7) (w 0x219a476c2e906e9 0x6c1ed48ef8966 0x2406648f18032 0xf941ea48f38006)) (q (w 0x23de1ce86b291eb 0x23e605d80bf0b25 0x49247dc0ab0d65 0x114431c48fd803a) (w 0xcb43e548ff8c6a 0x240e18883249203 0x1ad431c87430c61 0xe8c19587e303aa))) (q (q (w 0xe8c480851b0f96 0x6b60d6800a8e87 0x48a480c8f30249 0x1134250490581de) (w 0x56c1e886eb03ee 0x72c3ec836106ba 0xfc08186c105ea 0x1ad447c80bf10da)) (q (w 0x48c09280b10982 0x1d0c3ee86bb0d72 0xc9c1d186b30756 0x7c46742f58f96) (w 0x25c17a89010b26 0x1ae43ee81250246 0xe8c35d83ab0e86 0x13243a242f58f96))))) (q (q (q (q (w 0x9a40e546b98466 0x11c02487628d77 0x16402e850a808f 0x15c402a85168093) (w 0x1bdc2df40498092 0xacc2b546c18cde 0x3c409046f7856e 0x15ec070855e8e87)) (q (w 0x135c32b47458bca 0x1f6626784268ec7 0x1f76005800709f1 0x23e60ef81d9000d) (w 0xac437186d11181 0x5140e24901856a 0x1c0a1800b000e 0x90411d89078016))) (q (q (w 0x2c00386b09213 0xacc48484f69217 0x8ec12087b1001a 0x243615686b09213) (w 0x48c05f806b0d4a 0x492487c1af0242 0x1b32488c0bf00e2 0xab42e3490d921a)) (q (w 0x41448649138bbe 0x15aa487c90f1222 0x40437646ab8d56 0x2404355890f122b) (w 0x20161598804921f 0x201437182af0b49 0x24662648382922f 0x246448dc3070b99)))) (q (q (q (w 0x1b8c2a786a101ca 0x6840e381af052a 0x1b8e1658285122e 0x178a48ec3071231) (w 0x48406f8919060e 0x243415680bb0bb6 0x71c03b806b0dc6 0x243c35589131222)) (q (w 0xa140d089171202 0x3448346e38596 0x1b8e37189089203 0x71c0e280390b29) (w 0xa1415984f68b2b 0xac42de4907916e 0x344854909856a 0x23040ec85a4921f))) (q (q (w 0x9aa48bc2ad055e 0x48c0de806b028e 0x163248cc6ef1222 0x235c2a58077123a) (w 0x244408180df0de6 0x13a248cc6ef1232 0x246447c800b001a 0x8ec0ec87b1056a)) (q (w 0x245c2c482c50482 0x1bdc2b449198dc6 0x9ac24e82068ad3 0x1e7448e85aa8def) (w 0x160c05f81250b66 0x37c08381030b5e 0x67c37785690dee 0x17423cec56909ee))))))) (q (q (q (q (q (q (w 0x127434985cd1092 0x120c2e784bd0932 0x1e7415988c10ba6 0xb1448b85891232) (w 0x904122823b0dc6 0x1b8e48486aa8b13 0x139e33b82ab09cd 0x19de1c4835d06ad)) (q (w 0x1e76003800b09d1 0x1e723dec7bd0aed 0xa043b5479d801a 0x246600686ae922f) (w 0x24760c68191000e 0x2466003800b1231 0x175a48fc1dd0b29 0x12f41f149218932))) (q (q (w 0x24962c484e69247 0x712493c0710d5d 0x5dc14d892984c6 0x84c360824b0ea2) (w 0x92a14dc4a30b12 0x84c2c4829b02e6 0x1d4603887908537 0x6943a881690389)) (q (w 0x91c36089190342 0x24942c482130536 0x77449185f68537 0x246448e81c5039a) (w 0x16fc15685d70d82 0x1c437781448ea3 0x24940e281c90322 0x16fc15685d70d82)))) (q (q (q (w 0x49a48cc58902ee 0x175a48ec0bb01fe 0x1b042df82ad0d76 0x54405f81270b12) (w 0x24643a881cb0322 0x16fc15685d7124a 0x542495c5890d82 0x24ac496c06b00e2)) (q (w 0x249448c87510d82 0xebc200492b8b12 0x49c2fc85f10df2 0x9ac0c1849d093e) (w 0x83449580bb01fe 0xab42eb89190ea2 0x17cc49284c70b7e 0x249a14dc29b0b12))) (q (q (w 0x1c40a2440180d6 0x7740e281c9031e 0x246624e85d68ea3 0x2494360891102d1) (w 0xa6e14d81730b12 0x16fc0b282ad0d0d 0xa6e2c4829b0d82 0x1a1a178c84b05e1)) (q (w 0x162449286c100e2 0x249e15685be8d0f 0x175a343c5890d0e 0x1abc0e582ad0322) (w 0x2fc05d86c10b7e 0x162414d8687024a 0x484492429b924a 0x162414d85f48d0f))))) (q (q (q (q (w 0x5dc0b981c48537 0x24be16e83da9257 0x24c626484c70639 0x24821aac35d06a9) (w 0xa6c2fe85bf055a 0x1a94091429b8b12 0x249434380bf0176 0x162614d82a70552)) (q (w 0x16f445489110cdd 0xa9c2c48925054a 0x5cc0e1429b8536 0x131c18d458982ee) (w 0x13241c0466f8992 0x19e449385d68d0f 0x1c4035890c9243 0x1ec2499c125124f))) (q (q (w 0x24ca485c90b055a 0x70c0c7890d018e 0x90c493890b03b2 0xb2a0e1c921047a) (w 0x24840ec89338342 0x70c00681d9038a 0x70e490823d0486 0x48449ac09f06e5)) (q (w 0x24e64938937818a 0x242c48681d90d9d 0x24e409280c5003a 0x248411e82430386) (w 0x165c15785bc8387 0x70e0e186cf900a 0xb6442984950741 0x72c0b487b30672)))) (q (q (q (w 0x16240e381e703ca 0x243401f81050082 0x48c06280c7080e 0xabc2d28921024a) (w 0x20b41bb4407855a 0x1ac02984c9098e 0x314090809f0d42 0x169420380710d4a)) (q (w 0x5a21bbc2ad055e 0x71c0e2807102e6 0x7341f185e2880f 0x162625e82130596) (w 0xa84493811311bd 0x77c0b982cb0392 0x9442c4882d849e 0x16f440281c30536))) (q (q (w 0x16261bb85eb1242 0x20b2486c0ed11bd 0x201414d81c304a2 0x70e49083770b7a) (w 0xb2c0f385890bc9 0x16f440281c30426 0x1ada0e1c3771242 0x16261ca837790a2)) (q (w 0x6520e1c1c3092a 0x3fc46f4805807e 0x194035800e905b 0xa9c2e648df80e2) (w 0x90c00349398bea 0xa9c352493b847a 0x24f60d780710802 0x49409180c70df5)))))) (q (q (q (q (q (w 0xb2a37dc82d127a 0x1bec49fc1bd04c6 0x250413481229283 0x40c46b49418386) (w 0x20b40928123018e 0x50c0e249438386 0x79c49184fa928b 0x1ab42a58945039a)) (q (w 0x1ac03889410932 0x1bec0e1882d1286 0x83437b46fb8386 0xd2416d494184d6) (w 0x250e37d86c08693 0x8f43d882b3107d 0x6c1ba483f8486 0x160a4a2c0c7024a))) (q (q (w 0x40c4a288a90566 0x20b4165819f0dee 0x1bec41f8285047a 0x171a4a1c9430386) (w 0x1b324a3c5af0566 0x18622c1c5830566 0x114429147998f32 0x12640e149498a4e)) (q (w 0x16e444485b69297 0x22242e8494d8b76 0x253415985d30baa 0x250c4a5826d1113) (w 0x250e37d81c3093a 0x25024a5c20d04d5 0x40c091803b1286 0x1bec41689450b06)))) (q (q (q (w 0x64c13545838386 0x1df24a0c20d02ae 0x1df61bd84c3097a 0x16d62e782b30b69) (w 0x250e2e282b30b59 0x253e2e8833f0d0d 0x16e42dd877d0b6d 0x12744a782b30a5e)) (q (w 0x37c08389470932 0x250c360823d1282 0x1df62c1829b11e6 0x9aa4a0c0df0d0d) (w 0x2504462c123118a 0x5dc19f84f7033e 0x1b0424e82cb0b6e 0x1df42c188f31286))) (q (q (w 0x127c4a344f78536 0x1c3c2e844f789ee 0x251c46280df093a 0x5dc3d8819f093e) (w 0x1df427b82b30596 0x23cc4a186c10992 0x1bda27bc5830536 0x24c2387c26b0132)) (q (w 0xf6c18385cb05be 0x170c24e83b70b9a 0x1dfc02980190036 0x160c4a184f7024a) (w 0x15a408385c71152 0xd04023810e8efb 0x16142e081350d0e 0x222008c0110b92))))) (q (q (q (q (w 0x44288806300a2 0x174c1bd848708aa 0x175449d816d02fa 0xb141448285116e) (w 0x153c2e3877d04da 0x40c45480f1020e 0x8b436084bd01be 0x14c42b485831286)) (q (w 0x127444440118536 0xa1441f828904da 0x1b04008812109ee 0xcfc4a040118ad2) (w 0x250c159849d0b6e 0x205c4a385690b06 0x12744a640478022 0x13dc136888d0512))) (q (q (w 0xacc2b486c10242 0x241a008c0470022 0x1732023c6c10506 0x7bc2da83419246) (w 0xa0c1448693008e 0x1b0400882cd039a 0xacc49185b288ab 0x1a4c0f785b508aa)) (q (w 0xa2400882cd039a 0xb2402386c10506 0x36a008c0110d82 0xb22013c0bf004e) (w 0x22f429b40478506 0x14ec00f88cf0a7e 0x244409280df020e 0x1c400184c90246)))) (q (q (q (w 0x1b5c16644558022 0x14c449284878592 0x440d7825309ef 0x23e22d9c45509ce) (w 0x14ac49282cd008e 0x115427385b3056a 0xb3427344558022 0x11c3ce45b3924a)) (q (w 0x16cc0ef81d90b6b 0x139c008852b124a 0x16cc15a84f68b67 0x440d7825309ce) (w 0x161e035858689ef 0x442c388a90245 0x13dc22a853104a6 0x16ce08181228b0f))) (q (q (w 0x24742e4c01111ae 0x1a8c491854a8d0f 0x79c27d82c90512 0xb3403581af039a) (w 0x4414d893d0d27 0x9aa343c6870dde 0x77c00682830402 0x24aa0dec1bd03b2)) (q (w 0xa1400686c184c6 0x6f416682cb0426 0x44035852d01fe 0x161c15386870a6a) (w 0x48a2c3c45509ee 0x16cc29646d781fe 0x161c22a84f70d0e 0x115627b85870dae))))))))) (q (q (q (q (q (q (q (q (w 0x13de3ce82b50f61 0x48a027c04f0231 0x1bec3494587927a 0x440388121019a) (w 0x161c091845501a2 0x233c45f45878022 0x24e400f81030992 0x37c08385c7024a)) (q (w 0x1752083c0111152 0x7435d45b38932 0x1abc0088687824a 0x4449e8107054e) (w 0x1a1a083c5870206 0x40c008854b00e2 0x1a1c2c346938b0e 0x1722343c01100e2))) (q (q (w 0x17262c38687023e 0x49449184990d45 0x6bc0e681e709f6 0x1a1c34981070022) (w 0x17262e485870206 0xa14141892b1201 0x172416682cb04c2 0x41e0088587020e)) (q (w 0xa0c16681730019 0x171c15385f084c3 0x17f415385d48b0f 0x1a1e36b81068b93) (w 0x1682349c8bb0b8d 0xa9c2f785f10e56 0x20b40d784c90d26 0x127c00886870df2)))) (q (q (q (w 0xe82349c1071272 0x9840e246a385b2 0x244628285037a 0x48434980110d0e) (w 0x1a4c49f810701fe 0x15ea083c0110d0e 0xb320dec5cf056a 0x10142bc42618486)) (q (w 0x6f40e683408d0f 0x41c00884e703ce 0xa0c16582b50b66 0x22da1a0c10709ce) (w 0x139c00882cb0d82 0x94c24382b5020e 0x41c2738011035e 0x77c27b4487856a))) (q (q (w 0x441a0848703b2 0x15e21a0c10709ce 0x6f424c85811246 0x73400884e703ce) (w 0x3220dec1070682 0x722243c373101a 0x1b043ce44f782ca 0xb2c16682850506)) (q (w 0x41c2738341037a 0xedc1ea40118022 0xccc16d4107893a 0x5c00e81c8837b) (w 0x119c16c882089cf 0x105421645b3891e 0x72401d81948d27 0x5cc0a9892b0daf))))) (q (q (q (q (w 0xe943f546f982ee 0x1cae23a856a8df7 0xe823bec3e50aed 0x159c2bc481786c2) (w 0x141794821874a 0xc8a179c3571082 0xfb41ea4323899e 0xa740ab829e907f)) (q (w 0x17a41bd8532853b 0x174c1bd8530853f 0x12cc25585d49113 0x1ec40ec82cb04da) (w 0x122c121823d089e 0x223625e82fd0922 0x22ee03b80650671 0x684203879107ca))) (q (q (w 0x8f43d881d90596 0xd843f3848b091e 0x1b8c203c88d05b6 0xabc2d282a50b7e) (w 0xfda446c2ad04a6 0x249c09148bf85fa 0x1a8c1b780c50712 0xe2637182f90d12)) (q (w 0x48c44f80c51129 0xbac03b83731052 0xe2416d833906ba 0x79445887b10526) (w 0xb340ef81e7034a 0x22242e281c30592 0x16fc2d286e3111a 0xab415782a504a6)))) (q (q (q (w 0xe260d583f48387 0x123c24882fd10ed 0x2226183865090ef 0x22560ec8297058d) (w 0xb2462c03b0389 0x77c0f2890785fe 0x244449082cd0e46 0xabc12985a50536)) (q (w 0x1aaa0e1c1c3055a 0x70e12981c30562 0xac614a82910f39 0x1e72355c8c50391) (w 0x1df2462c1ef03d6 0x1df62b586e108f2 0x247619583370091 0x2496121823d0f39))) (q (q (w 0x24ae0bd81750391 0x1d2a498c0c511ad 0x91416443f187e2 0x2c006854a9273) (w 0x24ee121823d1276 0x24f61b782fb0921 0x17ba49fc1631201 0x13ca4a0c5c5054e)) (q (w 0x7ac3d844e589ca 0x7b43d844f383de 0x19fc265494783d2 0x9ec0708256929b) (w 0x254620d84ca929f 0x1b32341c41b0d05 0xbd24a9c0bb017e 0xd8447742f586ca)))))) (q (q (q (q (q (w 0xd061a0890891df 0x1d2233bc09f0ced 0x133c1f1474989a2 0x1676006859c9213) (w 0x1daa26dc4cd09b5 0xe8c1b3476b899e 0x255605f840a86cf 0x242a493c9270dc5)) (q (w 0xe943fb490b801a 0x159e1d285668fef 0x234a3dfc3a70f7d 0x11ec40848d389ae) (w 0xfc60a983f09023 0x13ba4abc4cd0fd5 0x134425544ef875a 0x256e267842c92b3))) (q (q (w 0xdfa4aec3a30709 0xeec1f043a38746 0x82e268820a8777 0x20ba1f0c3bd08a5) (w 0xa942654453854e 0x20be26b8916854b 0xc8a37dc4190df5 0x105c1e44323881e)) (q (w 0x19d615486748793 0x1fa204c4d30811 0x33a03ec07d0006 0x212203fc0cb000a) (w 0x125c44240cb89a6 0x21261d28806819f 0xa92277c41309dd 0x11c41e442a589a2)))) (q (q (q (w 0x19d626b86748793 0xe2e020838b0621 0x2402442c28112b1 0x94410989178df2) (w 0x79c16682cb0536 0xab415785a51242 0x136c2ea495f88fa 0x6fc44549618526)) (q (w 0x222e26384bd039a 0x77c13689610019 0x160c16682c903b2 0x944109893e92c7) (w 0xb3416583d90536 0x173c204888b07ba 0xb7416f85cb12be 0x174c4b185c50cde))) (q (q (w 0x70c26384c3111a 0x249c35080531242 0xabc2d282530dc6 0x10142ea41c3855a) (w 0x173c21584950b9a 0x131c25e81cd03ce 0x19be3b585d48813 0x9b424a86a18b9a)) (q (w 0x1be4203824e9117 0xb34165829b0426 0x16940e185d10812 0x248437182ad055e) (w 0x1e4440241c384a6 0x101e0f382cb038e 0x24240e6888b0595 0x173c24a85cd0baa))))) (q (q (q (q (w 0xab415785a5080e 0x94c37189210246 0x9b44b044078386 0xa6c00e80cc8813) (w 0xb342c182cd0392 0x48c04b81e7100b 0x25c402488b824a 0x1b8c49081250246)) (q (w 0x123420485d2900b 0x10261ee82c90436 0x3340b2801f07b1 0x174c1ef85cb0b06) (w 0xf74204829b047a 0x7640ef842d1216 0x222c2e78805039a 0x48c04b84070ba2))) (q (q (w 0x169426384bd024a 0x248437182ad055e 0x13a0e1c1c304a6 0x2414880a701da) (w 0xab60018832809f 0x1dba157c251058d 0x22ca203c1cb0086 0x136a204c021079e)) (q (w 0xfc2ca44c784f6 0xf5442583f68edf 0x13242618802900b 0x20ce03589049007) (w 0x492445c33f12b9 0x3446b488d80ca 0x77c47c800b124f 0x3428248f983b2)))) (q (q (q (w 0xf6a49fc0070016 0x86c16442f185e2 0xed4226495d891a 0x18a4228862c92bf) (w 0x258e494870292c3 0x15b24b2c30707fd 0xd061a081c30022 0x259e14282831201)) (q (w 0x522214c4290919 0x25a6003800b001a 0x20d24b5c00d0285 0xd7c233483583b2) (w 0x195c228865288cf 0x90c0ef82c692db 0xe361b0838c92df 0x1daa343c6870af5))) (q (q (w 0xe4274497184da 0x25d624e856c92e7 0x25ca4bbc4990b01 0x7542854973802e) (w 0x25ee26d857e92f3 0x12aa4bec2df0ae1 0xfb4248497f87c2 0x5e439149818486)) (q (w 0x20a43ef4179859a 0x1f7e359879b06ba 0x50a4c1c26d09b5 0x48c3e7801d007e) (w 0x1dc0e381c9024a 0x1ee40e681d50a5e 0xe9c2a2852b07be 0xd84283853b0f2a))))))) (q (q (q (q (q (q (w 0x1acc196879b0a82 0x1f7c29e83270656 0xe1c1b785388f73 0x1f241c982db05f2) (w 0x1ee63dc85370752 0x1f7e1b280c711c1 0x1c005800d0a59 0x2c003854a91c3)) (q (w 0x1c0a24985801a 0x1c2c64987801a 0x9624c4c00d0016 0x106c32042598386) (w 0x165c19d498b883e 0x263607085588b2f 0x21524c7c1c30d05 0xacc2de499187ca))) (q (q (w 0x3ac4c649938386 0x21f41f786b6931b 0x265618383b887df 0x265e0ad81830389) (w 0x18621a7c34f1019 0x11e4322499980b2 0x2e405985389337 0x58423c83c6933b)) (q (w 0x7ec23a8226878f 0x1e1e0e18786933f 0x268607280eb0a91 0x268e1d283a70ae1) (w 0x15c1d684190635 0x14c405a85c4934b 0x2c00740b5933a 0x3400384ec934f)))) (q (q (q (w 0x5843c349a98016 0x1f7600687dc9357 0xc724d6c2f90cbd 0x2e4114431d875a) (w 0x26c60e18256935f 0xafa4d9c0170241 0x1cea4dac2330262 0x10fa39dc42100ba)) (q (w 0x11ec314443f867e 0x20c01649b788ea 0x24406c808385fe 0x24605d81250242) (w 0x6b601d80350359 0x143e3d2850f0bed 0x1a0c2e681610c81 0x12bc40b4683836e))) (q (q (w 0x108420d86148f4b 0x135c26a8654902f 0x26ee0f282ca9373 0x26f60e180110bb5) (w 0xc6a4dfc1e90595 0x267a4e0c2df083a 0x270e0e185c5016a 0x189c16d82f712fd)) (q (w 0x163c30087f3073a 0x5b6266816d0806 0x100e48880ef0d39 0x20123f9c1651035) (w 0x132a40dc3d51256 0x3c41e1492b881e 0x271607a869c92ff 0x1bb2181c3030771))))) (q (q (q (q (w 0x25843ac46ed81da 0x19409147598c52 0x2726075861e938f 0x71a39bc0610e6d) (w 0x3bc3e249cb80de 0x3a607484d8939b 0x12324e7c1c30995 0x58c41f49d187ca)) (q (w 0x274e0e182be907f 0x1d2a4eac27509a2 0x13aa0d1c6910346 0x6f24ebc1e303ba) (w 0x4cc46949d9873a 0x155a4edc32d0a32 0x277e28c89dd93b2 0x124422784ff0e31))) (q (q (w 0x27244d844ff891e 0x4cc09689de8e33 0x9d426881c3057e 0xcac4ed86269393) (w 0x188c20b82a50d7e 0x17144db85730bde 0x276e195860e854b 0x189420784190c4e)) (q (w 0x87e10f825693bf 0x3ac4ef89c9139e 0x70c24d861f0756 0x17bc13a84d10b8a) (w 0x27242b949e18ae6 0x1c642b949c98bde 0xa941e084fe8e33 0x272411686d50c4a)))) (q (q (q (w 0x17bc13a84d113c2 0x1bb42ab42a58bba 0x1a7409d81390a72 0x194038806b0a32) (w 0x1bb601f869c89ff 0x1b524e4c23513a9 0xafc4f0c22d10ee 0x1bb24f1c5ef09a2)) (q (w 0x139e04b81c709ce 0x139c0e689e105a9 0x278c27f81250246 0x139e2f782750386) (w 0xfee25683fb0705 0x4e429c84030aad 0x49409180970276 0x139c2ee440389fe))) (q (q (w 0x20dc3e142a5854a 0x13fe14a84ea89cf 0xb3414a824109d5 0x22d2376c8af0596) (w 0x71236bc1630dae 0x8f421449e182b6 0x1014415867f08ba 0x76431384eb099e)) (q (w 0x70c0e681e703be 0x1d7413084fe8853 0xcac313482b8596 0x155c3fb860f0ed6) (w 0x276a4f1c67f1056 0x189c41585570fee 0x132c26684cf0c56 0x18940e1842913c6)))))) (q (q (q (q (q (w 0x10a624d861f13be 0x13ac267823d1299 0x79c0ef81d90c4e 0x10a413682cb0592) (w 0x70c24d83ab13be 0x10a62b982a50bba 0x13aa4a6c1fb1361 0x1bb445781df03b2)) (q (w 0x133c381862693b7 0x276c4e184cb045a 0x1c64136827b0aae 0x7ec2b981c30756) (w 0xa4427f47198b8a 0x270e11682c889ff 0x3844f1c3970aad 0x17140fd81c304ae))) (q (q (w 0x8940d089e084af 0xb2c166822d0eb6 0x177412b862893cb 0x95c13d89e284af) (w 0x18a44db89df0e32 0xa942ee85c50852 0x1dac31242578ae6 0x1774457855704f6)) (q (w 0x76427581e70c4e 0x123a214c2a503be 0x228238cc45d047a 0x49407780cd003a) (w 0x24b6027892d0246 0x155a4efc27b0ed5 0x1894202892d0ebe 0x79412b85dd0852)))) (q (q (q (w 0x133c0ef81d909d6 0x10a615281e70c4e 0x12b2496c27b1361 0x5fc31584cd02da) (w 0x9b416684ff0486 0x22f20b6c9e50596 0x1e4403b860f0f96 0x1be427f84eb0fb6)) (q (w 0x177424d861f0c4a 0x26dc0fd816c93cb 0xb343ae89e50c52 0x17140e184290596) (w 0x95c15285dd0946 0x95e0e1894e82db 0xa96075849b0c3d 0x10a60b684950c59))) (q (q (w 0x22ca0d3c1a70231 0x105c312494f8032 0x135c16149e58c46 0xc2e1ad830a93cf) (w 0x27a60fd84950c51 0x1a9a4f5c4970fb5 0x27ac4d846a783ae 0x1714214862903f6)) (q (w 0x155c139816d0c5a 0x87e10f82be8853 0x10a40b6839f0c59 0x10aa214c5ef0bba) (w 0x24ac31249ed8826 0x1f2a495c6270386 0x125c35b892b064e 0x17740f3862709a6))))) (q (q (q (q (w 0x18ac214816d0c5a 0x1be4275492b8cfe 0x1d7416682cb052e 0x24ac214816d0c5a) (w 0x27be11e82c89257 0x76427589f18526 0xa5c27549f383be 0x27cc3ae82cb04c2)) (q (w 0x24ac214816d0c5a 0x10a620d862482db 0x139c313492b8b5a 0xcdc28c49f38c46) (w 0x27d60e981d10c4e 0x17bc2d686d505aa 0x27de2ee816d0c5a 0x27d416a822d10ed))) (q (q (w 0x5b42d685ef13ee 0x95216ac5dd0c5a 0x27de0fd89f58386 0x137c12d80e701d1) (w 0x70c0af822302ba 0x61c31240e78372 0x9ec070894c81d3 0x15cc152825893f3)) (q (w 0x24ac4e749fb8bba 0x18ac266867f02da 0x18924fec5dd0c5a 0xe5c1d549ff9212) (w 0x27ec13d855713fa 0x16b4074862d0bba 0x27ca4fdc5dd02da 0x133c4fec1b902c2)))) (q (q (q (w 0x1462500c5c50996 0x17402a860f065a 0x15cc0e18a011407 0x9e413b80e69403) (w 0x280450181c304b2 0x17142c786210c02 0x27f2073c573054a 0x146402a81b503aa)) (q (w 0x70c07386bf065a 0x27ec07485730b8a 0x16b42ee862d1256 0x278c30f40e782da) (w 0x70c12d80eb01c2 0x18a42e281fb0ae6 0x16b42ee80e701d2 0x10a426540e782da))) (q (q (w 0x27bc27542a58386 0x7bc0f584ff13c7 0x70c4a849fb9056 0x280647b87ca93fb) (w 0x18ac26687db054a 0x73c1f04a038936 0xb3405886bc839f 0x6cc02981cd024a)) (q (w 0x70c3a343e18372 0x70c50187468d7b 0x19fc0b685ad0bba 0xcac45f47478c5a) (w 0x3bc34e801f07b2 0x280e09281230f9e 0x1a74184808b09b1 0x280c03680730f2e)))))))) (q (q (q (q (q (q (q (w 0x138c30f87cb02b2 0x57431184df0936 0x6cc0ad816102be 0x5dc3128187139e) (w 0xb2c1648557039a 0x9b413d827904ee 0x18ac33f84cd0e8e 0x70c2c786210c02)) (q (w 0x10d42ee862d0b8a 0x16b407382d50852 0x70c1f0415982da 0x10a40b08625030e) (w 0x273c26789f28613 0x1f6a184c3090852 0x126c3e586bd11ee 0xa92184c62d0612))) (q (q (w 0x126c50042a5899e 0x155c4fd8627054a 0xa96316830904f6 0x6a428c80150111) (w 0x1f3c3ad81d5019a 0x216416689f3024a 0x734029882b0596 0x10a40e181b30372)) (q (w 0xa9423c8625030e 0x39c16a85c502b2 0x88c0b685ad0bba 0x18940c381c304aa) (w 0xb542e28159054a 0x5b42d685dd01ce 0x27ec4848626802b 0x9ec1658557039a)))) (q (q (q (w 0x564312801504da 0x5616a85dd0c5a 0x18a40fd80e913e9 0x270c3c341598b8a) (w 0x6a631489b704da 0x70c3ac89510281 0x88e31684cd136e 0x3b434e80730f95)) (q (w 0x484092803901e6 0x138427e822310fe 0x155c4d581a902ba 0x9ec13c82771386) (w 0x1884315815904da 0x26dc31681c30b1e 0x6a62e2862903f6 0x5b42d6801502b1))) (q (q (w 0x129421541598bba 0xf8c0a084cf087a 0x5840ae84df09c6 0x27ec31384cf0f0e) (w 0xb242ab81cd045a 0x9ec13c82770596 0x6a4495815904da 0x5431489b703f6)) (q (w 0x188431682d501ce 0x16b42e285dd0b1e 0xc2c220401582da 0x138c2818141087a) (w 0x52073c4df09c2 0x5062ee85c513d2 0x96a0acc0b50ae5 0xe7c4f581c301d2))))) (q (q (q (q (w 0x5b42ee81410b5a 0x9142474015802a 0x50635588a281d3 0x1f0a0b6c3330d6d) (w 0x27fc31641a9873a 0x95609c85568447 0x9de2b084510ac9 0xa9633d873f0c81)) (q (w 0x186216ac235057d 0xf62184c64d0832 0xa042aa430b85ba 0xf8e23d878e87c3) (w 0x10f60d581a50d21 0x18ca220c0750395 0x103c30b44a5881e 0xf942e744d98832))) (q (q (w 0x107c30944df8b96 0x11ec23b85ca89c3 0x132c3fe84e088ef 0x1dd411c853089c3) (w 0x1dd43d485348473 0xc2e0ad830a89c7 0xd9405a80b70a55 0x14dc20c853e89fb)) (q (w 0x163e00589868a07 0x1e321b3c0b906cd 0xb7c1e44621883e 0x105430b43c982c2) (w 0x8d4288467b8842 0x16428a46918a4a 0xa0432b46bd8bda 0x38c31947478abe)))) (q (q (q (w 0xb542bf47598abe 0x3942aa42d58ad6 0x3944d847758c22 0x153c23785628f0f) (w 0x1e5e1f284908f1b 0x187e30f80b90b8d 0x269a3d4c0f91389 0x193a3edc007001a)) (q (w 0x88439d47778eee 0x1ff623486188443 0x25621ddc3bb0d25 0xc1c2ae482b889e) (w 0x8fc22e848e90ff 0x228e1b180d888bb 0x1e72495c4731091 0x185a4a8c28d0516))) (q (q (w 0x186a4c3c615080a 0x17124d3c5c3046a 0x11de23b862308f2 0x2c003800d0a01) (w 0x15fc23585768c47 0x1c00684fa9357 0x212432549c58016 0x10cc0d5874a93d3)) (q (w 0x27ce38084ca93d7 0x163a4fdc1ab0865 0x11d427c49ff833e 0x1ec4003800b001a) (w 0x280e395857c9403 0x281623a84710b95 0x266e502899b0ba1 0x132a503c30709dd)))))) (q (q (q (q (q (w 0x212431b4a098d02 0x18dc23785c69417 0x25e64bc857a941b 0x283e2f281870c95) (w 0x1792508c2931159 0x75428b48eb91d6 0x264c2cb4a138c2e 0x11bc2f44a158022)) (q (w 0xa144df4a178b7a 0x173c23786549433 0x2c00385929437 0xa5c4df4a1d801a) (w 0x287e4848984937f 0x288630e89870959 0x2b608c83630159 0x19120d3c295034d))) (q (q (w 0x1962511c46908d6 0x61c3284a2588e2 0x22fc4054a278bd6 0x288c5128646917f) (w 0x1ff63fe861a9447 0x2102512c4710c85 0x28a6174882906be 0x25ae005800712d5)) (q (w 0x1d2a515c3df0c25 0x54c0f78a2d87d2 0x28c612b855e945f 0xeee20a83bb0855) (w 0x18ca191c3df0645 0x17c472442b8ed6 0x24b60fb892c91cb 0x27ee0f589fb0595)))) (q (q (q (w 0x28ce04482ff005d 0x186a51ac2950e39 0x148a51bc52500b2 0x4c04149999332) (w 0x20e0d7850e8027 0x1f7a08fc11f12e5 0x70c12d450f8182 0x1f7e0e1880884b7)) (q (w 0x210a404c3a91381 0x55c0274843874a 0x25ce23d89ae809f 0x26d20bcc24102f1) (w 0xaa433449af854e 0xb5e1de82d68cd3 0x1882048c0050121 0x10840da43bd8566))) (q (q (w 0x1a0e0e186828c43 0x1f523c0c2a70f01 0xd0416a47d58386 0xeee26683ba85ab) (w 0x285208fc097023d 0xad44b949b58992 0x267e0e1899e92e7 0x10fa4e0c3a51179)) (q (w 0x262c341443f88f6 0x1e0626a87808d07 0x285628c846d0a49 0x15da51cc41b0c99) (w 0x22e42ba497d92fa 0x28ee24e849b0ada 0x15e251ec1d51211 0x24242f14a3f8836))))) (q (q (q (q (w 0x290e4e785e49483 0x159214fc29f0bb9 0xe403d45dd81ca 0x291e0978508948b) (w 0x157a3fcc7f90a55 0x24fa524c57b0252 0x291a525c2850506 0x482523c7f90252)) (q (w 0x185a522c125148a 0x19863308643083a 0x293632684170c89 0x3721fac40d07e9) (w 0x1d744804a4f920e 0x1b4614a86d094a3 0x1472524ca490a81 0x1132529c64303aa))) (q (q (w 0x73c2134a5583ee 0x198c09e84850d26 0x26b4351413d87be 0xa540ec82c6839f) (w 0x238c0ba88be8cc7 0x1eb40de48bf9016 0x288618d8a208f5b 0x19543278a3d0a49)) (q (w 0x28ec2bc45b98b72 0x184a51dc5490b02 0x1ef42bf4a578832 0x142a52cc57b0f7b) (w 0x291c3fc8549026a 0x291e0ef82cc8ff3 0x296e4d0898d0ae9 0x263a52ec0e51381)))) (q (q (q (w 0x1643104a5f80b2 0x40c07c854894c3 0x3fc078850094c7 0x288e24e8a2294cb) (w 0x299e07f81030a09 0x29a62f984170be9 0x185252bca570c81 0x107652b8417083a)) (q (w 0x295e2bb84170af1 0x1842535c0211205 0xeb64d18575075a 0x20341ba8347109d) (w 0x18bc1d38576901b 0x18e41d38580909f 0x18bc1d286129347 0x18cc1d286168c5f))) (q (q (w 0x29be1d2851a94db 0x1e663cc83a511fd 0x235a47fc1390a01 0xe9c2bd4a7180ee) (w 0xd1c3594a738c66 0x29de22d879494eb 0x29e6359834706e5 0xd263d7834906e5)) (q (w 0x1ebe31883a70af1 0xe9e31a83a70af9 0x29ee31583a90c35 0x177a53ec8650671) (w 0x187253fc5db074a 0x176a540c639074a 0x238a541c5550ebe 0xba4438886b0292))))))) (q (q (q (q (q (q (w 0x2a161c3836e90e3 0x16ae2d583a50b5d 0x2a0a537ca6f0a2d 0xe942ac4a83930e) (w 0xd1c4144a878aaa 0x2a2e116899e9513 0x213a546c0b3133d 0x5623a7c4050e9e)) (q (w 0xbe4542415989fa 0x1afa27ec39305b6 0xeb235fc4fd0f36 0x29ca427c6bf0656) (w 0x1cbc3d7884f0196 0x213435b89a3074e 0xe9e35f83ab075a 0xf7c26084bb0909))) (q (q (w 0x268c414874e909b 0x1acc35a8a73068e 0x131425d87af0656 0xeac1d3872f075a) (w 0xe343ca43a78d7e 0xd844148794871b 0xc9c359872f86ba 0xe9c3d7c32b0e9f)) (q (w 0xe9e35f83ab075a 0x175428888d30b79 0xeb62dc865c8757 0x14442d28a5f0b79) (w 0x141a2dcc5c30b9a 0x31c20546bf8272 0xe961d286308817 0x213e5368987080a)))) (q (q (q (w 0x18721d2c3a50c29 0x4ec28449878752 0x20bc32649a3826e 0x9de13b845112da) (w 0xa043a3884d0ab5 0x218213bc27712b2 0x195a3a3c3a7018a 0x1afc294427784ee)) (q (w 0x148409d85408d7f 0x149c4428508909b 0x3141a448619292 0x126400a4349874e) (w 0x1dfe05f877e92b3 0x20361d380c71019 0xdc2430c8610a49 0x261c31642e785ce))) (q (q (w 0x261e09d800e92db 0x122a172c2e50cbd 0x1a2c226465f9056 0x20ae22d8347091e) (w 0x21f2539c2eb074d 0x18b217dc84105f6 0x5c41f84a858932 0x26441f283d5151f)) (q (w 0xf4452a86ea9523 0x128453f81cb02b6 0x1ba40358103007e 0xd8435b87c70982) (w 0x1ed4058836f1026 0xb6c1ae8373018a 0x13063e5834f074e 0x2a1c1d98a5f0ee9))))) (q (q (q (q (w 0x1d7412782cc8eeb 0x28bc3ba81cd14ab 0x2a041d2868d061e 0x4d43d387c7046e) (w 0x2a1c3e4833714de 0x2154218875c8d1b 0xc3c2418a2f0016 0x12741db8799110a)) (q (w 0x1adc540868d14fe 0x20f4409827d150e 0xdcc06287b50f4e 0xd3c1d382db06ba) (w 0x1a3626085ab0f96 0x37c08183b314fd 0xe9434683390f8a 0x9f454386b71502))) (q (q (w 0xd741b980c50f6a 0x1f2c1a783a705b6 0x23721d2c4c10b56 0x2c418f862f11ce) (w 0x1f1c11b87cb0d12 0x125448281ce863f 0x1f2418f85ab00d6 0x20343a388470f6a)) (q (w 0xe9c1d2885105f2 0x109a0e7c7a70f96 0x20741ee8a6d109e 0xd741b088130916) (w 0x12ec35b82db1502 0xc7e3e581cf098a 0x1164540884f094d 0x214417e848b089e)))) (q (q (q (w 0x12ec0e7831f0662 0xd1c40941cf8f96 0x29d4414431f906e 0x1e8446485ce874b) (w 0xd84058844d03ee 0xcac3598a7906ba 0x34411c83a5076a 0x268c35c8508884f)) (q (w 0xcb4288852704fa 0x1132213c427064e 0xb6c22cc35d06c2 0x109c187849d08ae) (w 0xc9c3a383a5076a 0x9dc32a43a5839e 0x218213bc1cf0656 0x8e44d182770cd6))) (q (q (w 0x73c19684c90976 0x534127427781a2 0x99408182c902a2 0x9dc18781230942) (w 0x9f41ae836f0642 0xedc45f86b30692 0xcac1d380d1074a 0x3460e78a73064e)) (q (w 0x1ee4060876d06e9 0x1ad40e783a701a2 0x32c31440d1839e 0x1f8c24c849d01fa) (w 0x34431580150c4a 0x32e0e7832b05ea 0x34606587af039d 0x3f63e780cd0249)))))) (q (q (q (q (q (w 0x9de1d388db0642 0x9dc001807310e9 0xc9c24e8795076e 0x76449c86b306c2) (w 0xb2411e824309d6 0x543b5826d0596 0x155c2d1830f074e 0xcac3f180cb11ee)) (q (w 0xbd40688625039e 0xbd40688015150a 0x34617c836e8197 0x1d6a0e7c4fd0195) (w 0x9de16682cb04a2 0xf4c1d48a2b0fb1 0x126c24f83b7002a 0x1b6417c82fd098a))) (q (q (w 0xe4c3e187d7080a 0x73c3e9839512da 0x1acc0e78a7b0196 0x4920e7c0cb0726) (w 0x219436c42f5817e 0x73c065849b061f 0x1f12065c0cb092e 0x1cc09341cf8206)) (q (w 0x17544ad85ce8693 0x36c10a80ae874b 0x1d242f443a781b2 0x1cf21d4c7810cba) (w 0x109e1d0810d018a 0xcc413a876b1389 0x5440a7854b0d5a 0x31c16d86b1029a)))) (q (q (q (w 0x130634482da8977 0x109c1ce80ed0976 0x1c9c38985ea8977 0x6bc2ca82bb0586) (w 0x19e4077803f0012 0x13141d485b8898b 0x22f428d43a9866e 0xcec0e885170a3e)) (q (w 0x131606581cd038e 0xea4264c9a30d7d 0x3bc06f8337098a 0x8e433c8039007e) (w 0x127433c82c28753 0x286c52144c59372 0x71c3a0833b03a6 0x32c4dc8679039a))) (q (q (w 0xaf639382bc89fb 0x168e29981370aa1 0x168a2d5c46f0b99 0x26e427e84c5057a) (w 0x1a5433c82390752 0x12ec077803f0072 0xb221d4c49d092a 0x5340a886af049e)) (q (w 0x12ee0928695018e 0x44c25d811f0981 0x46c213839d01da 0xa74496821c8227) (w 0x175c2a985fd049a 0x16543c981e70016 0x3bc00480df123e 0x273a126c039007e))))) (q (q (q (q (w 0x17f42fd8701099a 0x28dc4c744bb8196 0x11bc4e744c18c9e 0x297c28844c58196) (w 0x187227ec5c30b9a 0x1334328852714be 0x205c26084fd098a 0x132e06584ca8983)) (q (w 0x149c30e8a2714c1 0x130619b84c089fb 0x177c2ed89c10bc5 0x7345178a548b73) (w 0xcec40b84c10976 0x93606581c3049a 0x17da25dc4e30b7d 0x154c2fa85fd13be))) (q (q (w 0x18be2ca81e509c7 0x193c32e83b30ac5 0x17341d9854e8cd7 0x133432b46798baa) (w 0x270431c468989a6 0x1312346c6510c3a 0xcec33586790d12 0x93419c862f0e82)) (q (w 0xd8c40985b90386 0xe843d2869506ba 0x3bc01f80390d46 0x12541d481130012) (w 0x44e06580df093a 0xbe4245844506dd 0xf2c415424d85fa 0x29dc245800906de)))) (q (q (q (w 0x1e94213835d063e 0x44c126827d05b6 0x1162089c49d092a 0x31406388cb0292) (w 0x44c24a81210742 0x13b419185048293 0x1f0c3f689c5049a 0x53c2a586ad05b6)) (q (w 0x31c0a6814302a2 0x5241ce8121018a 0x18e20a4c113092a 0x29742f643238bba) (w 0x175c2f885530bea 0x1364209864a8753 0xaee39382ba884f 0xaec2de87810bd1))) (q (q (w 0x10ae21586308577 0x149c292870d0989 0x4e429444458a22 0x264c0e882bb1346) (w 0x111428942bb8472 0x176a15dc2b90576 0x1d2c0e684c10636 0x115c22c83cb13f6)) (q (w 0x205c16e82bb0752 0xd2c18f881306de 0xce4060805306ba 0x48409183a10dd2) (w 0x2424e84950d46 0x32c08981490f8a 0xc7e0c386208577 0x32c34683810855)))))))))) (q (q (w 0x4f44f4842a8697 0x4f43bd85d4827b 0xb34165822d04da 0x7340418a1314a6) (w 0x283a041c689102e 0x13f40da86831482 0x264c1d686810106 0x9340658597102e)) (q (w 0xbe41b7844b07a6 0x1f0c19c82f705fa 0x48437480530162 0x1f1415d839d120a) (w 0x127424a81130292 0x107 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12507189738243388162054),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1531967),(9,11275460745),(10,14362820694),(19,828755250840281223),(35,106115422945461),(36,927828394320977935),(39,7121258451406152687760),(62,927837191354318991),(63,117658348617879),(65,1094494570648551583),(72,92369648296083),(86,56826155056903920744022156),(90,117657944973335),(101,95),(103,136904768708820),(104,14430126281),(115,1382809557453466362643725646629494470992003106),(116,136905573802137),(125,707150362641645626),(126,963857741633405062),(131,127558852501670),(143,85222285762590),(160,837766299459616934),(161,91819019944070),(162,94018043199622),(163,98416089710726),(165,14794739135668052885538),(166,92918531571846),(167,95117554827398),(168,99515601338502),(172,963857191876878359),(179,95668787273862),(180,126455112851590),(181,126455515504774),(182,2072721),(188,12953395353),(194,2170465435547780508135207559380998),(196,8596759265629327753272),(197,10994736874783114616842),(201,95669055742090),(202,102266125508746),(209,76171514199765414411894955),(211,7121240444704224657556),(212,1974429),(214,71333560143779537324466315),(222,1736849),(225,516155),(231,102815008694411),(255,2312442300355490579888528234397714),(257,103916332540050),(258,133053390684339),(259,133052988022930),(261,562985691710398496),(271,2596443078644095970021955156049946),(272,35968457975834282608156703),(273,1135024761425543216),(284,136349642924089),(294,136905506873545),(296,136351858401432),(298,7895909072372920229905),(299,562982392370028573),(300,32989308600346),(301,32438948806682),(304,136902151110825),(315,76171477090079192420417688),(318,1638557),(333,12416393279),(334,1135012671898730652),(335,9150548933144977547322),(338,16108011631),(342,981886983818403975),(343,9150454358653925695640),(344,7121294485151041167390),(350,623968932629455880021216788528),(360,12175328513094859710474),(361,12470512451469814947858),(362,74959230563730791508213790),(363,277331515939597768003812868140),(370,1094501717742641364),(371,968389382095683719),(373,118211392823431),(374,1040445326933352583),(376,8523413693231168536710),(377,599232500292500700848365093064),(378,87421443227783),(381,76473745659164973678100681),(385,111606537609247),(388,133054732320879),(389,127558851551271),(391,138555177189595),(395,4058765633059384057926),(398,4058639521273291726862),(399,32341680539510592244146190),(401,9298140883638609731611),(404,16174973135),(413,95663820357678),(416,1294399),(417,544971292731129894),(420,932332544376094855),(421,76171182054774992559112218),(422,7822248248550802792584),(423,14430044295),(426,119861130453138),(435,4243161012903638130719),(438,14430134422),(443,139104463044823),(452,74962293182682366792278184),(453,1663131),(454,9298280542513844240584),(455,8855301946026721869968),(460,14698479773),(465,50033618206794),(466,9298239937540302225456),(467,7822122132917426733192),(468,8043708263226202619968),(469,76169189473097531070529568),(472,118211795427475),(473,4612167936026263920666),(474,1884387),(475,1982691),(476,50032745603103),(477,2535600816101219619403755319320610),(478,463901001410535438),(481,113810125045905),(482,113813011112078),(483,4058752127206894788655),(484,34760565381070958293868591),(496,7600761188634916823101),(497,391843957598208031),(499,1085494518957662409),(503,16980582641),(504,1135044011469701289),(506,76171477306276163790143656),(509,316950432936946927706508189722),(510,139104932929767),(512,7084337941660231131200),(513,64683988425928083304095761),(515,7490215860775293337742),(516,15637995687),(517,118208171483271),(526,15436726383),(531,131955220668495),(532,117655193960495),(535,136905574195437),(540,4722929496050555650099),(541,9334921798840996798588),(542,1121528813870096557),(543,4280162589091381600311),(544,932341341542989959),(553,4722659247085215547417),(554,12549873688),(555,106115355795602),(556,133605831123122),(558,136905506594969),(561,139104932528309),(563,1135041812513841332),(571,15436791927),(575,8855306451275415355536),(577,132504104689837),(579,968389379210018962),(580,75264524642109967228846280),(594,1080983764786307162),(605,1116998270905221177),(611,563016481592795165),(612,702645114417717281),(613,70376663924798),(620,131955220668523),(621,68727597850684),(622,9298028306845622304814),(623,1121524407836917814),(624,69520835262925175679074351),(625,9298239982623768707131),(626,2711851),(627,136905507086567),(628,711649014735487006),(629,963869287847886934),(631,508950193568473105),(632,1121497470875967548),(633,1085473625149415478),(635,1040428282691043463),(636,1089951383434608754),(637,1080944184179867760),(639,7896075762190894997590),(640,702641815480746012),(641,113259899117592),(642,1116972981198831736),(646,63228026216474),(647,968361341193633816),(662,684627416971264024),(677,80273610948714),(678,1135044011536949432),(691,481941791085092943),(692,11678236735),(705,118209916428351),(707,119859653066815),(708,16980525271),(709,932356186829086879),(710,927821796849270862),(711,98967590625448),(712,1135006073687965820),(713,981864992377716826),(714,792729753094414482),(715,102266259095598),(716,12952510513),(718,98968060395688),(720,481936843282726991),(721,6862891440529069260833),(725,8121147498),(728,1139543762135630039),(729,623997044361407791257462669479),(730,58337570707446325763620894),(740,138551351017535),(783,981902372550991895),(784,2914864813214439653390),(785,810742502202245148),(815,1121523858953216060),(816,131956832059503),(817,869295894897729693),(818,14430126151),(819,33247747651866065744683025),(820,4722659247634904252433),(822,316946804609817446646217383953),(823,1134969235685474358),(824,423388398255300637),(825,33249260347934903160397866),(826,508942495779250208),(827,16242073755),(828,9297861607130701094938),(829,131955220668463),(830,4058765633059384057870),(831,16644751479),(832,16644882551),(833,1035860353109843982),(834,7637848342013284106256),(835,1080950780377014302),(836,138554572284025),(837,102266997989522),(838,1135026966690234394),(839,105561438502976),(840,1116971876787626000),(841,576522881690107951),(842,118208171548814),(843,118208171557017),(844,716157013415608374),(845,113811198828698),(846,963850593868234838),(847,968361341327933576),(848,138546048892982),(849,138553096478876),(850,5866722219609307922478),(851,38689795484595757036863505),(852,131951999442974),(853,96768768655499),(854,1134987379708313724),(855,864771402066083904),(856,837749804301860922),(857,1736911),(858,2072783),(859,2072776),(861,842269348727054478),(862,7600923328665922953231),(864,851283146326794409),(865,98416962224275),(866,33248374904215516744073233),(867,136353267245134),(868,117660630048832),(869,117658348347422),(870,80273610948662),(871,12483674175),(872,106114617548957),(873,139101174358189),(874,1117010368217661497),(875,8523233528353272463529),(876,1794248),(877,113812004135051),(878,13892550710),(879,8322138166),(880,136350046019614),(881,12483543103),(882,932341891634380959),(883,1080977170870689822),(884,96217939001483),(885,4353697344013394558998),(886,7896075755043331186774),(887,102815008759955),(888,7084265876919165763648),(889,842260551895662682),(890,788217356300238987),(891,6936818043812565958802),(892,102266997956777),(893,38690090857706758429335614),(894,932341340804694166),(895,1117025761380720704),(896,136352327721024),(897,1085473625686343855),(898,120410952949907),(899,2072817),(900,1134993976173994014),(901,86869741010974),(902,136352327803005),(903,6936818043812565958807),(904,138546787516494),(906,139104933011688),(907,136352327802993),(908,136905506693301),(909,1085494517078286505),(910,132504104698029),(911,139104395731117),(912,1135039057694302232),(913,106115221364872),(914,113260301770782),(915,1134992872366907451),(916,8929061886975671803965),(917,86869405491230),(918,1134992875118403645),(919,9187559530829721493704),(920,4722659247634971361311),(921,12080865429),(922,1089957978155278366),(923,842269899086766219),(924,932347939015483531),(925,355810761995763743),(927,16107036775),(928,16107552879),(929,102815008792726),(930,8855274911783164182555),(932,562985691509030944),(933,1135039612819210412),(934,9298244482376448442537),(935,136905305546959),(936,8892118868581690892434),(937,1035947767102824487),(938,950324400346783842),(939,576529479565713515),(940,8855419025868774957083),(941,9298010295746184970396),(942,12953493680),(943,576529479028400157),(944,1080970025589129360),(945,1135039056150757441),(946,9298275992726473170974),(947,1116998267818156087),(948,576529479565271069),(949,68727060914236),(951,792729752087707787),(952,433330398336668531378723717152),(953,6161743979463638966294),(955,1116994973847191595),(956,4464643520833666670617),(958,1085495613905100830),(959,113810125037703),(960,544971292731113504),(961,4722875450107657314321),(962,38688024583653332080656413),(963,409860555399381021),(964,7084261359569871495198),(965,5276264235128024588330),(966,136349911801884),(967,4353823445353052389407),(968,103915594293390),(969,96218677321870),(970,1121530463741853896),(971,136905372786872),(973,1794255),(974,810742502202261534),(975,8596759265629327523896),(977,1080959577744744497),(978,16443457692),(980,7896048723000072126550),(981,932336942758183047),(982,14429634705),(983,16711868623),(984,98967590600758),(985,1040449725315760270),(987,7084252354570109820987),(989,136901547139241),(990,5030607081880978312814629250072606),(991,50033282244637),(992,1116998823077904536),(993,1974484),(994,87421510361227),(998,87421577486478),(999,10671513742),(1000,12953518253),(1002,38690238431652201280004125),(1005,810742502202146832),(1006,1089970077414260850),(1007,562999985160208413),(1008,127008022716551),(1010,4722659249284238778385),(1011,16712106153),(1012,869290946759630990),(1013,4722911481653858385982),(1015,270248416054075421),(1016,4464404833902378024992),(1017,1040455772629491847),(1018,423388397718429727),(1019,481935193209561117),(1020,711654513233231905),(1021,1040449725517127830),(1022,1117025762320244814),(1023,106115221495953),(1024,8596714223584733315142),(1025,3800425643785434161174),(1026,9150666051479267508390),(1027,4722897966455855898686),(1028,56630687948814),(1029,1044962122311327951),(1031,6825871834553210798184),(1032,4722911482202070376473),(1033,1035946125889749192),(1034,423388398255300639),(1035,13825335343),(1036,8560329705974331457736),(1037,74962256293718159898493070),(1038,136905574195431),(1039,7932870154652696526982),(1040,5829635048087455653918),(1041,75262421204315027322716230),(1042,423388397718429725),(1043,106114683740217),(1044,127008023134415),(1045,75264598406562216548974738),(1046,118210050646163),(1047,563012083009462301),(1048,4722861930511541452855),(1049,96217939026059),(1050,869297544769167533),(1051,1121529914053157077),(1052,4722929494952654626845),(1053,136903493353653),(1054,118211594150041),(1055,1121523315976298665),(1056,1089990971021230278),(1057,58829979639878),(1058,1121523315976626377),(1060,4722897966455654572094),(1061,127008761258150),(1062,8855121781696299016225),(1064,133055538454729),(1065,1089998118048161993),(1066,1044962122310992040),(1067,1121523315976560841),(1068,136902151110809),(1069,138555177189608),(1070,1135044011537342695),(1071,1135044011537342665),(1073,136904768495769),(1074,138555177189577),(1075,1135041812513849533),(1076,1135044011469906035),(1077,118210788909194),(1078,113812742332555),(1079,9187564043226314367183),(1080,1040449725315235974),(1081,1040449725315375251),(1083,2039992),(1084,517963990765625373),(1085,16712007893),(1086,16980582632),(1087,702611574951075868),(1088,1121528813870399686),(1089,4353949547791886106646),(1090,68727261896733),(1091,1974491),(1092,1134975281925840971),(1093,517963990765748250),(1094,96217938968721),(1095,133056410730662),(1096,13825335350),(1097,8966158069548157419667),(1098,1139516820946280621),(1099,869290946491195534),(1100,1085463729074946190),(1101,932356186829086859),(1102,16107036726),(1103,1035924132972314758),(1104,837765749099577482),(1105,117108257243272),(1106,1044962122311000233),(1107,102815008792718),(1108,842260551895662646),(1109,106114684625049),(1110,106115490029721),(1111,106115020071065),(1112,869298643206905910),(1113,128108541042822),(1114,1040428282691272873),(1115,869298644482064438),(1116,4612167953619255418909),(1117,1080973873477050511),(1119,9150666051479267893455),(1120,869296444452053046),(1121,6161707950666083065870),(1122,8892199937224012447774),(1123,9150670557827942441133),(1125,98416425255046),(1126,8486340039654755123334),(1127,8043712770123626700938),(1128,837765749099683982),(1129,4612194960923368357905),(1130,6161743979463571816470),(1131,788210208669253766),(1132,1085495065357689003),(1133,1040455772025503878),(1135,788217355763310608),(1136,810742502202212376),(1137,1040455773166624934),(1138,120407194738827),(1140,8523413693780991524998),(1141,8855274904080005603375),(1142,127008023109782),(1143,16443654333),(1144,127008760782983),(1145,117657945956491),(1146,1121528813870399654),(1147,1695901),(1148,869293696008708238),(1149,113809990819989),(1150,91819892392071),(1151,47153494035810481221148689),(1152,810744701695393960),(1153,981898531508961418),(1155,92368641532038),(1156,68727060914224),(1157,837768498281513023),(1158,118208171581587),(1159,837768498281513018),(1160,96217938993287),(1161,119859250413631),(1162,120407194804371),(1163,6863022060318875836588),(1164,133603548201018),(1165,50033081278518),(1166,132501754732559),(1168,12886425663),(1169,563012083009445936),(1170,9187347845151808798750),(1171,54408119017795615619891334),(1172,851283145722814630),(1173,38689869460740280534294590),(1175,127008760971335),(1176,64986219880867479893917830),(1177,106114684657835),(1178,118207903088787),(1179,14429708435),(1180,136902151209113),(1181,1121502422503882858),(1182,1121514518809747640),(1183,1116991675178483832),(1184,117660629778495),(1185,117659421818943),(1186,14429708423),(1187,869293696008462390),(1188,9298248963432396005392),(1189,6936818046562083356826),(1190,517946946456313882),(1191,128108541042831),(1192,6973711525362110013470),(1193,716156463526002742),(1194,87421443252359),(1195,4612231017211601076286),(1196,16980295766),(1198,1121523863517593781),(1199,1099011915177935026),(1200,9298249001915302977622),(1201,72844901917268156863602854),(1202,4058770143805837008938),(1203,7121294495597609738408),(1204,124806650757288),(1205,98967590600871),(1207,1121502422705234089),(1208,103912238358635),(1209,391843957598109727),(1210,133601266450462),(1211,102814941413406),(1212,8855148803289835233310),(1213,9150296698028256886814),(1214,8486430102296889712670),(1215,932347937874485393),(1216,136904701386921),(1217,103912238424179),(1218,98967590600810),(1219,44131105699797613446176793),(1220,927840490828922958),(1221,15435948079),(1222,981870484633411611),(1223,481917598943272974),(1224,9187564043226314031272),(1226,481935193209790495),(1227,96768767647783),(1228,8929151952371149299727),(1229,16242229367),(1230,963853886832238615),(1231,517946396499173398),(1232,711654509138894875),(1233,702640711069343769),(1234,481928595535814673),(1235,1117005962520567865),(1236,1035926881885814886),(1237,1117019162029252638),(1238,133605361377481),(1239,4722659249834464370713),(1240,32989308665882),(1241,87421510344839),(1242,1425471),(1243,133055269232695),(1244,136355549028417),(1245,106115489980561),(1246,13825065023),(1247,139101174341777),(1248,58829979639834),(1249,12953550905),(1250,1080962878159519856),(1251,96217939001489),(1252,4612230989720387510304),(1253,932341891634380939),(1254,87421711687819),(1255,576525630872207419),(1256,1121530463808970936),(1257,4722659249834733010976),(1258,562985691509096480),(1259,8892294512816187367510),(1260,1286289),(1261,7896075754493575372886),(1262,117657475661852),(1263,563012083009413149),(1264,96768768688167),(1265,75263528346772307533168726),(1266,126458199400534),(1267,4169256928722756698144),(1269,1135039612819316912),(1270,576522881958797360),(1271,136902151209141),(1272,139104932602037),(1273,74960484942352545051312190),(1274,32989308665898),(1275,517946946456313898),(1276,4612203964823819771933),(1277,132506721984685),(1278,4722897966455855734831),(1279,98967926169768),(1280,1089970077414260855),(1281,133051511136286),(1282,15436013683),(1283,4169446095851568226321),(1284,9150620958850359738430),(1285,614084150665624593343284109374),(1286,136354072551514),(1288,139101174407321),(1290,1117010364996706320),(1291,136351925067834),(1292,106115422855313),(1294,981883686357368922),(1295,6641602578038712574000),(1296,5111761493603480501450571801657358),(1297,136354878414967),(1298,1080990362393010288),(1299,1135009369000632363),(1300,9039994594235728453839),(1302,9298244507665215881385),(1303,1135039612752240809),(1304,72541305124040277894774815),(1305,53198934853679317580349574),(1306,132504104575133),(1308,133048558280751),(1309,9298253474730953007134),(1310,563012083009314833),(1311,86868868063262),(1314,7600842272124739649670),(1315,106115221545129),(1316,8855148809893817745441),(1317,9150454359204419666040),(1318,133056342933615),(1319,6789158507985086054534),(1320,869291496851210408),(1323,126454441304094),(1324,5030631862443535623164970937024542),(1325,981871590654828571),(1326,481935193209790493),(1327,3947959048583220944913),(1328,2914864813214439653393),(1329,842258351797813276),(1330,6899798441129537486876),(1331,9150427321111833264248),(1332,126456723005504),(1333,8043712753078981705863),(1336,7637740263871517638790),(1340,133605092876438),(1342,9298280542513844043920),(1345,72543150073191420006473806),(1346,117660294545494),(1348,1094501717474189519),(1349,833229156942012438),(1350,4243016880121228550169),(1351,1135044011469643943),(1352,9298280541963484414126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefc27a816f0295 0xb4c3a4820b032e 0x44e15f84ab06b6 0x6e00d801706e9) (w 0x157209ec3230d19 0x9ec2aa85591382 0x15ea0a4c98d04b2 0x52e2bc854913be)) (q (w 0x26c409f808d0225 0x1c9c26882590696 0x178c3fb85508227 0x4fe2b685df0bb6) (w 0x194430e89950c71 0x133c32a416f8b02 0x70c0894197899a 0x61c18d86148227))) (q (q (w 0x247440b8a3b0292 0x1162105c0cb092a 0x232c03c88a107a2 0x210c2bc42bb893a) (w 0x293a17bc5750ae2 0xafc0e6822d116a 0xd2e39384d10e92 0x79c22c83d10d55)) (q (w 0x60c1a583a908ae 0xaec00484870292 0xd3c1b1820b0b2e 0x127437183731026) (w 0xb7435182f7066e 0x12541d0835d06de 0x1422105c0cb0106 0x25a215dc133025a)))) (q (q (q (w 0x293c1e5823b13f6 0xea422b817908b2 0x82c3fc80bd0576 0xd8c041849d05ee) (w 0xb741b98813069e 0x1a8c19b835d06de 0x149a105c4950742 0x1c2c328861d134a)) (q (w 0xb7421183370416 0x12541d0835d06de 0x1fa42cb420b8106 0x109c18d805300ba) (w 0x133c30b42f78196 0x138c17b834b9506 0x26340a481130306 0xc5a089c16f0296))) (q (q (w 0x15542ac855d084e 0x20e429f41498196 0x5be0a581291492 0x14c02e88970b2d) (w 0xd2c2138a210196 0x2f422b845907a2 0x9ec09684e302de 0xb7408981970292)) (q (w 0xd9421a8495093a 0x1162089c0cb0296 0x122c1e5882b0132 0xd741b9836f093a) (w 0xce4089813c8293 0xdbc1b980830416 0x1a8c1ae88130292 0x4fc24a83a10f4a))))) (q (q (q (q (w 0x2822089c083093a 0x6a4089413d883a 0x5260658814827f 0x65c22583d30279) (w 0xbf417c824d06de 0x9f4065849d0dc6 0x4f609f80830226 0x187431c83070fe9)) (q (w 0x125409e85810ca2 0x212209ec0cb0106 0x133c12685e908de 0x17ac13e81a90bca) (w 0x16f42ef85db0bc6 0x127424a86e3027a 0x1682041c1130106 0x16643b541138196))) (q (q (w 0x15d40968558827b 0x14d4094856e827f 0x4c4294414b8aa6 0x82e065882482df) (w 0x193a126c9710591 0x4f448442f78b56 0xc5e06589ce827b 0x17d21a5c1ef04c1)) (q (w 0x18421adc5ed0832 0x13c21d4c6310832 0x109c30a43ad845a 0x11e42e643bf89b2) (w 0x264345442b8c82 0x133c26885f6888b 0x190c23c85ce890f 0x90c3dd82608983)))) (q (q (q (w 0x1366344865c898b 0x9820b7c12d02dd 0x90452344ed83be 0x13d610682c889e3) (w 0xe0227ec4790ba9 0x26e42fb43818196 0x32c4f945998e2e 0x16ae13989d28b43)) (q (w 0x16e630d84d30c2d 0x177632784d30c95 0x18be31b84d30c65 0x19ae2bf84d30af5) (w 0x982344c12b001d 0x13542fe468d83da 0x160226ac70d0cba 0x18742b286510fee))) (q (q (w 0x14b40e785068d73 0x268a35fc1370272 0x14a42808a630f8a 0x152235fc11b0d7e) (w 0x1322385c52b026e 0x1afc063812500c6 0x5bc38546bf905a 0xf8430e414b8296)) (q (w 0xf861ae881282df 0x17c226cc19709b1 0x15c2385c63909a2 0x15e2386c5550f7e) (w 0x1c34183855d0f7e 0x14521bfc0cb06fe 0x133c253470d940e 0x54c51644a7880a)))))) (q (q (q (q (q (w 0x1c5e07886968e27 0xbbe177816507b5 0x1cf607c80f50b19 0x121e24387630bf9) (w 0x13823a3c1910289 0x1fdc2fa44e18196 0x75c39847638aa6 0x152409c850a8e63)) (q (w 0x1d863b087c08edb 0xcdc15dc2bb0ed9 0x204c1f082f28edb 0x11d432c47758106) (w 0x11a42e9477b88de 0x193a234c77b0ba2 0x19423ccc61b0832 0x9f23d0c61d0832))) (q (q (w 0x32c1c147a790a6 0xda606583688707 0xe121b5c0cb06d5 0x32c18c43858196) (w 0xc6e065831a8633 0x20c23dac0cb12ad 0x32c3ea47b98196 0x1f1e06587ea8f77)) (q (w 0x19c219dc0cb0675 0x32c2cb46718196 0xfee06583fa8b2f 0x201a3e4c0cb13f9) (w 0x32c33e47cb8196 0x19f620b84ca8197 0xcea3bac6d90ee9 0x640b447d3838e)))) (q (q (q (w 0x6843c88019838a 0x1f560a9843d02d3 0x259c3ee875b1075 0x17e41a581a90faa) (w 0x1f0c383865b09a2 0x1f5e11e883a8fab 0xf8431482df078d 0x16dc21983dd0ba2)) (q (w 0xcac30c84b90faa 0x10f432281ab0662 0x1f0c1a587d70fba 0x1c1c32d84d10bf2) (w 0xd2c3eb87dd03d6 0x196c26885f90f86 0x1c743ee43c78e0e 0xf1c3e1834b0fae))) (q (q (w 0x1c1c32d84d10bf2 0x2d40ac856a878f 0x18b426885ee816b 0x192426885f282b3) (w 0x187402c85268be7 0x17b235ec6bd09a2 0x15ba38ec61d09a2 0x170a3eac58109a2)) (q (w 0x153c2e385cd0fee 0x15d23f1c3e30fb3 0x15e42b8897d1086 0x1ae426887628fd3) (w 0x194235cc7d50e3a 0x39412c44d189a2 0x6b404e810c8ec7 0x111435c81250242))))) (q (q (q (q (w 0x116424e820d053a 0x123c2178431076a 0x116c41b848b0fce 0xcc419587c304fa) (w 0x6b644383c70e16 0x27409087e30fd1 0x11340fb8457088a 0xd7400a83b5045a)) (q (w 0x1e941d0881d091e 0xf1c24e8495035a 0x6b41958a350106 0xe8214ec3c7092a) (w 0x25a42ce845904fa 0x1c64198834b053a 0x126c1e38495035a 0x10c4249429d878e))) (q (q (w 0x8f448043c791de 0x253c0e3442f8486 0xc1c1d1459d838a 0x133c2c843a3867e) (w 0x90c11e86b9938a 0xf740ad83d88e33 0xedc43588e287b3 0x266c4db800305d2)) (q (w 0x10b40e681c68fab 0xf402184bf096e 0xedc40583dd11b6 0x1dec514881d0ca6) (w 0x26dc17487d510e2 0x266c438830d1336 0x23a201ec7d5136e 0xf4174889b076e)))) (q (q (q (w 0xc364cd89b70006 0x1ecc186801b10e1 0xf64cd89b7007a 0x7340e988590bf1) (w 0x1f5610d8a00861b 0x19d23f1c9d90ac1 0x148a110c1d30442 0x1e0e25f84b70f06)) (q (w 0xc3425f84b70859 0x1e5c329886307ba 0xc363bd899b048a 0x216416481d90fa9) (w 0x914247899b1302 0x130c186833b0ef6 0x130c25b821e861b 0x179c2b0872901c2))) (q (q (w 0xa0438b8560843f 0x12dc3a482c10bce 0x17e40eb87178986 0x17e2394c9b7061a) (w 0x1c5e4db830d0e2e 0x1c5c0e9888d0675 0x17e426187290a46 0x1c5e4db80c1061a)) (q (w 0x20743cb821708cd 0x20f438b86530e53 0x128c3bd89b71336 0x102403081ca8e2f) (w 0xcec1b784f90322 0x8841ae83b1043e 0x29f432982db04fa 0x216c42e8865069e))))))) (q (q (q (q (q (q (w 0x130c25187171406 0x26dc01e86191336 0x18618685f90ef6 0x196a110c39510a1) (w 0x1864db80610b12 0x48404f803909f1 0x1f84060883d024a 0x148a204c9b71336)) (q (w 0x280c099812d0fc6 0xc342fc80610812 0xc361cb87a680c3 0x266a204c6650635) (w 0x26ba332c9b7061a 0x12dc24c865b0502 0x4c4332821f0ac2 0x92210fc0610a86))) (q (q (w 0x87c5014249842e 0x15c3948408843f 0x266c4db877b097e 0x2642204c03d0c32) (w 0x280421e83b71376 0x148c19a82db0fae 0x1dec1f7834b0812 0x16c00043359336)) (q (w 0xe0c18d82d30066 0x38c04582dd0702 0xd7431a80c906de 0x1eb42b086d9069e) (w 0x182c16d839d06b2 0x11ec4db84bf0b36 0x280c030803d0c32 0x16243bd852310ca)))) (q (q (q (w 0xedc1774001936e 0xdbc1ba809b0192 0xc6c16e899b136e 0x280c000805700c2) (w 0xce01e8619097e 0x7543c183d90e75 0xc6c16e80330b6e 0x194c000808100ae)) (q (w 0x12fc10f85f9066a 0x280c01e86191336 0x130c25b866c8003 0x7a402f80888067) (w 0x31450084f9009a 0xce43d6802f0fae 0x1f84262885305b6 0x4030803d1336))) (q (q (w 0xbe211877b136e 0xbe0178589061d 0x28ca01ec77b136e 0x17c3e281cd006e) (w 0x3141f684f90586 0x12dc2c487ad10b6 0xf42fc82330986 0x1dec3f080610a86)) (q (w 0x64db899b0002 0x17e400080330a45 0x60308543007a 0xce09b830d0ac1) (w 0x4019802f0bf1 0x26dc4cd80610a86 0x2a3c08340018ef6 0x11843e1402f87ca))))) (q (q (q (q (w 0x4329881d10ba 0x62e8877b1336 0x132a019c13b0cd1 0x1084265403789a6) (w 0x70c00885e6807b 0x18600084cb00b7 0x362045c06b1131 0x243b7409b8e66)) (q (w 0x110403781468193 0x70c00885d6843f 0x49e35d812685a7 0x1aba089c1130be9) (w 0x121a187c0c7018a 0x13442fa43358656 0x2c00389268703 0xb7c44085f287b3))) (q (q (w 0x56426a848705ba 0xc6c0acc3350e3a 0x13540d68435076e 0xcdc35e871d0972) (w 0x226216fc335090e 0x14c1ec81dd11b2 0x12e424f86f90636 0xb7c19d81590e3a)) (q (w 0xcd40d68435076e 0x13542458465097a 0x1c2a16fc4870f86 0x56438e82df1086) (w 0xe0419a8435076e 0x200426a8487035a 0xebc0ac84b9096e 0x10d41db84890be6)))) (q (q (q (w 0x6b41c083350662 0xebc41184d5090e 0x12dc0ac84890be6 0xedc19883350972) (w 0x135424381ad086a 0x21741f041598702 0x56442f832b0f86 0x121c26a81ad086a)) (q (w 0x17e20d6c6b502b3 0x163a16fc65309ae 0x56211fc247047e 0x12540ac4247892e) (w 0x17c426b8632866b 0x17bc26b86268703 0xf660fd8786875f 0x66e0ce819b04b1))) (q (q (w 0x25320cec2390975 0x135c30b423984e6 0xbea1f0c1ad0bda 0x1adc1cd82fb8106) (w 0x166412381ad02b2 0x17c419f811287db 0xb7c1f683af048e 0x192a089c159092a)) (q (w 0xe0419a82df0746 0x135c0ac83af072a 0xe541cd82fb0226 0x6b40ac85990d6e) (w 0x6b617983528227 0x44a123c4990bc1 0x562089c1590e0e 0x3ac1c241598e0e)))))) (q (q (q (q (q (w 0x44c0ac83e085bf 0x24840acc4cb0227 0xbee098845285e7 0xcd640c82f907a5) (w 0x62a1a9c9a70bd9 0x18720c5c2d109ca 0x19ec26542d1899e 0xe1609685548703)) (q (w 0x44c1d7c3410995 0x5424c822287c3 0x10c41e681c48447 0xa2c12a85ee87db) (w 0x22b429c42558506 0x102609c81350bde 0x1a72229c8ab12cd 0x15cc3778955039e))) (q (q (w 0xb6c1ac83ba839f 0x1d5c31643598d46 0x127424c862512c2 0x18ac19b862709a6) (w 0x5414182c9047a 0x1ed424e86288777 0x271c03385ad0cf6 0xcdc31580110246)) (q (w 0x4a42b982890c5a 0xb2c143855704c2 0x7b416682410a72 0x5450c83bb09d6) (w 0x1a740318088890f 0x121c08180ff00a2 0x155c29c81290ae6 0xb34143824102fa)))) (q (q (q (w 0xeec27581ed0596 0x14e2028c0151432 0x5409b812d039e 0x1464ee80510bde) (w 0x2fc09080f10029 0x22633f84ca80c7 0x24e419384d90cf6 0x13fc13e839f03d6)) (q (w 0x16b41a0817909d6 0x17bc4ed88af0dda 0x146403185730266 0xf4307406380a2) (w 0x13ac0f5862709a6 0x22b4120862b0cfe 0x4416582c91272 0x904013417d802a))) (q (q (w 0x5f412a828509d6 0x1dfc48885ad002a 0x4e409585ef0ae6 0x14428c80630aae) (w 0x3c44d988a6804f 0x155c2b9801500c7 0x9c29c8135025e 0x2a12013c0510a32)) (q (w 0x4820bec015099e 0x15cc07881cf8e1e 0x27fc09a812f0aae 0x1464122823d0a72) (w 0xb240bb801500a2 0x40c37b43bb8596 0x5401386ef0d3a 0x69c04986f6890f))))) (q (q (q (q (w 0x4ac2ab87a904d6 0x13ac4ff84870ae6 0x9c02885190f82 0xb2c1648177002a) (w 0x13c06641a78776 0x4bc3d485730242 0x8ec20485390aae 0x14428c82c9034e)) (q (w 0x14e2013c015004e 0x155c275813502f2 0x9c1438255050a 0x9e0288519002a) (w 0x7440d482230c4d 0x155c2b984030b5a 0x9c2f781390266 0x2ba013c0510a32))) (q (q (w 0xf2c245404f86c6 0xa0c14284ea80a3 0x171424e89b6815f 0x92424841a7802a) (w 0x8f416342238916 0x95620784ca8493 0x71a1ddc1a70995 0x250c1dd40198032)) (q (w 0x102605082068807 0x41c1db817310a9 0x104620884ca890f 0xeea25dc1650881) (w 0x521ddc625081e 0x5f60be83bb0022 0xeee0e4832107ad 0x13ac4eb83e902c6)))) (q (q (q (w 0x1346013878087af 0xf5c0c68321038d 0x18ac1f283d313ae 0x135640e862a87af) (w 0x85c42f83d70911 0x5426a87970c56 0x5f4313862b12b2 0x79c3c085ee842f)) (q (w 0x171401383d7839a 0x121226ac17d0c4e 0x139623e81a70daa 0x203c38144eb899a) (w 0x69c27584f9815e 0x189c00a862d099a 0xc8419a44eb82fa 0x22d427583dd07a6))) (q (q (w 0x171401383d7038e 0x13921ebc17d0c4e 0x1c4c3a583dd09f2 0x25841eb818d09aa) (w 0x540d38217099a 0x2564316817d0c4e 0x6340c4874a842f 0x6260f3862d099a)) (q (w 0x642ce81530e95 0x14e226ac1e707af 0x6241fa82371156 0x17140f384d5031a) (w 0x5f43138015034e 0xf74272418988fa 0x189c00a818d0e96 0xf5c31684cd02fa)))))))) (q (q (q (q (q (q (q (w 0x13421ebc17d0c4e 0x6242f783d7039a 0x62610b89590b8a 0x44c4a089e50995) (w 0xfd610b81a707af 0xfc421780af058d 0x134626a81e7031a 0x540c4862b07ea)) (q (w 0x85c4ac817d0c4e 0x189c26880148313 0x114431583d702fa 0x256431682170312) (w 0x6261db8629034e 0x100a0d3c2350fe1 0x6242d684290312 0x85e20d84ca8313))) (q (q (w 0x120c1a580af13c5 0x2a1408984cd0c56 0x5f431380150312 0x2592057c015093a) (w 0xfe41c1417d8832 0x107c3394189895a 0xfd6384857e87af 0xfe6146828b1201)) (q (w 0x100e0e180110b79 0xb24214c17713fd 0xae40ac44d18596 0x13963e8811289ab) (w 0x1a8a243c49d090d 0xb64067848b095e 0xd040968784819f 0xa9426544af8236)))) (q (q (q (w 0x4fe09f85f089d7 0x13e62ae812d0be9 0x13fe2f482350bad 0x10360d584b50819) (w 0x104225ac0530779 0x78c45a4411899e 0x11c623880008a33 0x132a291c0b906d5)) (q (w 0xa7432c45398612 0x155e26784cd0ca6 0x162626584730001 0x44c26582a905a5) (w 0xc0268a328553 0xaa640b82a8809b 0x13ba2ccc41d0995 0x79416644ef9236))) (q (q (w 0xebe08d83ae8b37 0x8ec164821901b9 0x1ecc06682a705a6 0x79447c889f005a) (w 0x235c064803f03be 0x1a6c0928097003e 0x1dc1e282a705a6 0x17aa1e2c3410b16)) (q (w 0x74358458b9212 0x70c34d81250082 0x7603b840700ee 0x101e03b87cd0d35) (w 0x7603b87cf0039 0x1eac0108391119d 0x10c0e481c30d62 0x1f3c03b801d038e))))) (q (q (q (q (w 0xd0403b83c50022 0x442d3401d937a 0x100c00e82b30386 0x24fa1c8c4cb003b) (w 0x185a1e2c9c509a6 0x13342c842d185a2 0x196a2d6c93f0b4f 0x133430d45578aae)) (q (w 0x17be0f382cc8b8b 0x169e14185a71495 0x14522f9c32b1311 0xaec2a9856f0256) (w 0x109e18984268c17 0x44a307c10314c9 0x63c04546258e32 0x63e15983d68117))) (q (q (w 0x1cba18dc4130635 0x126401743d785b2 0x18b623d8522805f 0x169a026c1530099) (w 0x200c00e45a78512 0x6d615b81b48ccb 0x8a2336c2b70371 0x135c39842b5856a)) (q (w 0xc7e0e1831e89af 0x199a339c4730995 0x73416642b7856e 0x168608985a08d3b) (w 0xb0215ec1c30579 0xaac35ec2b90226 0x189631284d88557 0x135a2d3c5a70225)))) (q (q (q (w 0xb4c2d044d78266 0x1b5602e833a8b43 0x15aa376c3e50e95 0x56c15a47098f12) (w 0x1c5e45784d08e17 0x20a238cc44706dd 0x1640dc4447888e 0x149426985208e3b)) (q (w 0x52619f81488e5f 0x1cc631b84cd0c71 0x1cce29384cd0a49 0x1cee0ec87910595) (w 0x1d262f484cd0bd5 0x39419184cd0ac5 0x73418f476f8e62 0xd601a80ac863f))) (q (q (w 0x2b62b184d30abd 0x1dee2f284d30bd1 0x1dfe2b284cf0abd 0x15da376c43d0dd9) (w 0x5c438947819012 0x11bc265416782ce 0x22940bd88b482e3 0x184407585da8e27)) (q (w 0x2403c47838ae2 0x222431c4785800a 0x47608e83188f0f 0x15fa18cc4fd0c91) (w 0x13fc2de44fd8e12 0x17dc11a865489ff 0x11e42f047098b9e 0x11bc26a47898b7a)))))) (q (q (q (q (q (w 0x1e5e29a85310a8a 0x1c9c2a882810bd5 0x87e10f81ca8e4f 0x1e9e08281010d5d) (w 0xd323d4c2d302b1 0x7843ce402b8056 0xa3c0a541db83b6 0x27640a541e18512)) (q (w 0x15e21a6c9bb051f 0x1d2c2bd85810ed6 0x7942cd879d02fe 0x1eae1368283050a) (w 0x1d2c2d987650ea9 0x12742be873506e6 0xa340b981db0aee 0x58c2bb847902ea))) (q (q (w 0x2d414589510ad6 0x8cc23c82290162 0x56c0b1856b0aee 0x1eac2b789510682) (w 0xa2c0ed89290a56 0xd340f087ab0296 0xa0c142879c83b7 0x7860f284f10596)) (q (w 0x1b621a6c97b0af9 0xcdc2bd45b38666 0x25dc2bc82810ed6 0x76c2a481e10ade) (w 0x7860b281ca83b7 0x1f7a0edc9d903b5 0x20c250473583f6 0x1eae1ae86b28eab)))) (q (q (q (w 0x7341de47cd9052 0x1f5614e83f48fa3 0x1f8e3a787cd1355 0x15aa3f3c8850add) (w 0xe4c172857708f2 0xb9636587e30106 0x122c041844710dd 0x111e3be86cb0dc2)) (q (w 0xc5c370c32b0e49 0x1f54223849d0ada 0x111e21a86b70db2 0x1a1c267875f12e9) (w 0x1adc2c084470af6 0x132a223c27d0a92 0x111c50183410d52 0x1adc2c0857b099e))) (q (q (w 0x111c42e834c8d0f 0xd3635b85810d0e 0x79c19d8a3f0f69 0x15bc2bf83410596) (w 0x21741a6826d0502 0x1604223857d0d0e 0xd3613e85490d6e 0x111e2bf89830595)) (q (w 0x79c19d891d0779 0x15dc1a08447039a 0x15f435b8581069a 0x1f9c2a444478ad6) (w 0x1a1c2238a588d0f 0x160413e852b046e 0x15fc1a6857708e2 0x15f435b876507ea))))) (q (q (q (q (w 0x270c2b744478ad6 0x136c1368281090a 0x1216238857d07be 0x1a1e45688c50595) (w 0xa0c46288ab0f39 0x15ec3f384830d0e 0x131c2b68447090a 0x15dc13e85490b02)) (q (w 0x1d941fa857f069a 0x15ea223c57d0d6e 0x1adc2c083410822 0x12161a6857708e2) (w 0x1dd2343ca570995 0x24942da47258656 0x19c42b6834b0906 0x15d43928573067e))) (q (q (w 0xd3413e85490db2 0x111e24284470afa 0x11c422381130d0d 0x111e1a685770682) (w 0x15cc19588210ae1 0x15dc36c85750e4a 0x10442bb4471869a 0x1adc2c0857b069a)) (q (w 0x111c23882e50682 0xd36195841c85cb 0x10461a686b50cc1 0x188a223c6890a01) (w 0x28443ce87db0256 0x1fe430586d309e2 0x1ada238c39f02da 0xe7c0aa82410056)))) (q (q (q (w 0x20c428402b8736 0x145a242c6b7072a 0x156a2b9c51d1012 0x4ac3c045759012) (w 0x4ac2b845758aea 0x1242b985750aaa 0x15a419d8485004e 0x11c6238839f0d6a)) (q (w 0xfce17e843107e5 0x12162e784ef0a21 0x13be2f2840f0bc5 0xfce0a983fd07e5) (w 0x21f21fec8410c51 0x85406c43f387e6 0x26842a840db81b6 0x1c7c397421581c6))) (q (q (w 0x8542ef4569937e 0x4ac2ae4215931a 0xfcc3e045718a3e 0xa5e0ab82970596) (w 0x17b20a4c149121d 0x25322b9c55504e6 0x1a9a2bac99f104e 0x4cc28845778266)) (q (w 0x4b42af45b58b7e 0x126c04146878af6 0x11d424e80008d13 0x1cbe11e80468d4f) (w 0x1df6089835b0995 0x17dc29081330af5 0x16d62da856a8f03 0xe4227bc07109ed))))))) (q (q (q (q (q (q (w 0x1d943de43918626 0x1ef624e83b68ecb 0x1aaa042c0850231 0x6543a580031166) (w 0x79c1f880190342 0x4741c141198e06 0x157c209854910fe 0x4fc15d832d0aaa)) (q (w 0xe3a08ec2b90eda 0x59440d413f82aa 0x5fc40242bb91e2 0x6041fb438f87aa) (w 0x1ed42b141818602 0xf56207855c8603 0x31428243018602 0x126c00043f1818e))) (q (q (w 0x270432747c188ea 0xfc402087b30c36 0x2834091812501be 0x2bc340846f0f82) (w 0x125400047d588f6 0x224c28247e388ea 0x1f9e039806d07e2 0x14c3f380cb0c35)) (q (w 0x1f04506864f0faa 0x11bc25f857f0d02 0x11d4000847b015e 0xdf418980828197) (w 0x11d4000847b015e 0xbe438c83e68fab 0xf9e41b881d05b6 0x1c664b5896911e9)))) (q (q (q (w 0xca23f3c4311015 0x2bc24d80831512 0x1fa623a800108f6 0x116c247844512bd) (w 0x11323f5c3730652 0x20a3f6c48f088a 0x1fa434087c10fd6 0x2bc23a800104a6)) (q (w 0xd1c19447e988f6 0x2bc3e080830fd2 0x1f0623a800108f6 0xd1c22d87ed06e5) (w 0x34606888128fd3 0x1f043ca82fd0915 0x1d5c21547eb8d02 0x19243e084c1096e))) (q (q (w 0x1fac22784790fc6 0x273449881248eaf 0x297428447eb80ca 0x1fa416d47ed8a36) (w 0x11d4000884504a6 0x32c3ab847b015e 0x1441b747e98236 0x32c3f4844b0886)) (q (w 0x11d400087570236 0x132028c47b015e 0xa54006404d80be 0x207c17844438522) (w 0xf6c0e5801f0322 0x1fa600889208897 0x48c37480710d61 0x1fd6368890e8fe3))))) (q (q (q (q (w 0xdf4368887b0741 0x90c11e890b0946 0x1672400c7e9136a 0x1cea2cec1a1087a) (w 0x1a8c400859d1176 0xd041be86d10596 0x8f448581d90946 0x16763f489b50486)) (q (w 0x1fa42ce824d0bc5 0x27ac38148018386 0x128c40085e503ce 0x16743f489b50386) (w 0x4661f281189003 0x200408c824d0bc9 0x26d43f484a30b3a 0x1fa208cc1c30bc6))) (q (q (w 0x734491424d859a 0x70c2f1824d0b3b 0x9342f785e4849b 0x9360e187e9136a) (w 0x128c0f3879f0e95 0x1d7412745ef845a 0x1fa414d89b50df2 0x17942ce824d0232)) (q (w 0xa6c128829f0bde 0x4642f4824d0b06 0x130c25e81c30bc6 0x4664da87e90682) (w 0x114c165424d8022 0x120c0bf890088a7 0x712261c2cd0eba 0x103c18b459d8e16)))) (q (q (q (w 0x108c0cb84ca8bdf 0x17a4327840f0386 0x1c2e0378504832f 0x19b23cfc9d90a49) (w 0x5fc4f5466d80aa 0x200e12688489003 0x16c0008a390995 0x13464f784d0900b)) (q (w 0x1264403c55700c1 0x133c35a865a9013 0x203640285b69017 0x203e40684990aad) (w 0x158240ac7070aad 0x61c13682990ec6 0x16dc2f386350c9a 0xc7a2b0c557101e))) (q (q (w 0xb2c4df86191332 0x90c11e87dd1016 0x196432685610592 0x155c40a865309a6) (w 0x201440785e70b6e 0x125c2ab431f8b6e 0xc7e18f85b7100a 0x20322b0c1610569)) (q (w 0xeea18fc31f0226 0xeee1f4816303c6 0xc24207832b0ca5 0x194a1f4c64d1012) (w 0xc243ee840f0776 0xc7c0c683b70c9a 0x194c207864c8777 0xc4025818a8b6f)))))) (q (q (q (q (q (w 0x43c12c83830332 0xa840a981688063 0x12e18f82cb0eba 0x2932087c75d0fb9) (w 0x10c48141698776 0xf940d1418b864a 0xf9419083d28333 0x18a424b85b08347)) (q (w 0x221c1f484a08643 0x201a1ddc5b70642 0xc2190c3bb0642 0x426a403184f6) (w 0xcac18483bb80b6 0xc2412a86528613 0x44c326805b0002 0xfa40ca42b98572))) (q (q (w 0xb2c0e286ab0342 0xc2618f82b90bf2 0x1b4c37285570a71 0xc240b187dd0342) (w 0x16c00082cb0eba 0xc2615c85f9063e 0x56c166822d12e5 0x174419083090afa)) (q (w 0x17e21e9c2b90bf2 0x17e449982b9021e 0xc7c1e981c50572 0xb7438d8652821f) (w 0xdec265836909a6 0x65432c854302d2 0x5540a9883f1156 0x2e41db805b0002)))) (q (q (q (w 0x1aac0e285d10afa 0xae42fc831f07a6 0x43e08783090642 0x414985570995) (w 0x134c2c4416980b6 0x5a4164823d0cb2 0x7643ee832100b6 0x79c329840f03be)) (q (w 0x43e326810f063e 0x43e08782b90bf1 0x194c48486b70cb5 0x7341dd85f903ce) (w 0x1f720b4c64d063e 0xb2c36982890df2 0xae618f82cd0eba 0x194c21984c30095))) (q (q (w 0x196c13e840d0ed6 0xc7c165826d0572 0x5640b4864d021e 0xff2000c05b0002) (w 0x43c32286350ace 0xc9c17c8619072a 0x416c80610aae 0x60878a4d0c9a)) (q (w 0x151a01ac0350245 0x1154299404b892a 0x186265805b8386 0x141a087c49b0001) (w 0xabc3a5415993b2 0x14fa0b4c1e713d6 0x133429e846b0cfa 0xabe02d85470a8a))))) (q (q (q (q (w 0xabc3ba868910bd 0xae61da8458855f 0x14fa157c32b055d 0x93419585370df6) (w 0x42a28547099a 0xb74421853e8613 0x14dc184872906de 0x14ea157c2af0656)) (q (w 0x14ea157c2af110e 0x14dc29f849b1086 0xabc1a3836f05ba 0xabe383832b0f86) (w 0x420784750995 0xabc2a0849d0a7e 0xc26298811300b6 0x1b6218fc6890001))) (q (q (w 0x103c29f4321935a 0x14fc41c8546868f 0x14cc1578541092a 0x9cc4a680010a52) (w 0x48c06f80ef0a52 0x14cc29a81130a62 0xc2c18d437b8612 0x14f434983dd036e)) (q (w 0x14bc3d18531077a 0x17c036806b0a6e 0x15041a3837b00a6 0x14d4089805b055e) (w 0x17c287812080bf 0xc2e49a852c836f 0xc6e02f850f0249 0x6dc18d801b0615)))) (q (q (q (w 0x18202fc05f0a1e 0xabc2a083470226 0x18423a853080c3 0x4cc0ac40618002) (w 0x17c29585350296 0x16c1a3879682b3 0x27520dbc2af0a82 0x6dc0258275075a)) (q (w 0x18429985350226 0xda025c30902b2 0x16c1578541068e 0x14c401bc54508de) (w 0x8f450c88e080b7 0x1d3c344854d14fa 0x16c02582af098a 0x88419c405b8932))) (q (q (w 0x1cd42a3406194fa 0x1b6435b85290a76 0x4030833313b2 0x16c29985310d12) (w 0xdc157874f055e 0x3b40a240378a62 0x125400040ed81de 0x144402b85c282b3)) (q (w 0x6de11683e280af 0x8862a080b70b9d 0x10d416683c70591 0xabe0898245053a) (w 0x1c9437580b7015d 0x19040b081a90d46 0xedc1578a910a7e 0xa7421a81fb110e))))))))) (q (q (q (q (q (q (q (q (w 0x17340d784b707de 0x1c1c51342af8c96 0x178c1578777099a 0x11a184c64b035e) (w 0xd2c24189851276 0x126432884cd0c9e 0xc26089864b0612 0x147c02c89810d05)) (q (w 0xb24149898503da 0x185434e82cd09ca 0x194421185dd0d6a 0x24ea02cc113099e) (w 0x12642f18059052e 0x194421185dd0226 0x11fa02cc309099e 0x164122816d0056))) (q (q (w 0x108c26785dd0ca2 0x1660d781130612 0x48c479801700f5 0x25c06641ed8242) (w 0x3360f682ad148a 0x1640c387070ef5 0x41d180ae8613 0xbf417c87151082)) (q (w 0xe541cd86b70bbe 0x61c18486b50bb6 0x1872184c49900b2 0x1d34166430b8b8a) (w 0x218dc11303de 0x221c24e87310746 0x26a21a3c32b0616 0x44c11e87b10792)))) (q (q (q (w 0xdec2a6811286f7 0xa7421a81130906 0xdec397898886f7 0xa7421a83b71522) (w 0x1640d7831b068e 0xcac08984830612 0x1dd4344885c8637 0x10c424380d0868f)) (q (w 0x16b42d3875d0592 0x1dd21bdc1130906 0x1f0c1ae837b145e 0xc6c0578331068e) (w 0xc240d781130656 0x153450c86248637 0x1d3c344837b94fa 0xe8e26c8113015e))) (q (q (w 0xdee26c837b0225 0xeb629384cf0a41 0x57c0fe81f90309 0x12dc114822702ba) (w 0x1824110815d897a 0x5720afc4cf0c76 0x18fc3068547016e 0x133c2e7415d82be)) (q (w 0x9140ae415f8baa 0x44c000854d045a 0x12740af83a309b2 0x57618480590636) (w 0xa740c2c4350941 0x133c2f2888703f3 0xc240ae8a270e92 0x202cc059030e))))) (q (q (q (q (w 0x133c2bd415d893a 0x2cc02d41878b02 0x134c2e9405b816a 0x125410240b58b9e) (w 0xb24106849903fb 0x63c4d442218226 0x25a42d68a91031f 0x1640d7820d09e6)) (q (w 0x44c0f581ef039a 0x175426685d2844f 0x88411382c88613 0x2cc01b42218226) (w 0x12f425c8666844f 0x1114361868a8637 0x83413381ce8747 0xc6c0c3819f0746))) (q (q (w 0xb2431281e9075a 0x88402c81cd0226 0x12544f78204833f 0x199c2b442678226) (w 0xb241068177078a 0x12f425c82670cd6 0x8840e680590226 0x8860cf8499033e)) (q (w 0x88416484990745 0x44c165819f0226 0x274422483b6833f 0xa240fe42219522) (w 0x99e107811303fb 0x57c08981b70599 0x4841b980af030e 0x80c04c809d0142)))) (q (q (q (w 0x67c0fb826704be 0x6de133819e813b 0x136412fc4c50225 0x2740d281b70d72) (w 0x158204ec19f041e 0x1e744d4805b045a 0x21641668121116e 0xa1412e80990696)) (q (w 0xedc10282071522 0x44c25b829d086a 0x2740cf820f035e 0xa144fa874880b7) (w 0x7dc02c81130b5a 0x16c0cf820f04da 0x44c40082cc80b7 0x16e04e805b033e))) (q (q (w 0x13cc2d68221031d 0x73416281a503de 0x1640d7811300b6 0x7f404e819f041e) (w 0x16e0cf820f0226 0x21643ae83890b59 0x2661e081131156 0x27612782510e99)) (q (w 0x63e52e832b0b85 0x22c4443854f0b8e 0xa7412182af13ee 0x9b42118059013a) (w 0x1d2204ec2130226 0x26404e888703f2 0x1e7204cc113059a 0x48a04ec4b90cda)))))) (q (q (q (q (q (w 0x2740dc805304ca 0x90c45b87db02c2 0xa0c14284bd0972 0x44c02c8099059a) (w 0xcac38e830a8133 0x264184873302c2 0x26602c84bd0972 0x27632484cd0c8d)) (q (w 0x44c14285a7145e 0x26a44b48a90833f 0xa14141819f0696 0x27dc2e5419f8226) (w 0x10d41db8a910bc2 0x67c1368059053a 0x9620dbc1af0132 0x6e63a488870ede))) (q (q (w 0x6e414882950b59 0x67c0db809d145e 0x1640d781130132 0x44a04cc33704da) (w 0x26604c809d8596 0x156c52e832b0c25 0x19042f082c90522 0x7ac0f789a9047a)) (q (w 0x10d41db8a910132 0x11c0d78113053a 0x26a411e88870ea6 0xedc54881eb03de) (w 0x2640d7829d086a 0x63c2a740478226 0xb2414182910b7a 0x13cc443823d0ea6)))) (q (q (q (w 0x26402381610b9a 0xa7421a83b71522 0x12e40d981af0226 0x16404c81cd097a) (w 0x12f425c86c4808f 0x7c43998059039a 0x26602381130132 0x11c04c832b0615)) (q (w 0x12e41ff40478e0e 0x1944267864a8133 0x18943ff86b882c3 0x63e08982850506) (w 0xc1c3c384cf0c65 0x1ad40c3419f82c2 0x15435a83ac8367 0x61a024c0490366))) (q (q (w 0x123a02ac3ad00aa 0x1ae416481b38436 0x6e608981b78c4a 0x5de0bb83f303e5) (w 0x7ae28988eb056d 0x5b404e81770591 0x5de02381af0226 0x75435a8a5f0b85)) (q (w 0x173c2de816d0a22 0x5dc14480470b9a 0x91424941f98226 0x1adc03082fd019a) (w 0xa2424a83950966 0x33635a81130532 0x25e42b68049131d 0x11c0d780cd0af2))))) (q (q (q (q (w 0x12608981770512 0x7e4136805913ed 0x3360bb84950002 0x11c02c84b903d5) (w 0x33408981770512 0x18ba024c16d0092 0x2b412d80e5092e 0x12643bd81fb00b2)) (q (w 0x11c02480b502b2 0xecc2f24049873e 0x2d608d86570e8a 0x2d426787ef0bd5) (w 0x9b414a82850efe 0x1d7413082cb0d72 0x58426c80590226 0xb4205ac0470092))) (q (q (w 0xeb44c7805d065a 0x16425e84b90cce 0x734023804902c2 0x1894164405d816a) (w 0x33608981e9031e 0x15606680550369 0x16425c805d0bd6 0x73408d80470092)) (q (w 0x1542f240cd816a 0x12e406684cf00ba 0x46c023804900b2 0x11fa02ac0b5039a) (w 0x136404081af04be 0x17608980470092 0xe743598a6105a1 0x189414a82cb039a)))) (q (q (q (w 0x16408984bd00ba 0x18ca02ec0470092 0xc8c12c40b59172 0x2d42f240cd8bd6) (w 0x1743bf8161099e 0x33405ac0470092 0x1894142826d00b2 0x11c024805d0226)) (q (w 0x1b6417e80ce819b 0x136402e80cd019f 0x1362066c0470092 0x11c024805d019e) (w 0xc443c58324819f 0xae422c83cb10da 0x2bc28680010916 0xd842f583230c72))) (q (q (w 0xe8405a833907ae 0x12f425c80cf0d46 0x1540c3805b00b2 0x11c02e84d90102) (w 0x33416581cd0092 0xbb41c6405b8226 0x40c0a784d906f6 0x3fc24e86a30716)) (q (w 0x134402d849f039e 0x44c312823d019a 0x12402a818709b2 0x136202dc05d008e) (w 0x11c02d847f098a 0x1240898081035e 0x1760dc84d880b7 0x48a040c049008e))))))) (q (q (q (q (q (q (w 0x18ca05ac7cf021a 0x26421285e50416 0x67c05a80530c42 0xccc19686d905a2) (w 0x7a450c8245009a 0x16425e808109ca 0x27643bf811302c2 0x1540c3805b075a)) (q (w 0x1a34024804709b2 0x1364089805b075a 0x1392023c0470092 0xb32024c5ad049e) (w 0x7bc455404d9516 0xc1c35985b880ab 0xe7c05680e50706 0x177424c877b0736))) (q (q (w 0x2740f384970c5e 0x44c25e80470676 0x16e113899c80b3 0x25bc4f8839f0c45) (w 0x12f4023833b00b2 0x1b4c08940818226 0x26625e80470676 0x3942868377015d)) (q (w 0x243c0408395143a 0x125411e80010932 0xcec4b780990592 0x44c02c84bd008e) (w 0x1be416640598962 0x11c19d84d903ce 0x20602c8113097a 0x26616584c313d5)))) (q (q (q (w 0x13640f388ab02d1 0x44c25e80470676 0x5d44b140ad80b2 0x79c04080ad02fe) (w 0xcec02c84d90226 0x122040c4bd008e 0x16426c81e70eba 0x44c25e80470676)) (q (w 0x6ac04e40498102 0x16426c81e70b5a 0x44c25e80470676 0x116400040ad8102) (w 0x1e144d8820303f6 0x26841f6832b0f86 0x27ec463873b066e 0x2b439886d10342))) (q (q (w 0x221c3a4826d0b5a 0x12422982cb0eba 0x44c0f383090236 0x11c19d805909b2) (w 0x50a056c081097a 0x22c45181c50176 0x221c1d089070342 0xcdc0d489110b5a)) (q (w 0xfd404e875d0092 0x13640f38081015a 0x44c25e80470676 0x44c42c804980b2) (w 0x8644888a4e8103 0x7940c386b91272 0x2040f381df03b2 0x12f4023833b048a))))) (q (q (q (q (w 0x20602480590226 0xb2410d848f0091 0x76402e409d8226 0x11c19d81e703be) (w 0x17602c8113097a 0x2b625e80470fa5 0x12f40af84b70ee5 0x2c4066c1c500b2)) (q (w 0x11c19d82cd045a 0x332067c113097a 0x27c1b980af016e 0x1ac0a780cf0242) (w 0x8b431280ad00e2 0x1c840af8187059a 0x44c25e80470676 0x20602e808100b2))) (q (q (w 0xd2c217843d0031 0x44c056c2cd0596 0xcec040805d0092 0x2b202ec4bd008e) (w 0x12f4023833b03ce 0x1672040c0490226 0xb3442c822d00b6 0x12f4023833b096e)) (q (w 0x57c02e80490226 0x6da02dc0590102 0x77c040805903b2 0x11c19d811300b6) (w 0x27fa02dc049097a 0x189416681df013a 0x12f4023833b0342 0x134402c805b0226)))) (q (q (q (w 0x16602d80490226 0xb3416581a1085d 0x44c0f3805b0092 0x16425e80470676) (w 0x11c1c0833a808f 0x16602380888093 0x16e32a82550c9d 0x8a40ad81c503ce)) (q (w 0x17602385d308f6 0x1c0a040c8d5043d 0x1952044c5191496 0x8b4327808904aa) (w 0x11c2e9847b00ba 0x1414020889a80bb 0x172044c87305d2 0x17604480af04d2))) (q (q (w 0x17403a81650d75 0x105c327405d8682 0x11c189801d0996 0x4ac1968524813b) (w 0x288c04e40ad8ac6 0xcac32a40cd8782 0x132c327840f019f 0x33432388730cfe)) (q (w 0x3360238313003a 0xcfc046827f03fd 0xdac1608231045e 0xad402e85fb0456) (w 0x19fc0ad82dd0172 0x158c0e583250ba6 0x10431580ad0c6e 0x15fc08580f900de)))))) (q (q (q (q (q (w 0x12ec53385050112 0x74129859f0c7a 0x11c2ca81cd0626 0xc4c00e877080bb) (w 0x11c52585fb04da 0x18dc21c87be8113 0x8ac24c849f0cba 0xfe40e2856302b6)) (q (w 0xaac24e81cd0002 0x174c04480770afe 0x17ec1368313003a 0x2782044c0471496) (w 0x103c32a822b03ba 0x11c189801d0996 0x193c2e98201127e 0x204044826b03ee))) (q (q (w 0x7dc2e98313003a 0x1102040c08904d6 0x191a03ac07514d6 0x17444f84bb013a) (w 0x2040668595037e 0x110438581ca80bb 0x17604080cd00ba 0xc4c00e810709d5)) (q (w 0x11c0e2817b03c6 0x12643a5805a8103 0x1e4c04081bf02ea 0x11c189801d02a6) (w 0x206023839080b7 0x18ac05680b900b9 0x240c49f82e90516 0x22624f805b0f22)))) (q (q (q (w 0x18ac2a283b10651 0x195402e80b90166 0x204292840f0266 0x17ec2e9808900d2) (w 0x193c004805b1496 0x2b2040c09d0c8e 0x17ec02e81330f3e 0x24fc31588350172)) (q (w 0x232c05082010ff6 0x191c040826b0ba6 0x24002805b013a 0xf8c315405d819a) (w 0x92c0ec80190ff6 0x28410085d3127e 0x2400281f71196 0x84c1254081845a))) (q (q (w 0x174040826b1496 0x15fa02dc0cd00b6 0x16e066805b0d36 0x33a02ec0750a09) (w 0x1744e581cd1212 0x126432e864f00b6 0x1274234405b893e 0x132a02dc05b00bb)) (q (w 0x20602e8075808e 0x282a044c0471005 0x193c2e980cb093e 0x1dc30d811b0022) (w 0x11c3e5408d808e 0x1e640088080813b 0x2b633e86468103 0x2b2066c0b90ba5))))) (q (q (q (q (w 0x193c066862b11c6 0x704046857f0022 0xedc02e808100b6 0xdaa056c047093a) (w 0x18ac31b833f125e 0x191c000849f11c6 0xedc327805d082e 0x2b402d81c1093a)) (q (w 0x4402e84cb0102 0x1aa41f0405b808e 0x2b6196860a80bb 0x15bc070894d0b7d) (w 0x182c0b685fd04f6 0x16cc04140cd8aa6 0x436480cf865a 0x17b2066c60b019a))) (q (q (w 0x17dc2658413015a 0x42e023831681c3 0x182c085832d06b5 0x33c36540cd819a) (w 0x16cc096811c8227 0x2462089c60b0226 0x15e2089c113019a 0x15ec0b68581105e)) (q (w 0x47630585490ade 0x6041fb817f01b9 0x5861c285ec82bf 0x4b434383d50995) (w 0xd0408e80e1008e 0x182c19b80470226 0x44e023818881c3 0x17aa01ec0470079)))) (q (q (q (w 0x4660e189130232 0x175a08ec0470f71 0x138c2eb40cd819a 0x192c495863282d3) (w 0x10b20bac0470682 0x141a0bbc0470826 0x14aa098c50b0262 0x4c6098813b0266)) (q (w 0xeba0bdc2751299 0x11c2f7417f808e 0x61e3eb81bc8303 0x5c20c4c04709c1) (w 0x117c0004171808e 0x67e2268000831f 0xb0a0d5c435076d 0x10d41ab41b5808e))) (q (q (w 0x6e61a88000836f 0x12a20e7c0470959 0x11c25541e3808e 0x7e621a820483d7) (w 0xafa0fec45b0001 0x10d437f41ff808e 0x81621a88408407 0x2122103c0470ed1)) (q (w 0x11c4084219808e 0x87e02387ba8437 0x1f1a110c0470ebd 0x10d44294227808e) (w 0x92e21a8864845f 0x1532128c43510a1 0x10d44334255886a 0x97e02387e484bb)))))))) (q (q (q (q (q (q (q (w 0x19da132c43510b5 0x10d44a44267886a 0xa2602383fa84ff 0xb5214cc0470f91) (w 0x11c334429d808e 0xabe21a8a008557 0x29f215ac4350ff9 0x29e400042b7886a)) (q (w 0xb0621a8468857f 0xaf2041c0830001 0x10d41c642bd808e 0xb1602386728587) (w 0x6b2168c04705f5 0x11c01941ad886a 0xb5621a84668067 0x16aa176c047095d))) (q (q (w 0x11c4f642fb808e 0xc2e27380008613 0x15da188c0470b31 0x10d442e4317808e) (w 0xc8e02387648637 0x2192c4350811 0x10d4186432987ce 0x11e0238216861b)) (q (w 0x210bc2b90001 0x10d403042b98642 0xc8621a888e80c3 0x2067c0cf0001) (w 0x384000435188ba 0x38634885148003 0xfbc0f386ed0e05 0x49c010837486af)))) (q (q (q (w 0x9342e44021818e 0x1c401041278b0e 0xa9e15382d28043 0x26624c81e70131) (w 0x1752169c66100e9 0x5c21b5c5c7049a 0x4441686cd077e 0x48c0358077011a)) (q (w 0xc7a046c0990042 0x1d215bc9c7056e 0xadc046437788ea 0x23634d80990932) (w 0x11d404484990d59 0x152c37988a906f7 0x840818a710b1a 0x2360ae808d01fe))) (q (q (w 0x5721c0ca0500e9 0x16342a588a906f6 0x3fc08186f314e2 0xa9c04e437b8042) (w 0x84538858d011a 0x1a9c41680210a96 0x23441686cc811b 0xdec37440218042)) (q (w 0x1f9c2fb40218042 0x2362fa835b081e 0x175c0fa87eb09c5 0x55c0aa80030042) (w 0x9ec144825886f7 0x84179425981ca 0xbce195835a8513 0x175c028837b0512))))) (q (q (q (q (w 0x22c4b4437b8042 0x23417485f70e36 0xdec144835b081e 0x17d401085d700a2) (w 0x17dc202817c811b 0x67408783290be2 0x17b4115822903f6 0x60c021815b0f66)) (q (w 0x30404681c70392 0x1442fe89210162 0x1ac2fa80210bae 0x17b404485f08087) (w 0x10c37a88ed020a 0x842eb80510bfa 0x23b43be40438bea 0x1444908043061e))) (q (q (w 0x1d2021c0210bae 0x2484028804314d2 0xaf2021c0210bae 0x14044e380c9039a) (w 0x17c09b89a30466 0x30406280210b46 0x1fac007405f818e 0x17c419850f0276)) (q (w 0x7d202fc0c5018e 0x53c0a685950352 0x1ac032890d01da 0x23fc46f408d80e2) (w 0x1c40468373013e 0x17c090812500d6 0x176c20c85e280bf 0x27e0d68812811b)))) (q (q (q (w 0x32647a81bb0331 0x16ba076c2c100e9 0x5f62dd833b049a 0x5620ccc4a50c61) (w 0x70c0cc819d86ee 0x171c24b84990bbe 0xa9403a41ad892e 0x9362c183408453)) (q (w 0x2ba144c74100e9 0x127c2de42bd858a 0x100c03a430f84f6 0x5b411784708653) (w 0xe5435b86b5063e 0xdc404a83a686f7 0xe6c17c82ff0d3e 0x256060839f0d6e))) (q (q (w 0xccc288437b86f6 0x1adc1cf854f026a 0xb140ac43838a62 0x1b7c19885cf0826) (w 0x2bc25184030d6e 0x19fa1bdc38306f6 0x230406e438381d2 0x1d2043c1e9010e)) (q (w 0x17320f4c4130706 0xe162e783838ed6 0xdec2ea8389866e 0xd621c5c2cb04da) (w 0xdec2ea85c10b0a 0x8240f885cf039a 0xe2c0f285a5128e 0x136c08741f18ba6)))))) (q (q (q (q (q (w 0x17542e98209861e 0x61c2a781f106f6 0xbd20c3c38b128e 0x1c8c17f802d0026) (w 0x16920f8c179048a 0xbd61bd81d90cf2 0x16f406f837b0cf1 0xbd40e385a50206)) (q (w 0x5e401687231182 0x16f401f80df017e 0x254c08286a30206 0x144409a8531024a) (w 0x153c1bd8123030e 0x1a9401e85c2805b 0x254c05d80bf00da 0x100c1be83a11146))) (q (q (w 0xb40bc801306f6 0x4d429881f10cfe 0xf62a781870a22 0x175401e82090b8d) (w 0x14c40f885d306f6 0x153c0c38511026a 0x30404d8698807b 0x1c8c11d803d06ca)) (q (w 0x14c401681790026 0x153c0c38511026a 0x286426385bc8027 0xb3412288c10ba6) (w 0x33c0de8363010e 0x173a016c37b0baa 0xcdc1b085c303d2 0xb420181bd065a)))) (q (q (q (w 0x4a4298812b0a22 0x4e009856b0a9e 0xdec2ea82810711 0x4c2df81390a22) (w 0xb64ec80138a9e 0xf62e684050611 0x173c19381d70b86 0x17542df81a904fa)) (q (w 0xb4288801306f6 0x16940ea803c807f 0xbfc06e88c10da2 0xdec2ea85cf0672) (w 0xb4288803f0026 0x23dc00981a90b86 0x484088803f8026 0x173a043c01312a6))) (q (q (w 0x17540e881a9007a 0x1694016851106f6 0x16fa01ec0131066 0x34c06a803d0e46) (w 0x4c04380ef0242 0x11201ec5c3007e 0x1bdc03e85bd0606 0x1ec438b85c70da2)) (q (w 0x45c08a8111072e 0xfc05280a902f2 0x4c01e856b0b6a 0x230c0114045805a) (w 0x1b442d2807d03aa 0xbe417f88c101aa 0x100c08b827d0592 0x173c20985b500ae))))) (q (q (q (q (w 0x170c01e856b0352 0x114366802d0a22 0x8e009803f014a 0x8c00988fb007d) (w 0x175409e85cc8047 0x144409d85bf06f6 0x14c4009827d0666 0x6a400940238046)) (q (w 0x4c01185ce8027 0x19fc16080828027 0x173c2e1841300ea 0xe5c1ce87c3064e) (w 0x1732011c40304fa 0x173c1cf85d5094e 0xbf4245844f0352 0x1732011c02304fa))) (q (q (w 0x172c2018381082e 0x11cc18680ae805b 0x2244016c02d0652 0xb6016889d0656) (w 0x20a01ec1590ba9 0x1f0450b403f872e 0x15e09c800e808b 0x178a03ec251013d)) (q (w 0x21e2ae85f505f6 0x91a04dca5b1299 0x105c03a409f8386 0x90400540a98b96) (w 0xccc28a40bb8476 0x154c29a86b7026a 0x5b426440d3873e 0x14ea069c39f01a6)))) (q (q (q (w 0x35628d8559026a 0x9c24c88790a25 0x35435b8251026a 0x94206ec39f072a) (w 0x1232088c6b7072a 0xb242b184b307d6 0x10444cf822d046e 0x2dc2a881c306ee)) (q (w 0x1adc08880270932 0x5b4069837b01ba 0x19c429940d3873e 0x14a40138499067e) (w 0x5b406a80d3006e 0xa22069c395073e 0x35638f86d3136a 0x3761bd82b30339))) (q (q (w 0x7ca088c1ef0be5 0x37421081110056 0x1f8c50880d5035e 0x261206ec0d306f6) (w 0x242c4e28075081e 0x3742cb84f103ce 0xdec3f18a1101aa 0xf6448740dd81a6)) (q (w 0x22ac1368a1d0c46 0x284406a80dd0596 0x34c1ca837b0fc6 0xdec3f180d50876) (w 0xb1206ac0d30946 0x9c35a8331077e 0xb6c1bd82a7012a 0x256069839b01aa))))))) (w 0x1c7c36986b50091 0x182c1bd834108ea 0x49812a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,864778000343646241),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1531967),(9,442401),(10,14362820694),(12,1035924683063902376),(13,14429577351),(14,639039),(16,118210050777247),(17,1286198),(19,14362001441),(21,139101174309017),(22,10537033782),(23,1121528813870080169),(24,20771337594885960971531602900782628881),(25,292764765258981393),(26,465519862299957406928664150155),(27,14429650968),(30,8322433078),(31,118211325698162),(33,76170259600460679507083319),(34,1117025211222253623),(35,64878367195183),(36,9334831709804139798561),(37,118210386133016),(38,7121235909212182601750),(39,98966516703378),(40,87419160846391),(42,132504104542361),(43,44131105699797613446176797),(44,136353804042302),(45,1116995523670302840),(46,1080969474289352734),(47,623986766646973886522093658145),(48,9187559530829251215475),(49,102815008792711),(58,7919747134),(62,8486484176836889264243),(63,117658348617879),(64,136353267802232),(65,119861197521010),(66,6936772995170834743441),(67,7084387479604179697696),(68,563014831788744783),(69,1085463729074856075),(70,113262180819002),(72,92369648296083),(74,9334768659409356611617),(76,132504104689839),(77,65892287042749350055206967),(78,64878367334462),(79,139103656788031),(84,1035892792662409270),(86,932350686586437665),(87,1753174),(90,8043618173089699971210),(93,869296444452053131),(100,76171514199764864320528555),(101,136347428249630),(102,7084387480707046834209),(103,14429593714),(104,126458267320526),(105,139098422403105),(109,99516071198856),(112,1116998270368292880),(115,1382809557453466362643725646629494470992003106),(116,136905573802137),(118,136347160264766),(125,707150362641645626),(126,963857741633405062),(131,127558852501670),(133,7919747131),(135,1794162),(137,4612185976816005513242),(140,138553096355903),(142,60478978506807),(143,85222285762590),(147,138553096405055),(152,711652313672458273),(159,1080969475833340048),(160,837766299459616934),(161,91819019944070),(162,94018043199622),(163,98416089710726),(164,460568102622480749896846204959),(165,864778000343957537),(166,92918531571846),(167,95117554827398),(168,99515601338502),(172,2072690),(174,1532018),(175,9150666052577034182804),(176,7600923335263932129311),(179,9298244507665081622662),(180,9298239982625782726720),(181,126455515504774),(182,2072721),(183,9298086840439994327101),(184,66527835963447),(186,72543592668925858406916175),(187,62129386938416),(188,12953395353),(189,4612203968122623287322),(190,138553096257582),(191,7919747103),(192,64878770217019),(194,138553096355955),(196,1035941171912228911),(197,981898531509198990),(199,134704470073458),(201,95669055742090),(202,102266125508746),(203,9150422798818159280241),(204,131956025974874),(205,59927343505434),(207,1099002567986659442),(209,9187564043226314301583),(211,4464404833902378016800),(212,1974429),(213,1859699),(214,16980508762),(217,136901882740917),(218,292768064398032928),(219,981901281160478835),(220,118211661160562),(222,1736849),(225,516155),(231,8389492796),(237,6899870500373311791134),(240,1040427732599685255),(241,68727262249020),(245,8389558332),(246,64685132191654785854931088),(252,102266662445171),(254,136905641074802),(255,292768064666533920),(257,1116998268691046464),(258,981902930495455347),(259,68727261847581),(261,50032745603101),(266,8043618172539943247899),(267,126458132840562),(268,531483586009358398),(269,544999332425162777),(271,563013181447299101),(272,68726724976669),(273,1121523863450353816),(275,66528171900990),(276,131956831338558),(279,1040451375120064627),(284,4243043903368260198426),(287,1121498023584948377),(292,1121502422705283248),(293,138555176853619),(294,14429921343),(296,119861197480051),(298,1135044008248541299),(299,562982392370028573),(300,563008783400787997),(301,32438948806682),(302,1135041810500395123),(303,292766414593564689),(304,136902151110825),(306,138555177107571),(307,14161240179),(315,76171477090079192420417688),(318,1638557),(319,9297807598024261525520),(327,864778000075464737),(331,139101174341784),(332,64878367170607),(333,12416393279),(334,9150296665039216836638),(335,9150548933144977547322),(338,16108011631),(340,113262583529519),(341,292764765259038737),(342,981886983818403975),(343,810742502201942131),(344,7121294485151041167390),(346,1117005965272440910),(347,623997044287508211777196515482),(348,14698602610),(349,9150666051479267565703),(350,117655462592574),(351,118211392749682),(352,16643973235),(353,9298280541413661278323),(354,63229301284926),(360,292764215570325529),(361,1080990368231505982),(362,1135041810433212531),(363,277331515939597768003812868140),(367,409872651033993247),(370,13423067166),(371,968389382095683719),(373,118211392823431),(374,292766415130451997),(375,1040455773166362759),(376,8523413693231168536710),(377,132504036958272),(379,16643973226),(381,292766415130460189),(384,74959156763271189135605788),(389,136905372786802),(390,127008022700147),(392,126457662586942),(395,4169256927623446257681),(396,138553901154423),(397,1135044011470151795),(398,4058639521273291726862),(399,14430093426),(400,127006881923187),(401,5111781307898770825907512585682974),(402,116010557792371),(410,1044962122311319758),(413,11677450286),(416,1294399),(417,544971292731129894),(419,9298280541962410508488),(420,932332544376094855),(421,136905372475561),(422,16175120495),(423,14430044295),(424,136901345615986),(425,1117005970171084857),(426,119861130453138),(427,9187564043224099520687),(429,113262583472192),(435,4243161012903638130719),(436,531473140380385302),(437,138553095348278),(438,14430134422),(443,63229301080119),(447,927828395126644818),(448,126451555614782),(449,68727060529206),(450,131949784432694),(455,9150666051479267647654),(460,14698479773),(466,9298239937540302225456),(468,119860592762970),(469,76169189473097531070529568),(472,118211795427475),(476,50032745603103),(479,16107815023),(481,113810125045905),(490,85769491177500),(491,1121528263040737487),(497,391843957598208031),(503,16980582641),(504,9150553421901131235448),(512,7084337941660231131200),(515,113811198828691),(517,118208171483271),(526,15436726383),(531,16107036751),(532,101716906614955),(533,15436013674),(535,9187347845152077373612),(542,1121528813870096557),(543,4280162589091381600311),(545,869298643206906003),(546,102266997989527),(547,47153494062834282639138847),(549,4685796229607872440474244247380110),(555,106115355795602),(561,139104932528309),(568,1139537160166309921),(571,15436791927),(575,8855306451275415355536),(577,132504104689837),(578,8855085723760007233567),(580,75264524642109967228846280),(595,68727262290027),(602,644071375254192175),(608,131956831346800),(610,16711688361),(611,563016481592795165),(612,702645114417717281),(618,64878568546366),(619,508942495779119121),(621,68727597850684),(622,9298028306845622304814),(623,1121524407836917814),(625,9298239982623768707131),(628,711649014735487006),(630,136902151102633),(631,131953878491194),(632,106114617516185),(634,106115490029747),(635,1040428282691182727),(636,864776897475911711),(637,1080944184179867760),(638,1116998271307816990),(639,1116998273186873401),(640,702641815480746012),(641,113259899117592),(642,1116972981198831736),(646,63228026216474),(647,968361341193633816),(657,4353823459647710224415),(677,80273610948714),(691,481941791085092943),(696,702640713820807199),(697,7600923335263932358715),(698,58337164568266199873568790),(709,9297996744809893019696),(710,927821796849270862),(711,98967590625448),(712,1135006073687965820),(713,981864992377716826),(714,792729753094414482),(717,106115221545105),(720,136352327647296),(729,1794193),(773,864778000343892001),(775,842260551895662620),(783,981902372550991895),(785,810742502202245148),(790,391858252256043039),(815,1121523858953216060),(817,869295894897729693),(818,463919145969770518),(823,1134969235685474358),(826,508942495779250208),(829,131955220668463),(831,16644751479),(832,16644882551),(834,7637848342013284106256),(835,8855148809891133005857),(839,105561438502976),(842,118208171548814),(843,118208171557017),(845,113811198828698),(848,138546048892982),(849,138553096478876),(852,131951999442974),(854,1134987379708313724),(855,864771402066083904),(856,837749804301860922),(857,1736911),(858,2072783),(859,2072776),(862,292768064666468384),(863,64986662602727998372716577),(864,851283146326794409),(867,136353267245134),(868,117660630048832),(870,80273610948662),(871,12483674175),(872,106114617548957),(873,139101174358189),(874,783669770032766991),(875,8523233528353272463529),(876,1794248),(877,113812004135051),(878,13892550710),(880,132501755256862),(881,12483543103),(883,1080977170870689822),(884,96217939001483),(887,102815008759955),(888,7084265876919165763648),(889,842260551895662682),(891,6936818043812565958802),(892,102266997956777),(894,932341340804694166),(896,136352327721024),(898,120410952949907),(899,2072817),(900,1117024661869035577),(902,475412500584538248063121621023),(903,6936818043812565958807),(904,138546787516494),(905,1040455770481967273),(908,9187564043223227007144),(911,139104395731117),(913,106115221364872),(915,1135009371148263485),(917,86869405491230),(918,1134992875118403645),(919,136902151200949),(923,842269899086766219),(924,932347939015483531),(925,106114617548942),(926,7600900817820719300686),(927,16107036775),(928,16107552879),(929,102815008792726),(931,842269349062525062),(936,8892118868581690892434),(938,1135026967294886074),(939,126451823632439),(940,8855419025868774957083),(941,9298010295746184970396),(942,12953493680),(944,74962256122560483270262928),(947,1116998267818156087),(949,68727060914236),(950,1085454382084399137),(954,126458267287752),(956,4464643520833666670617),(960,8855301933380123099169),(961,8043708259925788049435),(964,126456320417850),(966,136349911801884),(967,4353823445353052389407),(968,103915594293390),(970,1121530463741853896),(972,136353267253359),(973,1794255),(974,810742502202261534),(976,138552290541679),(978,16443457692),(979,8080538682834816122944),(980,105561036013632),(981,1728719),(982,14429634705),(983,16711868623),(984,98967590600758),(985,1040449725315760270),(986,563016481593212990),(987,7084252354570109820987),(990,1859771),(991,50033282244637),(992,132499137585207),(993,1974484),(994,87421510361227),(998,15503909071),(1000,797193762584780814),(1002,65427049406519),(1004,981897978933854239),(1005,810742502202146832),(1007,562999985160208413),(1008,127008022716551),(1012,1572927),(1014,65892213201725462917111824),(1016,6862977012776253407290),(1017,1040455772629491847),(1018,58337533795945429102469178),(1019,481935193209561117),(1020,711654513233231905),(1033,1035946125889749192),(1035,13825335343),(1037,74962256293718159898493070),(1038,136905574195431),(1046,118210050646163),(1047,563012083009462301),(1049,96217939026059),(1054,118211594150041),(1055,1121523315976298665),(1057,58829979639878),(1061,127008761258150),(1062,8855121781696299016225),(1066,1044962122310992040),(1067,1121523315976560841),(1073,136904768495769),(1076,1135044011469906035),(1077,118210788909194),(1078,113812742332555),(1080,1040449725315235974),(1083,2039992),(1089,4353949547791886106646),(1091,1974491),(1093,517963990765748250),(1094,96217938968721),(1096,13825335350),(1098,1139516820946280621),(1100,1085463729074946190),(1102,16107036726),(1104,837765749099577482),(1107,102815008792718),(1108,842260551895662646),(1109,106114684625049),(1111,106115020071065),(1119,9150666051479267893455),(1125,98416425255046),(1126,8486340039654755123334),(1128,837765749099683982),(1129,4612194960923368357905),(1130,6161743979463571816470),(1131,788210208669253766),(1136,810742502202212376),(1137,1040455773166624934),(1138,120407194738827),(1140,8523413693780991524998),(1144,127008760782983),(1146,1121528813870399654),(1147,1695901),(1150,91819892392071),(1152,810744701695393960),(1153,981898531508961418),(1157,837768498281513023),(1158,118208171581587),(1160,96217938993287),(1162,120407194804371),(1163,6863022060318875836588),(1170,9187347845151808798750),(1175,127008760971335),(1178,118207903088787),(1179,14429708435),(1182,1121514518809747640),(1186,14429708423),(1189,6936818046562083356826),(1190,517946946456313882),(1198,1121523863517593781),(1203,7121294495597609738408),(1205,98967590600871),(1215,932347937874485393),(1216,136904701386921),(1217,103912238424179),(1218,98967590600810),(1219,44131105699797613446176793),(1221,15435948079),(1226,481935193209790495),(1227,96768767647783),(1231,517946396499173398),(1245,106115489980561),(1248,58829979639834),(1250,1080962878159519856),(1251,96217939001489),(1252,4612230989720387510304),(1258,562985691509096480),(1260,1286289),(1263,563012083009413149),(1267,4169256928722756698144),(1272,139104932602037),(1276,4612203964823819771933),(1277,132506721984685),(1282,15436013683),(1286,136354072551514),(1290,1117010364996706320),(1291,136351925067834),(1292,106115422855313),(1294,981883686357368922),(1295,6641602578038712574000),(1298,1080990362393010288),(1303,1135039612752240809),(1304,72541305124040277894774815),(1306,132504104575133),(1310,563012083009314833),(1316,8855148809893817745441),(1319,6789158507985086054534),(1320,869291496851210408),(1325,981871590654828571),(1326,481935193209790493),(1336,7637740263871517638790),(1350,4243016880121228550169),(1352,9298280541963484414126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec3ce81491439 0x8bc01384990e46 0xac1ca82ff08e2 0x12404a860b01a6) (w 0x1260b6802b8d6e 0x2562d484210f51 0x11d408787d50be1 0x1bc420085bf012a)) (q (w 0x35624f86ce812b 0x152a06ec20f03f1 0xacc1b541118112 0x45e228821a822b) (w 0x1d4209ec4130b9d 0x1e002800702ca 0xbc20a4c07103c1 0x1d20c3c81b00ee))) (q (q (w 0xc1c2c6419d881e 0x3fc379888b0a96 0x101c46b41d181be 0x7a608186e883c3) (w 0x7a40f081ab0fe5 0x59422541e180ee 0x2bc0f481ab03a2 0x7a60f08123024a)) (q (w 0x259a0f7c1e70595 0x7be0f381ef145e 0x26040b181ab030d 0xa0c0f7890100e2) (w 0x137450f89c4830f 0xa0c0c381cd03be 0x61e24c81e903de 0x6ac17881bf0595)))) (q (q (q (w 0x7840f4818700e2 0x7840d582f0830f 0x8040a141e980e2 0x1ac03881d104d6) (w 0x6ca035c0af0382 0x136c2fe40718426 0x149c09c81a68367 0x1e820e8c5d50aca)) (q (w 0x1d413681ef89b6 0x127c09380710102 0x2bc239896b00d6 0x12640f081e902c6) (w 0x127c093406b830e 0x1e62093c2c50103 0x2bc0f0812703de 0x20604082bc824f))) (q (q (w 0x229c396841902dd 0x784093808106b6 0x1ae24c818700d6 0x2041df88690911) (w 0x12640f0806b0356 0x127c0be406b830e 0x1ae24c806b0103 0x70c2f481170a65)) (q (w 0x49e48a87f0822f 0x61e08081050d61 0x78639387b70bf9 0x7860f087270bad) (w 0xdba0f4c7570f11 0x6dc04141ef8f56 0x1d7448b82cc836f 0xc20f9ca3503e3))))) (q (q (q (q (w 0x17fa018c25914b6 0x127c301832b1086 0x1b440f84209859e 0xcac04e85fe841f) (w 0x8242ec81c30f82 0x442ec42098c0e 0x103c303423b8386 0x8ec104860900ea)) (q (w 0x18043e680828413 0x11e4302847508f6 0x82423a810f0412 0x103c0bf42098b82) (w 0x31c06286ac8477 0x13a446b86d48483 0x15ba123c0530b1a 0x4c429a8515025e))) (q (q (w 0x4de09b82fa8263 0x8a2140c1590cad 0x1be44854229944a 0x79c38f875d059a) (w 0xa2444381188513 0x4540be42898022 0xa24367849f022b 0x5f614486cf0932)) (q (w 0xa4c144c1df1215 0xa4e44a82c9059a 0x97416c83451025 0x93400e8313091e) (w 0xbbc0c382b684bb 0x5f400e831304ba 0x127c06a84970dc6 0x78a06ac1ab0386)))) (q (q (q (w 0x101406a85e908a2 0x5f42f2826d0bc6 0x70c24f84970bd6 0x46206ac24d0592) (w 0x354367824d0526 0x452126c49903c7 0x78c12683410042 0x76414440d581aa)) (q (w 0x1b4c48541158d9e 0x126408a86cf04c2 0x225414d824e83c7 0x1b5c04f424d82a6) (w 0x14cc14f80b70cca 0x78c126890b1156 0x16f436780af022a 0x78e0e180d50932))) (q (q (w 0x6fc07e424d8eba 0xd040d5838f0576 0x2dc332809f049a 0xa7c05785bd0a66) (w 0x70c06a84990d9e 0x1264367829302fa 0x1b3c14d8292813f 0x27c11e8292816f)) (q (w 0x126436781e3016e 0x70c2f2858b013f 0xb340e685e302fa 0x45c2f540b78386) (w 0x16f406a80af013e 0xfac36c40fd8386 0xb2c0d08019066a 0x8f412181151216)))))) (q (q (q (q (q (w 0x7418981ab01fa 0x35404f81190d9e 0x24440c34019816e 0x1b3c08c8019024e) (w 0x4404f83410386 0x6408781188033 0x640ac40118022 0x126404040118022)) (q (w 0x443f440198042 0x1d200ec2190023 0x4408e40818022 0x2de0088380813f) (w 0x195a06ac9d90f01 0x15ec07ec9f9092e 0x42407b85e50abe 0x148207bc5cf0202))) (q (q (w 0x157c2bd812b0b66 0x3de07b810e8203 0x42608784750b9d 0xb4a08ac0110589) (w 0xe6451841178022 0x24c0fb80d70052 0x15ec00280091196 0x185c21380808053)) (q (w 0x2841b940938212 0x28600280091196 0x35e2fb870903fd 0x1a409f88d50281) (w 0x440ab857b0172 0xb44014854080d3 0x1a40e381cd03ea 0x5540ab820d032a)))) (q (q (q (w 0x1bf42bd85cf03f2 0x4242fb82990676 0x2446581f7021e 0x24c32585e5000a) (w 0x195c050862701ee 0xa6008837d035a 0xa406e84f503f1 0xa643254029821e)) (q (w 0x4419d85e50212 0x2c446a88a080d3 0x42400486fd00ee 0x17940fd806901ee) (w 0xe62050c011021e 0x1c2403a82a510ae 0x17940d5899f0022 0x37608781090162))) (q (q (w 0x2942a082331519 0x43c2fb80dd0146 0xa4050857b0bca 0x43a06ec0f7070e) (w 0x150405985e5133e 0xe1c01480a3014a 0x2ce050857b01ee 0x195433184ed1389)) (q (w 0x1504059822d046e 0x3dc05180a7014a 0x1a406e8029070e 0x195449e83988053) (w 0xe1c2a0807f046e 0x1fe11680290142 0x1fc16484f10885 0x267c06e8069045a))))) (q (q (q (q (w 0x179408780290162 0x1a615280808053 0xa42af80fd0bc9 0x173c08780a10af6) (w 0x1fe05e83728053 0xa6049849f0051 0xefa049c3bf0101 0x8cc01940a1880e)) (q (w 0x28605087408067 0xdca051c233026d 0x1d42e784750372 0x29600880a1018a) (w 0x284052809f0c4d 0x23dc18f40a18b9e 0x4403a847b0c4e 0x2c600881a6814b))) (q (q (w 0xefa059c9d90a41 0x2962e780a511ee 0x5d206ec2750501 0x185a07bc0a10052) (w 0xb4a07bc0f711ee 0x29423a88f7061a 0x189a07ec0110b9e 0x29605280fd01ee)) (q (w 0x2943ac850d0c65 0xa6050857b0052 0x240028871077d 0x189c23a80750452) (w 0xa62e780110052 0x6d203ac01101ad 0x4435e40a58022 0x3de008822481af)))) (q (q (q (w 0x1ed207ec0110455 0x4411341098022 0x476008833a8233 0x272093c20905ad) (w 0x444f3409d8022 0x55600884d4826f 0x5c20bac0110621 0x4418041718022)) (q (w 0x11e008804682fb 0x2a20c4c0110311 0x4402c40a98022 0x65600881d080b3) (w 0xdda0cec0110339 0x4412341a78022 0x4600880ec835b 0x157a076c0c70241))) (q (q (w 0x46c10a41b58272 0x6de0db83548373 0xa6207ec47b01f9 0x59c0b541c388ea) (w 0x26004803482cf 0x5201ac1a90c15 0xeac2df416b822a 0x1aa404041d18b9e)) (q (w 0x7e605c888283c7 0x7fe35480b91139 0x43a104c115015d 0x262c05b4215816e) (w 0x178c4e4864e8433 0x89632885cd0bea 0x862113c1a70025 0x281408742198f9a))))))) (q (q (q (q (q (q (w 0x106420787108453 0x1442ea422b8ca2 0x8ac08185eb0102 0x8de40b80808457) (w 0x1a1a121c4130101 0x20206ac5f701aa 0x91e32184750e7e 0x91c3e683bf02a9)) (q (w 0x7ec1f1801508ea 0x66c0e741558bca 0x23f4538419b84f2 0xa5414887da839f) (w 0x18442098632848f 0x17b41a980a4849b 0x9e60fd877884bb 0x17b41a1899704b5))) (q (q (w 0xa062e181fb0c36 0x714116815b01ed 0x96c1368183058e 0x6ca07bc1fb129a) (w 0xad404041838162 0xa263ab80808367 0x17aa148c0cb0101 0x24d2084c5e90212)) (q (w 0x46c05a810d023e 0x43c0e1854a823f 0x70e0098705030e 0x102c0e189d9023d) (w 0x69c0338082823f 0xa4e0d3810e8387 0x19c2c684210386 0x47c0908123018a)))) (q (q (q (w 0x44208fc40b0026 0xcb42c6815d08ea 0x127c2c984990d5a 0x4c08f840b105a) (w 0x47e0d380828223 0x239419683370cf6 0x1542088c0130222 0x21b20e1c513026a)) (q (w 0x155214ac5170d0a 0xa5409a855b0f66 0x3bc1b28421083e 0xa2214ac0410072) (w 0xa540d380830f66 0xe408280410386 0x44401b801301de 0x48c036831e8073))) (q (q (w 0x205c00981a70072 0xe601c812300da 0x10629081350abd 0x147413b80530fa1) (w 0x1e6c3e683d7016a 0x14e19586b30d6a 0x1f3405a84b50ab5 0x14c09a81d50f36)) (q (w 0xdc009832b0082 0x1572029c0390222 0xc7c0158565147a 0x1b602981110a12) (w 0x18429384c70a49 0x1b409a831f0056 0xdc08881c30846 0x6c03d406d80a6))))) (q (q (q (q (w 0x1ec15680ec8037 0x1b40208887016a 0x4440d7803700a6 0x136c1f840538072) (w 0x1d841b8826d0482 0x1f0c0db82f900c2 0xe7413e803f072e 0x14c48688f7073e)) (q (w 0xe608881af0072 0x14e29381350ac9 0x10420a81710025 0x6bc23e8761050e) (w 0x1b601b81110072 0x4c23786db046d 0x3b403d8122816b 0x6e0d7801a81df))) (q (q (w 0x31c00781350c1d 0x6bc077801b024a 0x1b405a832b105a 0x6e01c8111006e) (w 0x1b62b181350a49 0x1ebc35183470671 0x44401b806d0932 0x6e00d8039093e)) (q (w 0x1ec01d894b0011 0xa1c03188f70592 0x6bc00d88a701e2 0x942004c0390222) (w 0x23dc01f827d072e 0x92c1a380608037 0x104263817c8073 0xe4036827703ce)))) (q (q (q (w 0x70c18f80d300a6 0x2408e80210036 0x233434d401b806e 0x6c3e682eb00ee) (w 0x6e004811d0042 0x5b43ad81a1038d 0x26ec0f2806513b2 0x474010801b0b36)) (q (w 0xf3c0e240098012 0xd841ae848b06de 0x6f419683330eea 0x79415082770342) (w 0x27642cd89bb0426 0x4a436086228037 0xdc00d81db1432 0x166c4dd82130012))) (q (q (w 0x50200dc16d13b2 0xb340b982870da2 0x5da020c24703be 0xfc186851d07be) (w 0x1f6c290823d0a4a 0xb240e681df03ce 0x4bc28b80410596 0x1fe401b88f70da2)) (q (w 0xc8a020c0090036 0x32c01f830d073e 0x79c11689250af6 0x23dc36882cb0592) (w 0x2040d486e680c7 0xac40ef82610196 0x1fe447b804100c6 0x6e00480130036)))))) (q (q (q (q (q (w 0xb92020c3330ee9 0x11d40bf40638666 0x47420a832d063e 0x2403180130036) (w 0x18c19b8a4880c7 0x622031c00913b2 0x4c01f830d08ea 0x47403187f911ee)) (q (w 0x45a004c0090036 0x9f401f822f08ea 0x6e1cb88f70352 0xfe2b2817d0abd) (w 0x149c13f84a70ae1 0x4ac29080638a4a 0xb9419c87af007e 0x4c00d80490d46))) (q (q (w 0x18e095806280cb 0x1604263849f0ad9 0xe401f80630afe 0x124032879b0202) (w 0x111a01cc0130036 0xd3c03f8a4f0176 0xcc4172848302f2 0x6c3e1836306ba)) (q (w 0x1d52031c0090026 0x221c031832b0092 0x6e01c80130036 0x2f410b815d08ad) (w 0xc7c15f86b30f9a 0x6e004801b0073 0x21540a181e50e6d 0x5e43aa87bd020e)))) (q (q (q (w 0xd3c19687750b66 0xd84074815f0762 0xccc19b81bd06c6 0x2400d80cf0092) (w 0xdca00dc01b13b2 0x6c060869704ce 0xe4004401b8012 0x7a404040098036)) (q (w 0x145409a85528037 0x276409840398992 0x9f430540498296 0x18e17f89450012) (w 0x240318025051d 0x240244025928a 0x10a40e54049928a 0x6dc17340638392))) (q (q (w 0x2ac359839704fa 0x12406180d9000a 0x36c06c804f004a 0x9400280490186) (w 0x242d9860a800b 0x136c0364025872e 0xae40de806100a6 0xdc1c988870f36)) (q (w 0x4840608397092e 0x2424b839703c2 0x4c11c810e8093 0x3cc3d381870a02) (w 0x2402480df020a 0x960128705000a 0x176c2ef801d0bc5 0x20c128827c803b))))) (q (q (q (q (w 0xdb441e404991ee 0xe401b404f8182 0x24024804f00a7 0x14e0048052809f) (w 0x1eb2027c025009d 0x17c02140658182 0x10e0b680130012 0x19ec0098025023d)) (q (w 0x13c19b8043023a 0x15b2021c04f065a 0x582027c551025a 0x13a02fc6e70826) (w 0x3340f080130136 0x240b689d90002 0x1972027c043004a 0x94024406d832e))) (q (q (w 0x24021804f0c16 0x15e4099851e804b 0x13e20981188087 0x7ba03fc6810101) (w 0x90c06a409b85c2 0x11d419683370bda 0x244ec80010026 0x12624f80488157)) (q (w 0x2401280ab0c16 0x2447b80ac8157 0x1a1c02f8226815b 0x24055831f0eda) (w 0x17e0128049015a 0x2ae070813309f9 0x53c09d869511c1 0x3c03d8151029a)))) (q (q (q (w 0x17c41686af0042 0x3e0028009004a 0x1afa010c06500bd 0x20b4357802113b2) (w 0x14004802500be 0x124029400f801e 0x40c3e281210182 0x3e012805f001e)) (q (w 0x1d0c4bf89870a1d 0x20b400786db0d5e 0x14004802500be 0x140401080568093) (w 0x1b6c35780490d7e 0x20b40028009001e 0x42002c02500be 0x101c08e4009902e))) (q (q (w 0x3240d181c6801f 0x77408e402183ce 0x1260c6811c804b 0x148a029c09f0025) (w 0x186c19f82df062a 0x224404040578c6e 0x19644c811c80bf 0x15e25f80570bd1)) (q (w 0x157a056c4ef0101 0x103c32840b587aa 0x27c00a40bb8cae 0x30e13a829c817b) (w 0x31e2e6819d0b9d 0x1602065c09f015d 0x9a061c56f0186 0x5ec32e409f813e)))))))) (q (q (q (q (q (q (q (w 0x1e32066c5fb0ba6 0xbdc01183070416 0x1160408045142e 0x2832067c3370069) (w 0x21a022c081008a 0xc4c44887670352 0x332022c0450832 0x33c022408781d6)) (q (w 0xcac0d980458236 0x170c4e4861c819b 0x34e2f685db0c36 0x97206cc8170239) (w 0x205c08e8281039a 0x11408d85db0f06 0x3360ac80cd0656 0xcac066804501a5))) (q (q (w 0xcbc0d48160819b 0x46c02280cd006a 0x17a402785e4806b 0x104c08540458bb6) (w 0x552066c2c10caa 0x34e01a85cf0e12 0xd402280cd009e 0x15cc1cf861c809f)) (q (w 0x13c2e1894d02f6 0x11601a804501d6 0x11412681190c6d 0x1f3400a4045806a) (w 0x3360fd80e6809f 0x9bc06682310149 0xf040eb80d704e2 0x167c31e82c10302)))) (q (q (q (w 0x1492052c5d30bd2 0x21c25180a502da 0xcb428940878bd2 0x34c27f84d7014b) (w 0x97c2a740cd808a 0x38401680d783ae 0x1442043c087046a 0x1e3a06bc02d01ae)) (q (w 0x1f3400a80d703f6 0x33419682c1010e 0x267a043c04501a6 0x171c11a87cd0c3e) (w 0x11404385df0c6e 0x3361968780810f 0xcb400980ab133d 0x46c00980b9014a))) (q (q (w 0x21c0028133004e 0x120421f4045808a 0x54043c36707c6 0x42c20785f4814b) (w 0x80c2fb85d70157 0x285a022c035008a 0xbdc50686c7132a 0x34e01a83bf0102)) (q (w 0x34e06987cd0cfd 0x2b606980350159 0x42a06bc1810c9d 0x1d206dc235113a) (w 0x2b4022803501ba 0x2d41cf865080eb 0x42c176840f13aa 0x2b403a80d701b6))))) (q (q (q (q (w 0x2aa03ac0d3006a 0x1d42eb85f70e02 0x276450a4075806a 0x4cc08d8001000a) (w 0x11401a83bf0102 0x1402c400180ea 0x16608d80cc808b 0x10a022c04500e9)) (q (w 0x164022840f065a 0x46c03a80350002 0x11b40ce85f48003 0x9c00085fb0bee) (w 0x601a8075000a 0xd6040813d0b85 0xe5c34782570aa5 0xefc008404386fa))) (q (q (w 0x16624b8000808b 0x1d6327840f0ca9 0x443cc80b11121 0x24c0d4805903c2) (w 0x2ae000810f0582 0x2ae055835b0b41 0x31a056c8870001 0x422058c0ad0582)) (q (w 0x16405680cd89de 0x1c2411a806c81a7 0x2e4069899f00db 0x2b445f80150162) (w 0x16405581ab0582 0x2ea02cc001021e 0x17da055c0751392 0x7ec02140ad833a)))) (q (q (q (w 0x1642df85d70002 0x332021c001021e 0x2e433f806d133e 0x221c0098005004e) (w 0x1660008043092e 0x164036c0ad0be9 0x1433f8001110e 0x6000810f0086)) (q (w 0x1fa021c0a90b99 0x420e40598002 0x4152832b00b2 0x118416d400180b2) (w 0x1fe157808080b3 0x2a640e82d506e5 0x1734056c7f70a9d 0x2c62e385c30046))) (q (q (w 0x33610384370fbd 0x8bc10f86b70ba9 0x153c0408473002a 0x69c01685c70b7a) (w 0x35e041801481a7 0x34e04080d308f6 0x36e30a82590aa9 0x43c058c0d30161)) (q (w 0x7aa06ec1a701a7 0x153c12b827b086e 0x20424b85d5005a 0x2c406980dd0b7a) (w 0xb43e6816a805b 0xf2069c10f0163 0x23dc2a785cd04b2 0x2c401680d30b8e)))))) (q (q (q (q (q (w 0xb43e680bd0b7a 0xf6443889c805b 0x56c19082e30db1 0x5401e84bf03f2) (w 0x13ba01ec10f005a 0x1f3401e802d0656 0x2c606c802c807b 0xb401e8887077d)) (q (w 0x2f63a0802c807b 0x34e016832b0e81 0x23dc2a784c70db9 0x29206cc5bd0ba6) (w 0x13bc03a88bf03f6 0xf406c81990356 0x2961958075805a 0xc412c832d0a3d))) (q (q (w 0x6bc189811b016a 0x36647b80318332 0xf406981590176 0xb4277802d014a) (w 0x21c02b40a58656 0x2941df405783f6 0x22440164087805a 0x15c1d440d3814a)) (q (w 0x34c052803d005a 0x61438f8a5080af 0x47401b81e700aa 0x12fc3cc881704f2) (w 0x21c0698057002a 0x234016803d014a 0x49a01bc0a5005a 0x15741b4822106f2)))) (q (q (q (w 0x36c20c8305062a 0xdfc1dc819b067a 0x3ac25f811b0172 0x5643d0820f01ae) (w 0x224440b811d03ce 0x108c3cc83a9011a 0xf40528037077e 0x95c05a4037805a)) (q (w 0x227405d81fb11ee 0xefc016849709de 0x25ac1ed403d805a 0x8b40ec82dd08c6) (w 0xcfc1f185750a46 0x7ec41f80eb0172 0x6640d5889d030a 0x2f401e802d097e))) (q (q (w 0x13bc01b87cd002a 0xf601683bf005a 0xfbc0d580211521 0x860588037007a) (w 0xd5c0f389fb085d 0xdc01e83e50042 0x13bc08780d88043 0x8405e81590176)) (q (w 0xf601683bf005a 0xdc01e80210615 0xde002809e8043 0xf60028053004d) (w 0xac3fc824504a9 0x46c196807511ee 0xefc01e402b8042 0x1fd2015c02b0042))))) (q (q (q (q (w 0x14cc2a884f1115e 0x132029c12f0256 0x136210811d03ce 0x11ec0fc81b104b5) (w 0x79c07b405583f6 0xcac3c18055023a 0x46c01e804d110e 0x9c00980b908f6)) (q (w 0xf60158021000a 0x47402983370a25 0xb419585db0842 0xae010802b007a) (w 0x15c4095840f0a41 0xcb401688f7016a 0xefc0bf403d8042 0x9c009847b007a))) (q (q (w 0x8da01ec021000a 0x4c23d811d0656 0xf40108005004e 0x1e8420c80da809b) (w 0xcdc01685710752 0x5640f3820f0656 0xac010804d021e 0xcac00e402b807a)) (q (w 0x11ec015803d110e 0x8400280270026 0x741148068803b 0x107410a40218656) (w 0x9da010c01d0042 0x113c253402b83ce 0x26c0ac87950632 0x1a0426084770856)))) (q (q (q (w 0x741528081140a 0x6e152801a805b 0x10423b403d803a 0xb400e803d00be) (w 0x171c24285c28083 0xb40108041007a 0x7a41958174805b 0xb400e8023007b)) (q (w 0x7401e802c8083 0x171c4e085c2803b 0x1040dc801d0b9a 0x76010802d0656) (w 0x1dc20381cf11a1 0x11cc02740218d36 0x1060f384f6805b 0x27ec38c823d12b9))) (q (q (w 0x7c2026c34b07ca 0x1840ac404f83ce 0xf400d405382da 0x1560b2811c8037) (w 0x47202bc1af00f5 0x72408e405f838a 0x1ee0f3811c80eb 0x472043c1af0325)) (q (w 0x64408e409b8396 0x2960e0811c813f 0x472058c1bf0239 0x1dc08e406f80de) (w 0x2e60b1811c80ef 0x47205ec1bb0239 0x6bc3a040d38e72 0x3663c8811c81af))))))) (q (q (q (q (q (q (w 0x23a206dc1af08fd 0x244408e40dd835e 0x39e2ca811c81c3 0x472074c6fd0239) (w 0x1b4c08e40eb911a 0x3c641f811c81df 0x472079c2ef0239 0x1a6c08e408b8116)) (q (w 0x40639d811c81ef 0x472083c1af02cd 0x20cc08e41098e26 0x4464e3811c8217) (w 0x7b202dc05b0239 0x1d1c08e4117835e 0x47e3f9811c8237 0x472064c0c90239))) (q (q (w 0x52408e4007800e 0x4a60f9811c824f 0x472095c8d10239 0x18c08e40998132) (w 0xae015811c80c7 0x472027c04f0239 0x10408e40218042 0xc6018811c8083)) (q (w 0x123a002c005004d 0x91443183eb00b2 0x6c3e680ca804f 0x476122887680b3) (w 0x13c0458091029d 0x20c06540418082 0x1661498059034e 0x24602c801d0d51)))) (q (q (q (w 0xefa065c4ef00b1 0x4be02c812d8d6a 0xf44359818f033d 0x115c43680b912d6) (w 0x1eac010812b0202 0xefc03b80f7001e 0x612007c2a501ae 0x3c05cc3bf0f36)) (q (w 0x3e02c8091025e 0x3c02c801d0dc1 0x246195800e803b 0x54c07780410055) (w 0x205c03d804f0252 0x3c02c834d0122 0x13401e401d803a 0x170a007c00f003a))) (q (q (w 0x1ad400ec5c714ba 0x153c26385d5092e 0x10a015c5cd0046 0x171a01ec00f0d02) (w 0x14c24b80af0ace 0xf42e586b50b86 0x16f201ec00f0b9a 0x1754011854f13be)) (q (w 0x3c2e685cf007a 0xcac443801c807b 0x153c2de85cd007a 0x56200ec00f0046) (w 0x3c2de85d30056 0x175413d8384807b 0x8c2a785bd007a 0x277c2ea403d801e))))) (q (q (q (q (w 0xf6195803c8083 0x170c041867f0111 0x43c2ea85c7007a 0x174c2e6802b02b2) (w 0x1ec2015c00f0b7a 0x260401389f1052e 0xf606685c6804f 0x8c2a780270081)) (q (w 0x9e2e6804d0b9e 0xaa020c1590081 0x3c2de801d004e 0x7607084fa801f) (w 0x9e2aa81390a2d 0x18b2015c24b0585 0x28c2ae4043867e 0x276428f404d8a7e))) (q (q (w 0x13e2bc84f90266 0x69a029c00f00d9 0x2e40d3406d825a 0x35c040406d80da) (w 0x20e3e6831e80f7 0xa4200ec10b0039 0x72048c00f0002 0x2764386401d8142)) (q (w 0x1f342f884e30bda 0x1b243ab856f021e 0x17d4097805300a2 0x32c036800f0bee) (w 0x86085802080a3 0x14406580ab0121 0x1b640184053825e 0xefc19380bb11ee)))) (q (q (q (w 0x32c09781e30102 0x11141e6819e8063 0x197c3d587a500c6 0x43c1a88877024a) (w 0x44c026406380ee 0x66405a80e500c6 0x2ec087802104ea 0xc404083bf054a)) (q (w 0x1b409780510196 0x20c3ab403180a6 0x11ec057804d8196 0xc603d806d0062) (w 0x11ec057806d0099 0x4e42ae40318062 0x8ec2b7404d8a3e 0x354002847b0bea))) (q (q (w 0x14c0c0804e80a7 0x11ec065800f01aa 0xc2027c031000a 0x740da4037806e) (w 0x134207884d0a42 0xdc1df8021065a 0x76018804f00a2 0x7600e80d7006d)) (q (w 0x72018c32b0119 0x27243cc40378e0e 0x14620d8224809f 0xc600e803100b1) (w 0x3c00080370185 0x3c17940018062 0x652029c059003a 0x1974010832f03c2)))))) (q (q (q (q (q (w 0x16401b800f0f42 0xcac00e4021803a 0x14c010804f00c7 0x14402c80310002) (w 0x601b8059001e 0x6a40268419004d 0x7419b806306b6 0x60008059001e)) (q (w 0x4010c31b0615 0x600e80370036 0x153a00dca050301 0x173400d80230082) (w 0x6e00085bd0b9e 0x400d802d018d 0x740ac866e803b 0x8c2a782730b9a))) (q (q (w 0x3c2df85bd0b9e 0xd400ec32b0002 0x234c3f640278002 0x56413986a0805b) (w 0x16f401182c10a9e 0x9c000800f0b7e 0x1442018c0010b9e 0x2b201ac0010b66)) (q (w 0xd401bc5c70046 0x153c13983170b9a 0x16f401185c30ad6 0x74000800f0b7e) (w 0xd400085ce806b 0x41408881d0806b 0x3c38284970d9a 0x11cc00a87e10002)))) (q (q (q (w 0x6e01a801b004e 0x8ac2a7803d0b79 0x27640b680c5021a 0x5400080eb0222) (w 0x7400d806108e6 0x9c2398015006a 0x74c1d2401b8062 0x5b413283dd0b7e)) (q (w 0x9c25f8001001e 0x54030801b0062 0xc4013801d08e6 0x8ac0f08382802b) (w 0x43c0ac8097021a 0x400780eb0222 0x123c11681368037 0x6f40b481fd03a6))) (q (q (w 0x276400d800f02b2 0x6e00a8031006a 0x1752013c015021d 0x8c2e185cd005a) (w 0x400785bf0b7a 0x540138159003a 0x3e00085cf0036 0x5626480390a69)) (q (w 0x3e0008013001d 0x82c2de4013910e 0x173418381a90a9e 0x742e180130b8e) (w 0x94c000c00f0002 0x4e24c8000801f 0x200dca0500d1 0x804000401d893e))))) (q (q (q (q (w 0xb61418000804f 0x2018c28b0001 0x3e400040358206 0xf613480008073) (w 0x2020c0ff0001 0x9ac000404d81ea 0x1460ae8000809f 0x2029c2630001)) (q (w 0x27c00040498092 0x186142800080b3 0x3ea031c28d0001 0x34c000400f801e) (w 0x1b6377800080d3 0x2041c8a90001 0x1c3c000408d914e 0x27e37b80008123))) (q (q (w 0x2050c7bd0001 0x1cf400040a39432 0xbe01780008157 0x2056c72f0001) (w 0x46c000405b80b6 0x6600c80008173 0x205dc6db0001 0x264000406b80d6)) (q (w 0x1f41af87948003 0x6a03ec25101a2 0x107405b401b8656 0x266028801b8036) (w 0x17b42f880890bf9 0x2242ea40c38bea 0x31e2e385cd0b86 0x4c3df88f7007d)))) (q (q (q (w 0x443548199067e 0x26445f80af003a 0x14402280510356 0xb4030896a807f) (w 0x664021889c805b 0x22740ff80fc8087 0x401f40458102 0x238c052818a8197)) (q (w 0xf3c0c540cd85d2 0x22431b40d180ea 0x22632e864f0c36 0x60c396809d02dd) (w 0x600080ce813b 0x222067c1a9007d 0x33c06180c7013a 0x7400982c10656))) (q (q (w 0xfc000803f0196 0x14340cc400180a2 0x8fc111403f8102 0x14c12480d10922) (w 0x7402480f10b1e 0x2260d580990002 0x78c23980430101 0x10e1ed82dd08e6)) (q (w 0x3340578089014a 0x22604c81ab003a 0x124204ec3750411 0x404e80a5879e) (w 0x814104409d8132 0x119404483bf003a 0x2640d580f10b1e 0x87405280010092))))))))) (q (q (q (q (q (q (w 0x14c013809d011e 0x2640d580f10b1e 0x2241df80010092 0x2761df8114811f) (w 0x2bc43583cf0445 0x164047823f013a 0x3c42c780530492 0x402480990356)) (q (w 0x1f64395408f8112 0x24e04980a588ea 0x23c03a807913b2 0x2e402c801d0112) (w 0x1d604e80ae80b3 0x9c10e846505b5 0x21409f4079814e 0x14c0538079047a))) (q (q (w 0x11cc071803e80a7 0x66405a86a900f3 0x2e400e8053022a 0x212c02480f10b1e) (w 0x1f3405781ab017a 0x14e04c80590002 0x14c00e827d0125 0x6ac02c80bd1096)) (q (w 0x3cc03a40538132 0x14c0d58099023e 0x1bc0a7403d807a 0x1dac2c8405381b2) (w 0x9b402989c5130a 0x2840848013013e 0x2d2029c099007a 0xcb40fa405980f2)))) (q (q (q (w 0x55c0a88069015a 0x4050810900a6 0x112029c03d0132 0x1a602f804582b6) (w 0x40d5885704f9 0x1f3404c406f8132 0x20402c819880f3 0xb6239802d00ba)) (q (w 0xb402781f700d1 0x26a016c47300be 0x10a022c473008a 0x13c0fb80450162) (w 0x1e4057802d034a 0xf40d58109001a 0x14c00e806f0132 0x9c038804e805b))) (q (q (w 0xf40008053005a 0x27c031807e804f 0xc941b98208805b 0x34031804f0122) (w 0x6ac1df8109005a 0x36013803d0132 0x24a016c0a50101 0x36013801d001a)) (q (w 0x13c108820d091d 0xf400680010062 0x3600e80270126 0x1f340578473007d) (w 0x3406f8099003a 0xc1c497831c804f 0x50c274854b035a 0x13401c800f0156))))) (q (q (q (q (w 0x6ac1df802d0132 0x36006801d004e 0x15404d80a111e1 0x14404c803d001a) (w 0x24404b80e6801b 0x92c0d184890152 0x1c6421e802500ca 0x1440d580c9005e)) (q (w 0x32007c0990026 0x26400080130042 0x3a406c80908003 0x49c0a7400d80ee) (w 0x10401a80990092 0x6403a40218002 0x55c0248021001a 0x264000801900d6))) (q (q (w 0x1b4281402580a2 0x22443d084510436 0x3400980af0232 0x124032805b02ae) (w 0x1c0a7801900d6 0x54c0458021001e 0x6404c806b02ae 0x602880250002)) (q (w 0x3623a8007846e 0xcac23a807b0001 0x7401b400d801a 0x342b585cd0b86) (w 0x11cc02385cc801f 0x3400787cd015e 0x13ea006c0010036 0x51c027400f8052)))) (q (q (q (w 0x744814019828a 0x6e0398349003e 0x2b404880610015 0x48c01d84c50242) (w 0x7e076800c8017 0x17342ea882f09bd 0x8dc23a85bf0a9e 0x7403e83c104ca)) (q (w 0x23d405b401d8002 0x205c0d5801d020e 0x205c00880130002 0x19d405940118002) (w 0x6a404a82330556 0x12c008808d0046 0x205c1048001001a 0x205c10440118002))) (q (q (w 0x4449b8208803b 0x460008817001a 0x8600882190001 0x822011c0470a95) (w 0xcc2e640218042 0x106c2fa853f0a3e 0x441e180010042 0x7e00f8011801a)) (q (w 0xc000801b0039 0xe00f800d0022 0x3409080c10039 0x8a008c0030002) (w 0x2bc23980110176 0x1b409080c1017e 0xe00680010006 0x314120876b0a95)))))) (q (q (q (q (w 0x9b419b8209001e 0x232c0098087009e 0xf0c3e280a3102e 0x48409180170002) (w 0x2c004400f801a 0x48c090801700ae 0xac12780da8013 0x374195814d02a2)) (q (w 0x31400980090176 0x48409180170002 0x2600781ab001a 0x45c239832b00f5) (w 0x40078009015e 0x260c2824009801a 0x7405d80190d5a 0x1b434b8013023a))) (q (q (w 0x48409180170012 0xaa2004c00d0002 0x14239800100ce 0x3400480030246) (w 0x1423980068017 0x52002c0090006 0xc002800b11ee 0xa8c00c40038012)) (q (w 0x1b447b814f02a2 0x1405d80130006 0x240908123002e 0x1f840414003801a) (w 0x11cc5028475015e 0x340018007000b 0x4002807b0656 0x28800d0006)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h80 h91 h95 h97 h108 h112 h114 h117 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112) u128 128)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u102 := (R u110 (R u104 (R u98 Z1942 98) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1267,(R (R Z2726 u61 61) u181 181),Z4081⟩,⟨Z353,Z1516,Z3087,Z353⟩,⟨Z657,(R u98 Z1841 98),Z3823,Z657⟩,⟨(R u82 Z1012 82),(R (R (R Z2299 u46 46) u61 61) u173 173),Z3980,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1350,(R u63 Z2826 63),Z4116⟩,⟨(R u65 Z452 65),Z1551,(R u125 (R Z3175 u117 117) 125),(R u65 Z452 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u104 Z1991 104),Z3914,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R u110 (R Z2380 u102 102) 110),Z4014,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1437,(R (R Z2938 u61 61) u185 185),(R Z4153 u117 117)⟩,⟨Z545,(R Z1630 u160 160),(R u63 Z3242 63),Z545⟩,⟨(R u18 (R u1 Z840 1) 18),Z2077,Z3936,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,Z2594,(R Z4036 u91 91),Z1167⟩⟩,⟨⟨Z329,Z1481,Z3003,Z329⟩,⟨Z621,Z1777,Z3328,Z621⟩,⟨Z935,(R u110 (R u98 Z2160 98) 110),Z3958,Z935⟩,⟨Z1214,Z2664,Z4059,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1288,Z2768,Z4095⟩,⟨(R Z400 u80 80),Z1530,(R Z3096 u188 188),(R Z400 u80 80)⟩,⟨Z663,Z1872,Z3896,Z663⟩,⟨Z1039,(R u110 Z2309 110),Z3986,Z1039⟩⟩,⟨⟨Z185,(R Z1366 u155 155),(R Z2881 u184 184),Z4121⟩,⟨Z497,(R u63 Z1562 63),(R (R Z3199 u61 61) u190 190),Z497⟩,⟨Z778,(R u104 Z2043 104),Z3918,Z778⟩,⟨(R u82 Z1119 82),(R u63 Z2399 63),Z4019,(R u82 Z1119 82)⟩⟩,⟨⟨Z261,(R Z1441 u91 91),Z2947,Z4157⟩,⟨(R Z559 u91 91),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3246 63),(R Z559 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2094,Z3940,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2620 u179 179),(R Z4042 u91 91),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u125 Z1493 125),(R u63 Z3019 63),Z336⟩,⟨Z632,Z1789,Z3525,Z632⟩,⟨(R Z967 u91 91),(R Z2195 u171 171),Z3963,(R Z967 u91 91)⟩,⟨Z1222,Z2680,Z4063,Z1222⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1323 82),(R u63 Z2811 63),Z4104⟩,⟨(R u65 Z437 65),Z1538,(R (R (R Z3122 u108 108) u123 123) u128 128),(R u65 Z437 65)⟩,⟨(R u110 Z704 110),(R (R (R Z1903 u97 97) u102 102) u117 117),(R Z3901 u91 91),(R u110 Z704 110)⟩,⟨Z1063,(R u125 Z2322 125),Z3996,Z1063⟩⟩,⟨⟨(R u1 Z200 1),Z1399,(R u104 Z2904 104),(R Z4128 u117 117)⟩,⟨Z512,(R u63 Z1569 63),(R u125 (R u110 Z3213 110) 125),Z512⟩,⟨Z783,(R u112 (R u104 Z2054 104) 112),(R Z3923 u91 91),Z783⟩,⟨Z1142,Z2511,Z4028,Z1142⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R Z1445 u91 91),Z2966,(R Z4161 u117 117)⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R u63 Z3268 63),Z565⟩,⟨(R u82 Z903 82),Z2106,Z3945,(R u82 Z903 82)⟩,⟨Z1190,Z2636,(R Z4047 u91 91),Z1190⟩⟩,⟨⟨Z343,Z1502,(R u63 Z3029 63),Z343⟩,⟨Z647,(R Z1794 u97 97),Z3641,Z647⟩,⟨(R u82 Z997 82),(R (R Z2218 u108 108) u111 111),Z3969,(R u82 Z997 82)⟩,⟨Z1228,Z2691,Z4069,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1331 82),(R u63 Z2820 63),Z4111⟩,⟨(R u65 Z446 65),Z1542,(R u127 (R u125 Z3154 125) 127),(R u65 Z446 65)⟩,⟨(R Z718 u80 80),(R (R Z1982 u40 40) u167 167),Z3907,(R Z718 u80 80)⟩,⟨(R u18 Z1082 18),(R u110 Z2362 110),Z4010,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1413,Z2922,Z4132⟩,⟨Z531,Z1606,(R u63 Z3234 63),Z531⟩,⟨Z791,(R u104 (R Z2060 u102 102) 104),Z3929,Z791⟩,⟨(R Z1155 u151 151),(R u34 (R u18 Z2551 18) 34),Z4032,(R Z1155 u151 151)⟩⟩,⟨⟨Z310,(R (R Z1471 u61 61) u157 157),Z2992,Z4165⟩,⟨(R (R Z613 u80 80) u108 108),(R u98 Z1736 98),Z3317,(R (R Z613 u80 80) u108 108)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2117,Z3951,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1210,(R (R Z2645 u119 119) u123 123),Z4051,Z1210⟩⟩,⟨⟨Z348,Z1509,(R u63 Z3036 63),Z348⟩,⟨Z652,(R u104 (R u98 Z1826 98) 104),Z3756,Z652⟩,⟨(R u82 Z1008 82),Z2231,(R Z3976 u117 117),(R u82 Z1008 82)⟩,⟨Z1239,Z2703,Z4076,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u91 91),Z2753,Z4083⟩,⟨(R u104 Z386 104),Z1527,(R Z3092 u188 188),(R u104 Z386 104)⟩,⟨Z658,Z1852,Z3849,Z658⟩,⟨Z1023,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3982,Z1023⟩⟩,⟨⟨Z139,Z1356,Z2859,Z4118⟩,⟨Z455,Z1552,Z3177,Z455⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1997,Z3915,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u63 Z2394 63),Z4016,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1438,(R u125 Z2943 125),Z4154⟩,⟨Z547,(R Z1631 u160 160),(R u63 Z3243 63),Z547⟩,⟨(R u82 (R u65 Z859 65) 82),Z2088,Z3937,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),(R Z2615 u179 179),(R Z4038 u91 91),(R Z1176 u95 95)⟩⟩,⟨⟨Z331,(R u125 Z1482 125),Z3004,Z331⟩,⟨Z622,Z1778,Z3488,Z622⟩,⟨Z950,(R u110 (R u98 Z2161 98) 110),Z3959,Z950⟩,⟨Z1215,Z2665,(R Z4060 u117 117),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1303 18),Z2776,Z4097⟩,⟨Z406,Z1532,(R (R (R Z3118 u108 108) u123 123) u128 128),Z406⟩,⟨Z664,Z1875,Z3897,Z664⟩,⟨Z1046,(R u110 Z2311 110),Z3988,Z1046⟩⟩,⟨⟨Z187,(R Z1367 u155 155),(R (R Z2883 u40 40) u184 184),Z4122⟩,⟨Z498,(R u63 Z1563 63),(R (R (R Z3200 u46 46) u61 61) u190 190),Z498⟩,⟨Z779,(R u112 (R u104 Z2045 104) 112),Z3919,Z779⟩,⟨(R u82 Z1120 82),(R u63 Z2401 63),Z4022,(R u82 Z1120 82)⟩⟩,⟨⟨Z262,(R Z1442 u91 91),(R u125 Z2955 125),(R Z4158 u117 117)⟩,⟨(R Z561 u91 91),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R Z561 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2096,Z3942,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2623,(R Z4044 u91 91),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z340,(R Z1494 u95 95),(R u63 Z3023 63),Z340⟩,⟨Z634,Z1790,Z3559,Z634⟩,⟨(R Z969 u91 91),(R Z2196 u171 171),(R Z3964 u91 91),(R Z969 u91 91)⟩,⟨Z1223,Z2681,Z4064,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1325 82),(R u63 Z2814 63),Z4108⟩,⟨(R u65 Z440 65),Z1539,(R (R Z3123 u108 108) u128 128),(R u65 Z440 65)⟩,⟨(R u110 Z707 110),Z1958,Z3902,(R u110 Z707 110)⟩,⟨(R Z1072 u117 117),(R u112 (R u110 Z2356 110) 112),Z3998,(R Z1072 u117 117)⟩⟩,⟨⟨(R u1 Z207 1),Z1400,(R (R Z2907 u119 119) u128 128),Z4129⟩,⟨Z518,(R u63 Z1571 63),(R u110 Z3222 110),Z518⟩,⟨Z785,(R u112 (R u104 Z2055 104) 112),Z3924,Z785⟩,⟨(R Z1151 u151 151),Z2512,(R Z4029 u117 117),(R Z1151 u151 151)⟩⟩,⟨⟨Z300,Z1447,Z2977,Z4162⟩,⟨Z593,(R u34 (R u1 Z1668 1) 34),(R u63 Z3269 63),Z593⟩,⟨(R u82 Z906 82),(R Z2111 u97 97),Z3946,(R u82 Z906 82)⟩,⟨Z1191,(R (R Z2641 u119 119) u123 123),(R Z4048 u91 91),Z1191⟩⟩,⟨⟨Z344,Z1503,(R u63 Z3030 63),Z344⟩,⟨Z648,(R Z1795 u97 97),Z3670,Z648⟩,⟨(R u82 Z998 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3970,(R u82 Z998 82)⟩,⟨Z1231,(R Z2696 u114 114),Z4073,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1332 82),(R u63 Z2821 63),Z4112⟩,⟨(R u65 Z447 65),Z1548,(R u127 (R u125 Z3162 125) 127),(R u65 Z447 65)⟩,⟨Z724,(R (R Z1983 u40 40) u167 167),Z3908,Z724⟩,⟨(R u18 Z1083 18),(R u112 (R u110 Z2367 110) 112),Z4011,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1432,(R (R Z2933 u61 61) u185 185),Z4145⟩,⟨Z539,(R Z1627 u160 160),(R u63 Z3235 63),Z539⟩,⟨Z794,Z2064,Z3930,Z794⟩,⟨Z1156,(R u34 (R u18 Z2557 18) 34),Z4033,Z1156⟩⟩,⟨⟨Z318,(R (R Z1473 u61 61) u157 157),Z2994,Z4166⟩,⟨(R (R Z616 u80 80) u108 108),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z3318,(R (R Z616 u80 80) u108 108)⟩,⟨Z917,(R u34 Z2125 34),Z3955,Z917⟩,⟨Z1211,(R (R Z2646 u119 119) u123 123),Z4053,Z1211⟩⟩,⟨⟨Z349,Z1510,(R u63 Z3037 63),Z349⟩,⟨Z653,(R u98 Z1828 98),Z3765,Z653⟩,⟨(R u82 Z1009 82),Z2233,Z3977,(R u82 Z1009 82)⟩,⟨Z1248,Z2710,Z4077,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1283 u91 91),Z2755,Z4091⟩,⟨(R u104 Z395 104),Z1528,(R Z3093 u188 188),(R u104 Z395 104)⟩,⟨Z659,Z1854,Z3866,Z659⟩,⟨Z1027,(R (R Z2302 u61 61) u173 173),(R Z3983 u91 91),Z1027⟩⟩,⟨⟨Z172,(R Z1363 u155 155),Z2874,(R Z4119 u117 117)⟩,⟨Z486,(R u63 Z1557 63),Z3195,Z486⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3916,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u63 Z2396 63),(R Z4017 u91 91),(R u82 Z1113 82)⟩⟩,⟨⟨Z244,Z1439,(R u125 Z2944 125),Z4155⟩,⟨Z551,Z1643,(R u63 Z3244 63),Z551⟩,⟨(R u82 (R u65 Z862 65) 82),Z2091,Z3938,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2616 u179 179),(R Z4039 u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z334,(R u125 Z1483 125),Z3007,Z334⟩,⟨Z628,Z1780,Z3493,Z628⟩,⟨Z962,Z2170,Z3960,Z962⟩,⟨Z1216,Z2678,Z4061,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1316 82),(R (R (R Z2804 u102 102) u114 114) u117 117),Z4101⟩,⟨(R u1 Z426 1),Z1534,(R (R Z3119 u123 123) u128 128),(R u1 Z426 1)⟩,⟨Z669,Z1893,Z3899,Z669⟩,⟨Z1051,(R u125 Z2319 125),Z3994,Z1051⟩⟩,⟨⟨(R Z190 u66 66),Z1394,(R (R Z2884 u40 40) u184 184),Z4123⟩,⟨(R Z509 u66 66),(R u63 Z1566 63),(R (R (R Z3201 u46 46) u61 61) u190 190),(R Z509 u66 66)⟩,⟨Z780,(R u112 (R u104 Z2046 104) 112),Z3921,Z780⟩,⟨Z1126,(R u63 Z2402 63),Z4023,Z1126⟩⟩,⟨⟨Z276,(R Z1443 u91 91),(R Z2962 u123 123),(R Z4159 u117 117)⟩,⟨(R Z562 u91 91),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3265 63),(R Z562 u91 91)⟩,⟨(R u82 Z901 82),Z2102,Z3943,(R u82 Z901 82)⟩,⟨Z1182,Z2624,(R (R Z4045 u91 91) u117 117),Z1182⟩⟩,⟨⟨Z341,Z1500,(R u63 Z3024 63),Z341⟩,⟨Z645,Z1791,Z3613,Z645⟩,⟨Z970,Z2211,Z3965,Z970⟩,⟨Z1225,Z2682,Z4067,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1328 82),(R u63 Z2815 63),(R Z4109 u117 117)⟩,⟨(R u65 Z441 65),Z1540,(R u127 (R u125 Z3151 125) 127),(R u65 Z441 65)⟩,⟨(R u110 Z715 110),Z1970,Z3903,(R u110 Z715 110)⟩,⟨(R Z1074 u117 117),(R u112 (R u110 Z2358 110) 112),Z4006,(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1401,Z2912,Z4130⟩,⟨Z519,(R u63 Z1572 63),(R u110 Z3223 110),Z519⟩,⟨Z788,(R u104 Z2056 104),Z3925,Z788⟩,⟨(R Z1153 u151 151),(R (R (R Z2537 u97 97) u114 114) u117 117),Z4030,(R Z1153 u151 151)⟩⟩,⟨⟨Z308,(R (R Z1469 u61 61) u157 157),Z2978,Z4163⟩,⟨Z594,(R u34 (R u1 Z1669 1) 34),(R u63 Z3271 63),Z594⟩,⟨(R u82 Z907 82),(R Z2112 u97 97),Z3949,(R u82 Z907 82)⟩,⟨Z1192,(R (R Z2642 u119 119) u123 123),(R Z4049 u91 91),Z1192⟩⟩,⟨⟨Z345,Z1504,(R u63 Z3031 63),Z345⟩,⟨Z650,(R Z1796 u97 97),Z3703,Z650⟩,⟨(R u82 Z1000 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3971,(R u82 Z1000 82)⟩,⟨Z1234,(R Z2697 u114 114),(R Z4074 u117 117),Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1337,(R u63 Z2823 63),Z4113⟩,⟨(R u65 Z449 65),Z1549,(R u127 (R u125 Z3163 125) 127),(R u65 Z449 65)⟩,⟨Z726,(R Z1984 u167 167),Z3912,Z726⟩,⟨(R u18 Z1094 18),(R u112 (R u110 Z2368 110) 112),Z4012,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1433,(R (R Z2934 u61 61) u185 185),Z4149⟩,⟨Z542,(R Z1628 u160 160),(R u63 Z3236 63),Z542⟩,⟨(R u18 (R u1 Z833 1) 18),Z2065,Z3934,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,(R u34 (R u18 Z2560 18) 34),(R Z4034 u91 91),Z1158⟩⟩,⟨⟨Z320,Z1479,Z2995,Z4167⟩,⟨(R (R Z617 u80 80) u108 108),Z1746,Z3324,(R (R Z617 u80 80) u108 108)⟩,⟨Z922,(R u110 (R u98 Z2148 98) 110),(R Z3956 u117 117),Z922⟩,⟨Z1212,Z2647,Z4054,Z1212⟩⟩,⟨⟨Z350,Z1513,Z3071,Z350⟩,⟨Z654,(R u104 (R u98 Z1837 98) 104),Z3774,Z654⟩,⟨(R u82 Z1010 82),Z2276,Z3978,(R u82 Z1010 82)⟩,⟨Z1251,(R (R Z2721 u61 61) u181 181),Z4078,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1285 u91 91),Z2767,(R Z4093 u117 117)⟩,⟨(R u104 Z398 104),Z1529,(R Z3094 u188 188),(R u104 Z398 104)⟩,⟨Z660,Z1866,Z3895,Z660⟩,⟨Z1038,(R u125 (R u110 Z2308 110) 125),(R Z3984 u91 91),Z1038⟩⟩,⟨⟨Z175,(R Z1364 u155 155),(R (R Z2880 u40 40) u184 184),Z4120⟩,⟨Z491,(R u63 Z1560 63),(R (R (R Z3198 u46 46) u61 61) u190 190),Z491⟩,⟨(R (R Z776 u95 95) u111 111),(R u112 (R u104 Z2042 104) 112),Z3917,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R u63 Z2398 63),Z4018,(R u82 Z1114 82)⟩⟩,⟨⟨Z249,Z1440,Z2946,Z4156⟩,⟨Z556,(R (R Z1654 u95 95) u128 128),(R u63 Z3245 63),Z556⟩,⟨(R u82 (R u65 Z864 65) 82),Z2093,Z3939,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2619 u179 179),(R Z4040 u91 91),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z335,(R u125 Z1492 125),(R Z3016 u114 114),Z335⟩,⟨Z630,Z1781,Z3496,Z630⟩,⟨(R Z964 u91 91),(R Z2193 u171 171),Z3962,(R Z964 u91 91)⟩,⟨Z1217,Z2679,Z4062,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1319 82),(R u63 Z2808 63),Z4103⟩,⟨(R u65 Z434 65),Z1536,(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z434 65)⟩,⟨(R (R Z695 u46 46) u142 142),(R (R Z1900 u97 97) u102 102),Z3900,(R (R Z695 u46 46) u142 142)⟩,⟨Z1052,(R u125 Z2321 125),Z3995,Z1052⟩⟩,⟨⟨(R Z191 u66 66),Z1395,(R u104 Z2897 104),Z4127⟩,⟨(R Z510 u66 66),(R u63 Z1568 63),(R u125 (R u110 Z3209 110) 125),(R Z510 u66 66)⟩,⟨Z782,(R u104 Z2047 104),Z3922,Z782⟩,⟨Z1129,Z2499,Z4024,Z1129⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R Z1444 u91 91),Z2965,(R Z4160 u117 117)⟩,⟨(R Z563 u91 91),(R u34 (R u1 Z1663 1) 34),(R u63 Z3266 63),(R Z563 u91 91)⟩,⟨(R u82 Z902 82),Z2103,(R Z3944 u91 91),(R u82 Z902 82)⟩,⟨Z1189,Z2630,(R Z4046 u91 91),Z1189⟩⟩,⟨⟨Z342,Z1501,(R u63 Z3025 63),Z342⟩,⟨Z646,Z1792,Z3639,Z646⟩,⟨(R u18 Z981 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3966,(R u18 Z981 18)⟩,⟨Z1226,Z2690,Z4068,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1329 82),(R u63 Z2817 63),Z4110⟩,⟨(R u65 Z443 65),Z1541,(R u127 (R u125 Z3153 125) 127),(R u65 Z443 65)⟩,⟨(R u110 Z716 110),(R (R Z1979 u40 40) u167 167),Z3906,(R u110 Z716 110)⟩,⟨(R u18 Z1077 18),(R u112 (R u110 Z2359 110) 112),(R Z4008 u117 117),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1404,Z2916,Z4131⟩,⟨Z522,(R u63 Z1573 63),(R u63 Z3233 63),Z522⟩,⟨Z789,(R u112 (R u104 Z2057 104) 112),Z3928,Z789⟩,⟨(R Z1154 u151 151),(R (R (R Z2539 u97 97) u114 114) u117 117),Z4031,(R Z1154 u151 151)⟩⟩,⟨⟨Z309,(R (R Z1470 u61 61) u157 157),Z2991,Z4164⟩,⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),(R u63 Z3273 63),(R Z612 u80 80)⟩,⟨(R u82 Z910 82),(R Z2115 u97 97),Z3950,(R u82 Z910 82)⟩,⟨Z1202,(R Z2643 u119 119),Z4050,Z1202⟩⟩,⟨⟨Z346,Z1507,(R u63 Z3035 63),Z346⟩,⟨Z651,Z1799,Z3706,Z651⟩,⟨(R u82 Z1007 82),(R (R Z2222 u111 111) u123 123),Z3975,(R u82 Z1007 82)⟩,⟨Z1235,(R Z2699 u114 114),Z4075,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1345,(R u63 Z2824 63),Z4114⟩,⟨(R u65 Z450 65),Z1550,(R u127 (R u125 Z3166 125) 127),(R u65 Z450 65)⟩,⟨Z761,(R u104 Z1985 104),(R Z3913 u117 117),Z761⟩,⟨(R u82 Z1103 82),(R u112 (R u110 Z2371 110) 112),Z4013,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1436,(R (R Z2935 u61 61) u185 185),Z4151⟩,⟨Z543,(R Z1629 u160 160),(R u63 Z3241 63),Z543⟩,⟨(R u18 (R u1 Z836 1) 18),Z2076,(R Z3935 u117 117),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1161,(R u34 (R u18 Z2561 18) 34),(R Z4035 u91 91),Z1161⟩⟩,⟨⟨Z328,(R u125 Z1480 125),Z3001,Z328⟩,⟨Z618,Z1763,Z3327,Z618⟩,⟨Z934,(R u98 Z2151 98),Z3957,Z934⟩,⟨Z1213,Z2652,Z4055,Z1213⟩⟩,⟨⟨Z351,Z1514,Z3086,Z351⟩,⟨Z656,(R u104 (R u98 Z1838 98) 104),Z3816,Z656⟩,⟨(R u82 Z1011 82),(R (R (R Z2297 u46 46) u61 61) u173 173),Z3979,(R u82 Z1011 82)⟩,⟨Z1260,(R (R Z2724 u61 61) u181 181),Z4079,Z1260⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
