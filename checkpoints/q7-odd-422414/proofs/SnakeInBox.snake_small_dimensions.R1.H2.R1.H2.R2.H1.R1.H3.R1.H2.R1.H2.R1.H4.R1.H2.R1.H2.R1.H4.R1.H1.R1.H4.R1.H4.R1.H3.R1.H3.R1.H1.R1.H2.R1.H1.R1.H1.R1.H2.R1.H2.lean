import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2577354 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369683030) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 837765199746654370) (lf 14027432077) (lf 8389615675)) (node (lf 17043571204103) (lf 102816485367955) (lf 1761367) (lf 3195205)) (node (lf 118209782145171) (lf 102816351084699) (lf 6375989279) (lf 13087506460)) (node (lf 35736342700049) (lf 1630403) (lf 1892559) (lf 138550143057966))) (node (node (node (lf 9597689991) (lf 16644874360) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 13893198023) (lf 139104060407996)) (node (lf 927837190414786694) (lf 12148170901) (lf 1777753) (lf 3285391)) (node (lf 14563877001) (lf 68723839311917) (lf 958565) (lf 548894)) (node (lf 1466531) (lf 1630279) (lf 4501537041969656250418) (lf 12482797626))) (node (node (node (lf 92919001391241) (lf 138555109113976) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 132505178595473) (lf 1056893)) (node (lf 3422740499) (lf 100617260679318) (lf 136903762026649) (lf 117657408552976)) (node (lf 12550627467) (lf 139101174472885) (lf 127008828350631) (lf 12885426211)) (node (lf 30239724199943) (lf 5973286921) (lf 136905641320629) (lf 126456722931776))) (node (node (lf 13624369291) (lf 132503030833297) (lf 16309215443) (lf 3211529)) (node (lf 117108525703317) (lf 16711491737) (lf 8389369933) (lf 113259898847256)) (node (lf 1318945) (lf 4228309039) (lf 549497984988561450) (lf 16644333688)) (node (lf 7046766631) (lf 13893214411) (lf 7986896951) (lf 16107044931)))) (node (node (node (node (lf 1597575) (lf 133055269191766) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 8707854109071898132620) (lf 2072701)) (node (lf 25840603750411) (lf 133602945163411) (lf 4353854988144777773078) (lf 3211591)) (node (lf 963870386017198226) (lf 103366643761306) (lf 576512435524665376) (lf 126454307012636)) (node (lf 88521223381137) (lf 630851) (lf 1974385) (lf 13087719478))) (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 279249568330498062) (lf 5436465229) (lf 1056887)) (node (lf 2951695242168969052168) (lf 2007221) (lf 5973401625) (lf 3187075)) (node (lf 17044376608779) (lf 95507501207548606221221916) (lf 2007269) (lf 827422)) (node (lf 1417379) (lf 113812943986823) (lf 134156727894226) (lf 15369453626))) (node (node (lf 900812294652559497) (lf 62126769446953) (lf 941365585509941392) (lf 8658034753)) (node (lf 12013707411) (lf 12953510057) (lf 14832787659) (lf 131951059927056)) (node (lf 121506840682651) (lf 139100905971869) (lf 66528037642343) (lf 14362001443)) (node (lf 100617059377319) (lf 13490512009) (lf 139104933028021) (lf 136352327729216))) (node (node (lf 86321394720907) (lf 7084346957107568115856) (lf 8929188018558074372242) (lf 3293467)) (node (lf 17044108140563) (lf 1116998272785121432) (lf 14832803997) (lf 126454038577176)) (node (lf 2214846493) (lf 576496490592567344) (lf 62129722712109) (lf 105564793733166)) (node (lf 1450153) (lf 1679437) (lf 2039929) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 15436914790) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 423382350740144198) (lf 4722929499901061201980)) (node (lf 96216999387275) (lf 8929043885775664726162) (lf 119311441748119) (lf 3277139)) (node (lf 48929945346057) (lf 35738222026805) (lf 1859683) (lf 136349911810076)) (node (lf 88521156264080) (lf 1745091) (lf 16175177905) (lf 15369420854))) (node (node (node (lf 13355901063) (lf 16241279082) (lf 13355901063) (lf 13355901063)) (lf 11745452199) (lf 62127843434513) (lf 1007711)) (node (lf 114910844690577) (lf 279253416822489110) (lf 8120901705) (lf 9663922192)) (node (lf 10404098780955983101962) (lf 106115557187741) (lf 531481937547149350) (lf 16107044894)) (node (lf 1876137) (lf 118211393151111) (lf 133605831098546) (lf 133053390143546))) (node (node (lf 5033385995) (lf 132503030849709) (lf 1728595) (lf 3162371)) (node (lf 14161207443) (lf 16711606441) (lf 14765670602) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 9298023808193998979228) (lf 136904835915945) (lf 15436374118)) (node (lf 100617059360903) (lf 15638143177) (lf 9298262528114529304756) (lf 14362001475))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 7852499029) (lf 3309861)) (node (lf 47832447000599) (lf 67624059232283) (lf 139103053717661) (lf 136349643374616)) (node (lf 35736342749201) (lf 576496490458251296) (lf 132507057627309) (lf 117659421818926)) (node (lf 1400875) (lf 6241787981) (lf 576527280676601944) (lf 15369617486)))) (node (node (node (node (lf 2617319431) (lf 16108003440) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 114912858300615) (lf 139104127525053)) (node (lf 113811198697611) (lf 7852171315) (lf 972895731106496662) (lf 3211625)) (node (lf 10268876937) (lf 68723570860077) (lf 1089996469384528034) (lf 11677319198)) (node (lf 319523) (lf 1745101) (lf 67627817787443) (lf 133053121708086))) (node (node (node (lf 84122371432583) (lf 136355548954736) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622125) (lf 7583965201) (lf 778303)) (node (lf 7674638256168252850316) (lf 4353710854812276670486) (lf 119311441764505) (lf 102264245534736)) (node (lf 102814874558603) (lf 103916399599773) (lf 15638257863) (lf 11678277678)) (node (lf 1026919682631073954) (lf 8486466154191170060422) (lf 112434528969722038816768052) (lf 113262583201856))) (node (node (lf 10403045515) (lf 106114751783057) (lf 133605092925651) (lf 3285391)) (node (lf 7748434236364146507923) (lf 16711590041) (lf 120960373571738) (lf 100065759117336)) (node (lf 3468132018089646800910) (lf 4362592287) (lf 9150634525732254580904) (lf 16107462768)) (node (lf 8486322024707362447522) (lf 1663051) (lf 8121147479) (lf 15435874371))) (node (node (lf 918820095555379338) (lf 63225878437907) (lf 14832836821) (lf 3277117)) (node (lf 118207768879251) (lf 4501284809600976371738) (lf 778319) (lf 95667980976156)) (node (lf 2214830105) (lf 581699) (lf 1080994217999302828) (lf 11677810734)) (node (lf 102816082665643) (lf 15906480331) (lf 16712016089) (lf 133054732320846))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 783720904639398026) (lf 15906611405) (lf 8255332459)) (node (lf 25840603766799) (lf 133603213615283) (lf 48934106488855) (lf 3260741)) (node (lf 118209782145159) (lf 846779546229620890) (lf 6241853473) (lf 113260167282716)) (node (lf 2214797329) (lf 1663171) (lf 1892527) (lf 102266795671606))) (node (node (node (lf 10134560903) (lf 16913309820) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488486540) (lf 13893197967) (lf 1139544861982818492)) (node (lf 927837190347636870) (lf 16443154611) (lf 5973401685) (lf 3277173)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 1876195) (lf 1597470)) (node (lf 1859747) (lf 56630687948871) (lf 134706483716307) (lf 13087752250))) (node (node (lf 110511187435657) (lf 62126769446959) (lf 132505178579089) (lf 8658067521)) (node (lf 3422773267) (lf 12953510069) (lf 136903761928345) (lf 15369109520)) (node (lf 837755303000948874) (lf 106115557073053) (lf 15503777959) (lf 12886237248)) (node (lf 56628540203047) (lf 14027399367) (lf 139104664576213) (lf 12885770304))) (node (node (lf 13624500363) (lf 106114751733905) (lf 14430134419) (lf 3227913)) (node (lf 954862087250813074) (lf 864791196094234776) (lf 8389369885) (lf 117657945423896)) (node (lf 18144022470681) (lf 4228309023) (lf 1941613) (lf 16912769148)) (node (lf 11879653543) (lf 13758980235) (lf 7986798679) (lf 16107724912)))) (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 1695823) (lf 68727329366109)) (node (lf 25840603750407) (lf 133603213598867) (lf 4353854988144777674774) (lf 3342663)) (node (lf 963870386017198214) (lf 846779546229620890) (lf 576512435524599840) (lf 10469851164)) (node (lf 106113677893785) (lf 11953940565911115726914) (lf 62129722695761) (lf 113261912113206))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 279249568330465294) (lf 5436465225) (lf 1056863)) (node (lf 88520417992845) (lf 16443220149) (lf 66526426882073) (lf 3219847)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 1892455) (lf 1875998)) (node (lf 1482915) (lf 127008023060679) (lf 134156727894194) (lf 126456320278586))) (node (node (lf 1138699) (lf 62126769446929) (lf 1080978823360118928) (lf 1056881)) (node (lf 14161191059) (lf 12953510041) (lf 14832787611) (lf 133050571571216)) (node (lf 121508719763613) (lf 139100905906333) (lf 108807751488355205353373736) (lf 14362632278)) (node (lf 96218610196615) (lf 14564335817) (lf 139104664330421) (lf 138551351017536))) (node (node (lf 95117487743115) (lf 8855301943827497320616) (lf 5973385299) (lf 3178789)) (node (lf 17044108140551) (lf 1531963) (lf 16980353229) (lf 10201415704)) (node (lf 18144022437905) (lf 576496490592567328) (lf 110016824881924623227781164) (lf 11677491246)) (node (lf 1384585) (lf 5436448843) (lf 4722911483303528562776) (lf 16644595832)))) (node (node (node (node (lf 1597587) (lf 868453) (lf 1597587) (lf 1597587)) (lf 11611234445) (lf 423382350740144142) (lf 4722929499900524331068)) (node (lf 113809185431691) (lf 8929061900174174208146) (lf 119311441649815) (lf 3342675)) (node (lf 10268893333) (lf 35738222026781) (lf 63229100089443) (lf 138548935098396)) (node (lf 105563922071704) (lf 1679561) (lf 132507057856721) (lf 126456051843126))) (node (node (node (lf 13356032135) (lf 16643981418) (lf 13356032135) (lf 13356032135)) (lf 11745452175) (lf 7583965261) (lf 1007679)) (node (lf 6493974569610265067656) (lf 531458844581576742) (lf 5973286937) (lf 10939924496)) (node (lf 10404224881745549475850) (lf 139101174472891) (lf 531481387455791142) (lf 16241279006)) (node (lf 1482925) (lf 127008023044231) (lf 2007157) (lf 136351925076026))) (node (node (lf 9597722763) (lf 106114751783081) (lf 12470386349580669698066) (lf 3187075)) (node (lf 12013756563) (lf 16711606425) (lf 120960373571738) (lf 10200793112)) (node (lf 8117414157133615939724) (lf 4362592315) (lf 136905372803273) (lf 868387)) (node (lf 127005875364007) (lf 14564270217) (lf 9298276040562678857908) (lf 14362894422))) (node (node (lf 112710479126669) (lf 63225878454323) (lf 14564368595) (lf 3326245)) (node (lf 47830836371475) (lf 4501284810151336230954) (lf 139103053652125) (lf 138548666662936)) (node (lf 2214846481) (lf 12953559201) (lf 139104127393965) (lf 11677769774)) (node (lf 58827026571307) (lf 7315628109) (lf 136905641238745) (lf 126457662455886)))) (node (node (node (node (lf 1543626759) (lf 16241279077) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 14027448523) (lf 139104597410012)) (node (lf 113811198697607) (lf 7852236853) (lf 118761685926038) (lf 3309929)) (node (lf 14563877013) (lf 68723570860061) (lf 1876069) (lf 12214255646)) (node (lf 417827) (lf 1876173) (lf 4501537042520553046098) (lf 136351656640566))) (node (node (node (lf 92918464454791) (lf 138554572243056) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688749) (lf 114912858316945) (lf 576527830432333886)) (node (lf 7674638256168252850312) (lf 12282388647) (lf 136903762043081) (lf 105562780467216)) (node (lf 10537361547) (lf 139100906021037) (lf 15638257831) (lf 12214255651)) (node (lf 1368103) (lf 1646665) (lf 112434676557187076642734132) (lf 117660629778496))) (node (node (lf 11476787339) (lf 132504104607919) (lf 118211795902611) (lf 3293443)) (node (lf 86321931657363) (lf 12953395353) (lf 14094516378) (lf 102264782405656)) (node (lf 3468267126628559306774) (lf 4228341815) (lf 9150666052578913616040) (lf 16241279011)) (node (lf 8486285992611741450374) (lf 58829174317131) (lf 8121147447) (lf 15436636262))) (node (node (lf 918828891648401546) (lf 92487031319405306755432466) (lf 16443449557) (lf 3309885)) (node (lf 100615582834823) (lf 103916399648939) (lf 778271) (lf 100066027552796)) (node (lf 35736342732817) (lf 614467) (lf 1974503) (lf 131953073193006)) (node (lf 96218878664843) (lf 13758980237) (lf 136905574121688) (lf 136353267253326))))) (node (node (node (node (node (lf 1204359) (lf 14362165334) (lf 1204359) (lf 1204359)) (lf 837764100167843978) (lf 14832738445) (lf 8255332411)) (node (lf 43432789811215) (lf 102816619585683) (lf 65426915254295) (lf 3293509)) (node (lf 819738705199775878) (lf 103366643826858) (lf 576512435524665424) (lf 117658213859356)) (node (lf 4362346521) (lf 1728707) (lf 1695919) (lf 105565330604086))) (node (node (node (lf 11208302727) (lf 15435907174) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 936862535504150670) (lf 1139544861982818492)) (node (lf 1187857) (lf 1548469) (lf 5973401673) (lf 3309941)) (node (lf 1269787) (lf 68723570810909) (lf 1908965) (lf 13825064990)) (node (lf 10773348927599370633250) (lf 98530627489893313900199942) (lf 134706483716275) (lf 113262180548666))) (node (node (lf 110512261177481) (lf 62125695688721) (lf 132505178546321) (lf 8658034801)) (node (lf 5570256915) (lf 12282405017) (lf 977398781112287384) (lf 126453501706256)) (node (lf 1286173) (lf 139101174472877) (lf 1044962122311188646) (lf 1597603)) (node (lf 56628003266567) (lf 14564270279) (lf 139104664576181) (lf 131954281152576))) (node (node (lf 7453250302387237781643) (lf 132503030800529) (lf 133605092909203) (lf 3244301)) (node (lf 954862087519248530) (lf 1116998272919437480) (lf 12839492372788570325020) (lf 10201374744)) (node (lf 18144022470673) (lf 4228243487) (lf 68727060930667) (lf 100067235512366)) (node (lf 1384615) (lf 13893197963) (lf 7986798647) (lf 16241279043)))) (node (node (node (node (lf 1335435) (lf 138552827412566) (lf 1335435) (lf 1335435)) (lf 4094009357) (lf 44535523139655) (lf 4722929499901061333084)) (node (lf 43432789794823) (lf 6863008549520194945170) (lf 4353854987594686316566) (lf 3244363)) (node (lf 963870385950048390) (lf 102816283967642) (lf 576512435256164384) (lf 131951865233436)) (node (lf 106113677893777) (lf 1646787) (lf 16175177961) (lf 117659958689846))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 279249018239107086) (lf 7583965263) (lf 1056831)) (node (lf 114909770817677) (lf 1499191) (lf 8120901717) (lf 83572547584016)) (node (lf 32437673615379) (lf 106115557187765) (lf 531481937547378758) (lf 15435874334)) (node (lf 1417385) (lf 118210990497927) (lf 134156727763122) (lf 12483117114))) (node (node (lf 1812062219) (lf 106114751783085) (lf 1080978823360086160) (lf 8657969217)) (node (lf 10403111059) (lf 16711688375) (lf 14832722075) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 136905372803303) (lf 1876003)) (node (lf 100616656707719) (lf 15638077641) (lf 9298276040563618513076) (lf 13825065027))) (node (node (lf 112709673787531) (lf 8855234388183685070992) (lf 6241820755) (lf 3227941)) (node (lf 30238650343447) (lf 33539064422427) (lf 14832738461) (lf 131951596797976)) (node (lf 35736342749209) (lf 4722659250934311682080) (lf 139104396091597) (lf 13087653934)) (node (lf 1908905) (lf 6241755211) (lf 576527280676700264) (lf 16913031292)))) (node (node (node (node (lf 873787397950750854) (lf 1876074) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218155) (lf 423382350740111374) (lf 139104664527069)) (node (lf 96216999387271) (lf 8929061901273685835922) (lf 118211661586583) (lf 3178845)) (node (lf 10805780631) (lf 68723839311931) (lf 1035953273856082082) (lf 286750)) (node (lf 105563922071696) (lf 1745097) (lf 1085497268139327664) (lf 12214681654))) (node (node (node (lf 7305658333200028598407) (lf 16912449642) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792729753094504590) (lf 5436448785) (lf 974943)) (node (lf 7674566190327676371080) (lf 531458844581576726) (lf 8120901657) (lf 95667175669776)) (node (lf 102814874558611) (lf 103916399665309) (lf 15638257891) (lf 16643981342)) (node (lf 1876141) (lf 8486466157489772093634) (lf 68727597867123) (lf 138550948364346))) (node (node (lf 11476770955) (lf 97318524493969) (lf 12470512450370236071954) (lf 3195139)) (node (lf 14161240211) (lf 12953493657) (lf 14765670554) (lf 10939990040)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 136905372803241) (lf 1335402)) (node (lf 127005875298439) (lf 15638012041) (lf 8121147507) (lf 1876035))) (node (node (lf 112711552868493) (lf 32439284424723) (lf 14832804051) (lf 3326247)) (node (lf 47832447049751) (lf 4501284810151336230938) (lf 1135028616360984732) (lf 10469228572)) (node (lf 4362346527) (lf 12953460897) (lf 1135039063399366860) (lf 15369355310)) (node (lf 58827831894059) (lf 14027432139) (lf 16712114409) (lf 13825294414)))) (node (node (node (node (lf 2617434119) (lf 16242221170) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 14027448519) (lf 139104597409980)) (node (lf 783705509597364358) (lf 1482931) (lf 118761685827734) (lf 3342697)) (node (lf 10805780617) (lf 35738221977629) (lf 860261) (lf 12482723870)) (node (lf 1368227) (lf 1876181) (lf 4501537042520553046066) (lf 138550679928886))) (node (node (node (lf 110510650499207) (lf 136355683172466) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 132505178595529) (lf 8658067577)) (node (lf 7674638256168252833928) (lf 12282388631) (lf 119311441666201) (lf 13087408144)) (node (lf 12550643867) (lf 139100906021021) (lf 15504007367) (lf 12215148598)) (node (lf 30239724216359) (lf 7047028807) (lf 139104933028083) (lf 12885729344))) (node (node (lf 13624270987) (lf 106114751766673) (lf 16309199059) (lf 3326211)) (node (lf 117108257235091) (lf 16711688361) (lf 1810525) (lf 105563317338136)) (node (lf 3468267126628559306766) (lf 4228341807) (lf 549498535348551754) (lf 16241680498)) (node (lf 8486322021408760414342) (lf 58829174300683) (lf 7986896999) (lf 868419))) (node (node (lf 918828892453707914) (lf 102816619602099) (lf 16443482325) (lf 3350935)) (node (lf 118207768879239) (lf 103916399648923) (lf 6376054863) (lf 102265050841116)) (node (lf 2214830097) (lf 680003) (lf 1974479) (lf 133052584837166)) (node (lf 102815948431499) (lf 14832771277) (lf 8389615731) (lf 138552290541646))))) (node (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 837765199679471754) (lf 15906480269) (lf 8255266875)) (node (lf 43433863553039) (lf 133603213631667) (lf 4353854988144777773126) (lf 3342661)) (node (lf 963853893275631750) (lf 103366643826842) (lf 423388948413939744) (lf 15369207836)) (node (lf 4362346513) (lf 1859779) (lf 131956832059566) (lf 12214362166))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 279249568330498086) (lf 1712209) (lf 1056891)) (node (lf 2951695242168969052172) (lf 1482901) (lf 8120901719) (lf 3252619)) (node (lf 17044376608787) (lf 68723570745373) (lf 1941733) (lf 14362001438)) (node (lf 1384611) (lf 118211393167559) (lf 134706483585203) (lf 117660227125306))) (node (node (lf 900812294652502150) (lf 62126769446957) (lf 1080978823360118984) (lf 1056889)) (node (lf 5570453523) (lf 16711606453) (lf 1117012018828214424) (lf 9664544784)) (node (lf 51129237069837) (lf 139101174472861) (lf 1908841) (lf 13825761358)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 139104933028053) (lf 133053792796736))) (node (node (lf 9887797121271134789642) (lf 132504104607889) (lf 16309182611) (lf 3244315)) (node (lf 1237015) (lf 1116992775226982552) (lf 16980353237) (lf 15369175064)) (node (lf 35736342749213) (lf 1581121) (lf 62129722712141) (lf 102266258800686)) (node (lf 11342766217) (lf 927853687049044106) (lf 7986667575) (lf 16241942642)))) (node (node (node (node (lf 1597579) (lf 15435874405) (lf 1597579) (lf 1597579)) (lf 11879686315) (lf 44535523106831) (lf 4722929499901061333052)) (node (lf 43433863667727) (lf 8929061901273753084066) (lf 119311441748167) (lf 3342667)) (node (lf 1253401) (lf 1548349) (lf 576511335744536608) (lf 133051376877596)) (node (lf 106113677861009) (lf 1679555) (lf 16175177937) (lf 12214640694))) (node (node (node (lf 11208417415) (lf 16107044970) (lf 11208417415) (lf 11208417415)) (lf 11879702699) (lf 5436465169) (lf 1007735)) (node (lf 114910844559501) (lf 65424633258023) (lf 5973385241) (lf 85771570872336)) (node (lf 32437673615371) (lf 106115557187757) (lf 531481937547378726) (lf 868382)) (node (lf 1482921) (lf 127008023109831) (lf 1099011914909499570) (lf 131953878499386))) (node (node (lf 5033287691) (lf 97318524526737) (lf 1080978823225868432) (lf 1056833)) (node (lf 12013723795) (lf 12282306713) (lf 14161633435) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 136904835915977) (lf 15435874339)) (node (lf 127004935774343) (lf 14027399305) (lf 9150688575524852891828) (lf 13826023502))) (node (node (lf 95118293049483) (lf 1466419) (lf 7852466261) (lf 3260709)) (node (lf 47830836387863) (lf 67624059232299) (lf 16980353181) (lf 133051108442136)) (node (lf 2214846489) (lf 576496490592469024) (lf 139104396091565) (lf 113261375242286)) (node (lf 15637749897) (lf 7315497035) (lf 576527280676700248) (lf 117661569302606)))) (node (node (node (node (lf 1105927) (lf 16107044965) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 423381800648753166) (lf 139104664395965)) (node (lf 113809185431687) (lf 1482805) (lf 118761685926086) (lf 3318163)) (node (lf 119307817394327) (lf 68723570860085) (lf 8929260084949279064226) (lf 1335326)) (node (lf 105563922038928) (lf 1876169) (lf 1990771) (lf 131953610063926))) (node (node (node (lf 9740205152083657170950) (lf 133057014022256) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1450033) (lf 5436416017) (lf 974911)) (node (lf 7674638247921714299016) (lf 531458844581478422) (lf 136903762043093) (lf 100065222246416)) (node (lf 10537361555) (lf 139100906021045) (lf 128108608643271) (lf 16912449566)) (node (lf 1876149) (lf 8486430125394151096454) (lf 68727329415221) (lf 13087801408))) (node (node (lf 13624254603) (lf 132503030849705) (lf 14430150867) (lf 3227907)) (node (lf 14161436819) (lf 16711688373) (lf 14765605018) (lf 95667712540696)) (node (lf 8117414157133615890572) (lf 4362592303) (lf 8855486620552901755048) (lf 16107044899)) (node (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 8121147495) (lf 1876163))) (node (node (lf 112711552966797) (lf 63225878470707) (lf 16443416787) (lf 3277107)) (node (lf 100615582834835) (lf 4501284810151336165402) (lf 778327) (lf 10940022812)) (node (lf 35736342732825) (lf 106115489988768) (lf 1135039063399366828) (lf 126455514972206)) (node (lf 58827026554891) (lf 14832738507) (lf 16712114393) (lf 131955220676686)))) (node (node (node (node (lf 4765048839) (lf 16643981413) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 14027448463) (lf 139104597278908)) (node (lf 927837190414786698) (lf 12685058227) (lf 118211594469526) (lf 3342701)) (node (lf 14563942553) (lf 68723839311925) (lf 893029) (lf 12885426206)) (node (lf 1400995) (lf 1026937276964864194) (lf 4501537042520552914994) (lf 105565599039546))) (node (node (node (lf 110511187370119) (lf 138554706460786) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688745) (lf 114912858284177) (lf 8658067569)) (node (lf 1812127763) (lf 12282290327) (lf 136903762043033) (lf 113259361976336)) (node (lf 12550627475) (lf 106115557138589) (lf 15504007335) (lf 12483584058)) (node (lf 56628003282983) (lf 5973352521) (lf 136905641320661) (lf 15369502784))) (node (node (lf 11476885643) (lf 132504104607917) (lf 14295916691) (lf 3350935)) (node (lf 99516339658901) (lf 16711688345) (lf 8389369941) (lf 13087473688)) (node (lf 3468267126628559273998) (lf 4228341791) (lf 549498535348551722) (lf 16643981347)) (node (lf 2751782921) (lf 12175202411205714526218) (lf 7986896983) (lf 1597546))) (node (node (lf 1171471) (lf 133602945179827) (lf 14832803989) (lf 3178821)) (node (lf 118209782161559) (lf 103916399583387) (lf 6376054815) (lf 105563585773596)) (node (lf 4362346525) (lf 811075) (lf 1974447) (lf 136351119769646)) (node (lf 102816082649227) (lf 15906513101) (lf 8389615723) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1da2421c461092d 0x1aea422c2450496 0x211642286b50486 0x211e21684f90821) (w 0x14b2424c3cb073d 0x20c114484b8bae 0x213e120836e909b 0x1ba2428c1c30a65)) (q (w 0x12d43764853896a 0x214c41548559072 0x215e125836e90a7 0xe7a42cc3cb098d) (w 0x175c2f5485b897a 0xd543b2485d8a92 0x13ec286485f86ae 0xd640af486182ea))) (q (q (w 0x209c21c86c490c7 0x1cc421c86b090cb 0x21a62eb863a90cf 0x14ba435c3550565) (w 0xfd4424486d8376 0x10ec21f839e90df 0x21ce1d0848690e3 0x1c3243ac24306dd)) (q (w 0x129c2f748778626 0x10e40c1850c90f3 0x21f61ae876890f7 0x21fe3c283630e3d) (w 0x200a440c0fd0939 0x202a441c5d70bb2 0x2216441882b0bc6 0x221e3bf85d90ee1)))) (q (q (q (w 0x22262ec85e70f35 0x222440585db0f19 0x175c2ed87929113 0x1e6c2f2882a9117) (w 0x7d4114488b9116 0xd5c1a98766911b 0x1ecc253850c911f 0xa2c00a48918f4e)) (q (w 0xaa42e948938342 0x225e1218226912b 0x22661e183cb0939 0x18f444dc5490be1) (w 0x150c24e489d8bae 0x5bc076815e913f 0xa7414648a186c6 0x84410a861c9147))) (q (q (w 0x229e18a836a914b 0x16b2454c34702a5 0xd641b648ab8b7a 0x1f2c19887b4915b) (w 0x22c616a81b8915f 0x22bc1a3833d0f3d 0x22ce2a985fa915f 0x5245ac33d060d)) (q (w 0xdb245bc7d30e96 0x193c38f48b986a6 0x22f632786dc9177 0x521adc35b0e39) (w 0x1e7a45fc1370276 0x1cfc45f48c18c9e 0x5245fc13d0f46 0x52461c7630fda))))) (q (q (q (q (w 0x523a1c7b70e86 0xdda39fc7a30e7e 0xd1431088c58436 0x22c616d88b0918f) (w 0x232627583e109ad 0x187242dc4b910b5 0x6dc2938529069a 0x16143b448cb836a)) (q (w 0x13fc3f748cd8f72 0x4c0a148cf8e4a 0x13f439348d1801e 0x1342467c8cf0a02) (w 0x186a469c383070a 0x1e2a46ac5270a52 0x1c7a46bc7fb0bb6 0x1e121a9c35306be))) (q (q (w 0x1c9a46cc7bb0bce 0x5246dc71b0bce 0xdda39ec7890e7a 0x237e1a288dd849a) (w 0x1e6a470c4eb073d 0x23963c688e3894e 0x239e41187631161 0x6e2474c32f0666)) (q (w 0x208c3b18781049a 0x23b62fe861091d7 0x19bc13d86590ced 0x23ac129878084f7) (w 0x20043a581b88cb3 0x1d2e33f838a8cef 0x23ae0cf81a10609 0x23be29385290c39)))) (q (q (q (w 0x6e2458c8eb1162 0x22c43b1c8230ec6 0x1cd2475c2d505b6 0x1cd2478c7270bb2) (w 0x23d638d88f38bb6 0x197e0d2865f0ce5 0x1c6a339c3e509ad 0x14a42d548f786aa)) (q (w 0xc1a47dc52311f3 0x13dc3d348fd8666 0x6740d082c091ff 0xe041c2849e9203) (w 0x24161b087689207 0x241e3e485d50f8d 0x24263c285db0f91 0x17ea485c5bd0b55))) (q (q (w 0x191c39a490d8b7a 0x193c32387c8921f 0x244e323879a9223 0xd1448ac25f06ed) (w 0xee61c083b8922f 0x246638c835f0ecd 0x24641b2835d0e39 0x24761f284d09237)) (q (w 0x247e18a83130e25 0x1c22490c5fd0c75 0x1ec2491c7ab0626 0x1c62492c70f0626) (w 0x1da2493c71f06ae 0x249e493835906ca 0x1ce639c876d0029 0x240648189010029)))))) (q (q (q (q (q (w 0x1d1e3e787470029 0x24a627b84fb0e4d 0x1cba495c4fb0e59 0x13ec496c7330a26) (w 0xa8615080e4925f 0x1c5a498c4fb0e55 0x191c415493389f6 0x148c29485a8926b)) (q (w 0x13cc1a58154926f 0x76e0ce81da9273 0x24ee2f185dd1011 0x1eac396812b0e11) (w 0x192c3238838927b 0xcb413e8304927f 0x1dc4253877e9283 0xe541cc844e9287))) (q (q (w 0x25162da85ee889f 0xbda4a3c32306d5 0xb9a4a4c31b03ea 0x17ba4a5c1ad0366) (w 0x16c059494d8956 0x15942af494f80aa 0x6b40d982e492a3 0x9a60f4826885cb)) (q (w 0xd20ecc1e503b1 0x216c24c49538762 0x2556228859a8933 0x18324abc4b50bdd) (w 0x115c1cf49598aca 0x2576137859c92b7 0x226a4afc1ed07ad 0xc6c17b49618c56)))) (q (q (q (w 0xa74152830692c7 0x259e0f4867692cb 0x8b24b4c1f10459 0x844101496b83ea) (w 0x19424b6c307061a 0x433586a98d52 0x13ec397496f834a 0x1cdc2da873492e3)) (q (w 0x194c328800092e7 0x194e13782b88ca3 0x8124bac5650c25 0x11d427a4977841e) (w 0x25ee11b836c92f3 0xdaa4bec26f0569 0x144c2b0497f861e 0x1ecc0fa877e9303))) (q (q (w 0x68c29185169307 0x26160e1822a8a2f 0x1c924c3c1c30565 0x186a4c4c4f909f6) (w 0xc4c1b5498b8b66 0x263e13b82b2931b 0x1c6a4c8c4fb0da5 0x914114499389f6)) (q (w 0x265e27388e0932b 0x13ec391499989a2 0x173a499c933002a 0x3b415a499b88f6) (w 0x267e13b82b4933b 0x262e2cd85631315 0x1c624d0c4cb0611 0x16cc30f49a389f6))))) (q (q (q (q (w 0x269e09f84d4934b 0x186a4d4c3a7132d 0x15724d5c6210556 0x6ec15949ad8ac6) (w 0x26c622885a0935f 0x18824d9c47708d1 0x9bc15949b58ac6 0x26e6187836c936f)) (q (w 0x136a4ddc47d0c41 0x25b24dec383070a 0x26fe186896d833e 0x1b224e0c3330c3d) (w 0x17c24e1c77b0482 0x90c4e149c58956 0x21144e149c7844a 0x258631a89609387))) (q (q (w 0x187c4e4c5b30bd9 0x273627d871e9397 0x136a4e7c3a70939 0xc6c37f49d188c2) (w 0x27562a485ec93a7 0x275e0178033093d 0x126c4ecc479073d 0x10924edc3fd1132)) (q (w 0x258a4eec02b0066 0xe7a4b1c6390c62 0x127a4efc47b07a6 0x18d415b49e18762) (w 0x9bc16049e38c72 0x279e0d682e893cb 0x17424f4c3f709a9 0x258a4f5c5fb0552)))) (q (q (q (w 0xa7c1a6496383ea 0x27be137830c93db 0x15724f8c3e10849 0x70c4f1498b9316) (w 0x17ec0f6855693c7 0x27d60f281da93e7 0x1b5400a49f78582 0x107424b46d58dbe)) (q (w 0x27e62d985ee883b 0xa941bb49fb8b5a 0x4354867e93fb 0x160c28a467f8716) (w 0x9c413a896e8d53 0x185c15585d284e3 0x1bc1a1814c84eb 0x69e0d3801493ff))) (q (q (w 0x28061bb81e905cd 0x280e2fd852913d5 0x8aa502c2870581 0xa1c1864a07848a) (w 0x282e19783089413 0x186a506c30f0c41 0x16f430d4a0f88f6 0x145629185149423)) (q (w 0x284e320864f0f95 0x126a50ac4390a19 0x216c4404a1788c2 0x286623e85a89103) (w 0x22e250dc45d09aa 0x189c1b54a1d8626 0x12a42844a1f8c66 0x17ea510c6310c4e))))))) (q (q (q (q (q (q (w 0xf1424d4a2383da 0x20c35b4a25893e 0x9ec0d24a278eca 0x2da13dc2990b32) (w 0x56a2ccc3fd080a 0x4940ad4a298c62 0x27a64f484da9457 0x56a4abc5db12ad)) (q (w 0x16c2516c4ff01de 0x175431d4a2f850e 0x134403083e69463 0x190c4a34a3389aa) (w 0xa8c2d385ce928f 0x28de324836a946b 0x104a51cc64d0c75 0x15942ae4a3b885a))) (q (q (w 0xf240234a3d8bfe 0x29060f58a3f804e 0x290e15182ab0609 0x56a522c08502b9) (w 0x29261af8a478256 0x292e2a484b50be1 0x2f405c8021008d 0x29361d7849e8043)) (q (w 0x122a527c2870b55 0x10bc2094a5181e2 0x2140af4a53810a 0x295e07a848a94ab) (w 0x56a52cc16f1459 0x143252dc36301ea 0x12d42844a5d8856 0x2986217850c94bf)))) (q (q (q (w 0x18ea531c4dd0a11 0xc3c3074a659236 0x29a61d1848a94cf 0x28b2535c4e30a11) (w 0x1a1c1c54a6d824a 0x29be300863a8d0f 0x1dea538c3630ec9 0xd8c4ce485d90ba)) (q (w 0x29ce0c2836a933b 0xad253ac4270a15 0x15242964a7786c6 0x217642e877694f3) (w 0x287a53dc1610a11 0xc424d4a7d82ce 0xec05b4a7f892e 0x29fc1db84968077))) (q (q (w 0x2a0e2d9860c9503 0x1d92542c4a10a09 0x2a1e48d8363050e 0x2a2620183f909a1) (w 0x1b5a545c42d0a09 0xe8c2434a8d85a6 0x2a461b18718951f 0x2a4e49383331235)) (q (w 0x16aa54ac3d90821 0x1d9254bc5c104fe 0x2a662f384a9151a 0x17ea54dc1610a19) (w 0x56c38c4a9d8a9a 0x2a860c2850c953f 0x3b40ad4aa38ed2 0x2a9e4cb8a10954b))))) (q (q (q (q (w 0x16b2554c2cd124d 0x131a555c5c104fe 0x2ab624b849f01fe 0x174a342c6850715) (w 0x2abe2d485b10546 0xdaa425c3a31095 0x19142f54ab182ee 0x152a559c5490bae)) (q (w 0x786296853303c2 0x12d424d80f90dad 0x2142094ab58942 0x2ae62508508956f) (w 0x134255dc36f0ed1 0x50426d4abd88f2 0x2b061d1852c957f 0x212a543ca870e31))) (q (q (w 0x139c30d484b8a92 0x29c653887189587 0x295a562c0f50ec9 0x9bc1794a578746) (w 0x295e52b8718958f 0x125a564c331060d 0x18fc31d4acb875e 0x2a445548764959b)) (q (w 0x2b3e42e877e9523 0x145a568c3a10829 0x3241504517870e 0x14560d185148543) (w 0x75a149c1a10525 0x14a42e741d7833a 0x174629485d08b9f 0xed228cc1a30a31)))) (q (q (q (w 0x68414843b58702 0x8060cf82008523 0x80a102c19f0409 0xe142344203833e) (w 0x7760ce81dc88d3 0xeda14ac1a10529 0x14a42e643b78702 0xa3e0d0828e8b9b)) (q (w 0x2252146c1a10519 0x14a42e948958a52 0x81e0cf82068ba7 0xf9a2bcc5270af1) (w 0xe0c43743e78706 0x155e292855690df 0x15d22adc5250ab5 0x149c2bb45758a4e))) (q (q (w 0x156629285588aef 0x270a451c1a11145 0x6740ec49c386ce 0x277e29489de83b3) (w 0x266a4d9c3851365 0x67c4bb499b8a52 0x1aa60d186a892ef 0x9d251ac5291469)) (q (w 0x193c430427588fa 0xf7e1bd83de90c3 0x16ea28ec51d0a95 0x14842dc454b8a42) (w 0x147e28f856a8b73 0x114a22ac37d08a9 0x6640e3445386fa 0xe961bc83a4838f)))))) (q (q (q (q (q (w 0x24e22b5c4fb1141 0x191c4ab407780ee 0x21ee325887a8b77 0x2852450c8e911d5) (w 0x240c4ed48eb8c96 0x252630089489273 0x122a13dc52104f5 0x193c284495789ee)) (q (w 0x285627c850c93b7 0x56a522c5011489 0x192c2824ad389f6 0x292e3238a4a95ab) (w 0x18ea528c4a914a1 0x196c0004ad78bce 0x197632e80008cb7 0x232ac6550001))) (q (q (w 0x19ac0d240018cae 0x19ae33681a48caf 0x692336c66f0349 0x1a041c541a58ce2) (w 0xe2e341838a8cdf 0x19ba32ac6ab0ca9 0x1a9c331466f8d56 0x635380008cc7)) (q (w 0x19b2335c6a70cd5 0x1a841c5466d8d42 0x19a634b86688717 0x1a1232dc6970cb5) (w 0x19f433a46718d2e 0x197633e865c8ceb 0x520cec19d0029 0x68c00a41ab8356)))) (q (q (q (w 0x67e0cf80148347 0x520d0c1a10029 0x1c5c00a41a98352 0x1a063a880148cfb) (w 0x52341c75d0029 0x1bdc00a46858eb2 0x1a863b080148d2f 0x52353c7550029)) (q (w 0x1c0dc40158d66 0x3600681b8800f 0x6e2008c0110371 0xe1c28a41b98e8a) (w 0x146629185188d57 0x28d2354c5230d51 0x14a413a46b388ee 0x68e1c381a284eb))) (q (q (w 0x19f20dcc7d70371 0x1f6c340467d8e46 0x1a0e3f386828d03 0x1a5a342c7e30d09) (w 0x1fac35046978e02 0x1a9e3ef86a68d43 0x21aa00ac6bd0029 0xccc45846bd8bb6)) (q (w 0x1c0627f8a5a8def 0x28ea1aec35d1291 0x66c13d471789f2 0x9ee0b98a448337) (w 0x29423a2c5d71495 0x23fc44847518bce 0x1d6615e88a28eab 0xb023aec02503b5))))) (q (q (q (q (w 0x1c0d047618056 0x17c10147d7801a 0x1406889f690d7 0x2c06a89be9123) (w 0x23fe2f2863a9163 0xc5445c49498eca 0x28ee1f184d6946b 0x292e38c80f50911)) (q (w 0x18ea528c0f10911 0x11d450c4a5b8bfe 0x16ac23b85b09433 0x2b6e07a8a7695b3) (w 0x18ea56ec5810edd 0x87c2bc4887910e 0xc8432f4adf8c3e 0x2b861a183768643))) (q (q (w 0x2ada571c57b0ef5 0x19743494ab78862 0x4400387388d27 0x15cc4354ae5801a) (w 0x1884573c307060a 0x2bae0b18a2c95d3 0x1882576c16d1459 0x3d40af4aef8666)) (q (w 0x2bce303863a95e3 0x28da04ec0590139 0x135257ac621061e 0x12240928af788a2) (w 0x2bee0778a2d15f3 0x25b6143896d1411 0x166a57ec3b3093d 0xb2c36b4aff8a26)))) (q (q (q (w 0xb5c16e8ae49603 0x3bc2444b038eea 0x11dc30f4b058956 0x2c26073849c960f) (w 0x2aca585c5b310b9 0x16043bb4b0d8b6a 0x2c462288486961f 0x1dba589c08502b1)) (q (w 0x180c31d4b158afa 0x1ce258cc779162f 0x2c6e24d8a7f019a 0x2c6a54fc0e7153d) (w 0x2c7626884d500c2 0x181431d4b1f88ae 0x2c8e289852c9643 0x2c9612f832f06ed))) (q (q (w 0x18ea593c0ef02bd 0x18ea594c7710bbe 0x2cb63bb8b2b8bba 0x171c597cadf0c35) (w 0x2cce09284d49663 0x186a59ac12509ad 0x4943804b378b8e 0x2cee228849a9673)) (q (w 0x173a448c0d71121 0xb2c3b24b3d8556 0x127a59fc363124e 0x2cf43104b41805a) (w 0x2c043b44b3d8c36 0x2b925a1c17502de 0x5fc4ed4ae58eea 0x2a2e545877a968b)))))))) (q (q (q (q (q (q (q (w 0x13c627884f3073d 0x283a34fc65f0d3d 0x2d1e59e8a0f88f2 0x125a5a4c1850dad) (w 0xdda5a5c3a108a2 0x1be41a38b4d84ce 0x60c0bc87690d6a 0x2b925a7c161030a)) (q (w 0x2aea5a8c2db05aa 0x16a2133c23704ce 0x127255dc5c308b2 0x17142d54b5381fe) (w 0xfc41f6841096ab 0x13c00d865c87e3 0xf9a027c4150822 0x11442d4441187f2))) (q (q (w 0x31c2294b578912 0x1ce2063c59d0b36 0x134426b84630276 0xecc07e849e88a7) (w 0x2d6e1fd80b496b3 0x2d257ec10315f9 0x131c1fd811f0242 0xf1435a886f1466)) (q (w 0x16b424f827b08f6 0x34c08087190146 0x18458d8afd0e72 0x118426884d5024a) (w 0x17543bb87650efa 0x1db431d85d70bb6 0x13743bf840b0eea 0x118c39c4887910e)))) (q (q (q (w 0x2d7e1d0849c96bb 0xfce1f983ed0ab9 0xdaa58ec4611639 0x15ec3bb4b6182ea) (w 0x18ec4438a8b0bae 0x16d44ac48878efe 0x1df407f8a1692b3 0x18ec2ed85d50eca)) (q (w 0x12844a184b50dae 0xb02443c77f110e 0x180c3bc4b6383aa 0x2d9e443877d16cb) (w 0x2b525b4c5b31565 0x10b42864ad5885a 0xccc51b876896d7 0x1c640b48621061e))) (q (q (w 0x28cc09e83f90df2 0x102c3b684d509a2 0x181c3b385ff0f02 0xcec1014b6d8ef2) (w 0x2db43bf4b6f861a 0x169c5b74b6d910e 0x133c1fc861b0c42 0xa1c5b14b7187ce)) (q (w 0x28a407380f50eca 0x4f437c871902d2 0x1ce45b884d7024a 0x181c3b385ff0f02) (w 0xc225b1c4670ef2 0x292c3b24b718666 0x50426b80631412 0x250c3b8862f16c6))))) (q (q (q (q (w 0x11443bc86070ece 0x2d9c5b688870816 0x187c2d383069497 0x2db62bd8a8a96c7) (w 0x250c5258b7389ba 0x2dd630387789497 0xc1a5bbc515145d 0x2ddc3b34b79827a)) (q (w 0x1d925bbc76d16ea 0x292c3bb8b7714ae 0x2d9c31787711286 0xaac2e94a57910e) (w 0xe8c5888a5696ef 0x221c3178a4b0eee 0x1272525c9430ee2 0xa7c1484a578766))) (q (q (w 0x2df6186830916f7 0x1c625bfc3ad0939 0xbf43104b8195a6 0x127c1d985150b62) (w 0xfe43c084c701fa 0x28cc2ff83930732 0x1d9c09f87390ef2 0x1354268806116ea)) (q (w 0x1db45b38461163a 0x2e0e52588870816 0x2e163c085ff0ef1 0x12f436b8b4f0a11) (w 0xc225a7c4dd092e 0x185c0a089d100c6 0x14542d885a91126 0x2e1e23083ad0756)))) (q (q (q (w 0x2e1c24b84a1169d 0x1dd43b68b85132e 0x2a1424b4b4f88c2 0x2742542c42d09ba) (w 0x2ad439c8141152a 0x2a141d083ad1516 0x1dec2168b85132e 0x1d9c5b38461169e)) (q (w 0x1db45c184dd16ea 0x292c443877f0eea 0x292e09c8308910f 0x362542ca2b060d) (w 0x3542344a8b81b6 0x35c4584a9589ae 0x2ad60738b3a9163 0x28c259dc3d909ad))) (q (q (w 0xf9c26b4b4f8c06 0x11a400580d516cf 0xcec5724b759466 0x2e16271850a9707) (w 0x2e1e27684e9073d 0x142a5c4c3c713d5 0x182c2ae4b8b885a 0x182e2b6861a8abb)) (q (w 0x135c22883d91315 0xa74149498b89aa 0x10b45714b8d8582 0xeac25d849c971f) (w 0x185413385949723 0x1dec35a85530bf6 0x109c216842f0942 0x221c26e850b0a12)))))) (q (q (q (q (q (w 0x2e4e092815c84cf 0x2e5625d84b7073d 0xe7a5cbc10314ad 0x1c02260c4c30982) (w 0x2e662288b339666 0x21225cdc47d13d5 0x27aa424c47907fa 0x27aa5cec3950aa6)) (q (w 0x1be42748b870a9e 0x142c3ba876d02d2 0x2a542684b9f89ba 0x2e861528ae4952b) (w 0xe841f18b5d092d 0xf642a78847073e 0x1db458f845313d6 0x4440af4b5d8eea))) (q (q (w 0x2d7437c4ba38152 0x1d945cb850b09c6 0x18ec2ef87710bc2 0x1df44438781085a) (w 0x2e960b78a8c96bb 0x18ec2f0876516ba 0x1df4443857b0ef6 0x2e9e09b84d496bb)) (q (w 0x114c1f1873908c6 0x2ea62508a1488a7 0x5bc36b84bf1651 0x1dec216850d110e) (w 0x2d74594c4a10af6 0x15740634b5d8efa 0x31e0f083a3081a 0x1c643be8b5d1659)))) (q (q (q (w 0x79415f81d6881b 0xbe24e8545005e 0x134426a83e31635 0x39c29c849c83af) (w 0x135c0a087671492 0x75c231873907c6 0x153c1cf84530df2 0x2e5c58f87750eda)) (q (w 0xa4a229c887174a 0x125431082c10676 0xe7c0eb857308c6 0xb4457283ab0a86) (w 0x114c2fd82a9005e 0x1dc43bb8765163e 0x18ec2ef85dd0bc2 0x146438c877d0eea))) (q (q (w 0x75e20688870eda 0x1df40eb8b291659 0x2e3c5cf41d78e32 0x10363be8b2d110e) (w 0x103459684a116e5 0xeac017440d8efa 0x1be40b48266805f 0x75c206899709de)) (q (w 0x75e38c87750eda 0x99e2e483370c3d 0xc1418480d30521 0x114e0778956881b) (w 0x75e3be8b6503ad 0x14e61ca83cd13d5 0x17422aec2850581 0x2d243b44b1b8556))))) (q (q (q (q (w 0x155c0d785d0963f 0xd241a58ae49653 0x2d261e38496965b 0x276a5aec4670b61) (w 0x9842ca4b65830a 0x187a2b8c57116e7 0x5fc3b44b8f843e 0x2cb457286f9068a)) (q (w 0x153428a4b9f854a 0x17cc56a85a90ef6 0x14525d2c4a10eda 0x2b925d5c5a90af6) (w 0x165435a82650ae2 0x14145d6c427085e 0x2b543bd8bab0b82 0x2e5454484a1174a))) (q (q (w 0x11843b68775110e 0x13ac5084ba583ae 0x2b8c2508ad4975f 0x2e943b885e30eee) (w 0x2e960738ad295ab 0x16a428a8537093e 0x1b5c0b7876d0be6 0x17045d64bb1897e)) (q (w 0x2ea4216877b1756 0x49438c816f1762 0x12fc26a8a890dae 0x1dd43b68461172a) (w 0xb3455186d69753 0x179c3b284a105a6 0x2b5426e8ba90ee2 0x2b8c216888703ae)))) (q (q (q (w 0x2ea43b885e30eee 0x2b5426e888703ae 0x11845448b949547 0x16a42b28a8295ab) (w 0x2a042a685370ef6 0x1de4205876d078e 0x2ea624b84dd0f02 0x2c7426e8a830bf5)) (q (w 0xe7a541c7810aca 0xaf43b24bab87fa 0x1ddc28a85e50b62 0x2ea4541877b0af6) (w 0x1db458e84610936 0x2a82541c7790c5e 0xb3436b87690952 0x137459a4aa185a6))) (q (q (w 0x2ea61438306966b 0x1d942168aa1110d 0x75c54187710bce 0x178c3bb8ae3110e) (w 0x221c0eb8a830ee2 0x11845a489969507 0x2a863ba876d163a 0x2b944cb8b8f1421)) (q (w 0x1d943bb82c70a9e 0x2a843b885e70bc6 0x2a0c2de85fb1446 0x75c3ba876d1546) (w 0x296c3bc4a83910e 0xe8c58885a89547 0x1e02571c7770a2a 0x2d265418b119546))))))) (q (q (q (q (q (q (w 0x2b565ca8ad5175d 0x1b5a5b6c4a116d9 0x2b943b482e114e6 0xc3c10f82a51606) (w 0x2db426e8a110c3e 0x221c0eb8b490b7a 0x16f456a877115c6 0x1dd43b684a11692)) (q (w 0x2a0e541888703ae 0x2b9458182d9163d 0x2c7e03880b295c7 0x2db61878b9f06d5) (w 0x13bc37c817f0a15 0xb7c3b48b6d0c3e 0x1dc428284a90dae 0x17ec511842d1542))) (q (q (w 0x2d240eb8a830b7a 0x15bc30e4aa1910e 0x2e0e1528b8296db 0x265c1cf856d1421) (w 0x14542d48bad88ba 0x2a843bd854d0aa6 0x16f42fd87750eda 0x221c0eb8a831692)) (q (w 0x187c10f8ba09543 0x288c55084dd1422 0x75c5418b490b7a 0xc08241d7910e) (w 0x2a0e0b78718910f 0x1ce2550c3e11529 0x152a5a4c0970126 0x152e2cd85a10532)))) (q (q (q (w 0x2c3a5d0c5c7073d 0x2ebe0eb876f0bba 0x2b72528c4a914a1 0x2cc41cf4add83ae) (w 0x2a861cc8aa09663 0x2cde4cb8b37073d 0x2c663be8baf1631 0x135a5d7c2ab060d)) (q (w 0x1acc3114bb1970e 0x37606e80d89767 0x1342476c5b511d9 0x19bc3444bb58832) (w 0xd141a08ae48d13 0x2ee61998304976f 0x16e633886a50b71 0x2524352ca831519))) (q (q (w 0x75c3b785810eee 0x1e0428487790bfe 0x88405a49498efe 0xf54232861d1692) (w 0x27cc2d48ae3173e 0x12fc28a85fb1446 0x10e436b85810d6a 0x14140b08a83084e)) (q (w 0x1dbc3ba876d0a12 0x25242de877b03ae 0x2842546cb190efe 0x16f41f084c915be) (w 0x2b7c439842495bf 0x16ac22880d71692 0x1ddc28a85e30b52 0x109c21c86b515ba))))) (q (q (q (q (w 0x16f454687710a0a 0x1dbc3b6877f1292 0x21ce3bd8b1903ae 0x252628a8b0b0b51) (w 0xccc1bb825d1141 0x1db42308948951b 0x1c645a18ac49293 0x21742d98b56958b)) (q (w 0x142456287770bae 0x2b744a487710a2a 0x217658c876d10e6 0xa6e14d846f0b71) (w 0x21ce23281010935 0x18324a4c5bf0b51 0xefc21986130536 0x1de42b286a50a16))) (q (q (w 0x1dcc31785e50eca 0x1dfc3bd85970ed6 0x1e0456e8aa30eee 0x127214dc85d1632) (w 0x16ac3b28773857a 0x27cc28a85e5078e 0x2a643b88add0eee 0x16f42fd87750eda)) (q (w 0x21742508b190536 0x268430f4a998efe 0x18ec30387671706 0x16ac14e8ae5114a) (w 0x2a6456e85150b52 0xa6c2de8a230ef2 0x128458c876d0efe 0xebc5a9429b90ba)))) (q (q (q (w 0x175c2ed87770eca 0x250c25a86d71622 0x75c3b784a10bd2 0x2c724d0c29b10ba) (w 0x1dd43b688431352 0xa6c2f489431342 0x75c3b7885d0942 0x75c58a429b9632)) (q (w 0xa7c146429b8536 0x2686145830c90bb 0x2caa4d4c26f0b41 0x75c3b78b0f0bfa) (w 0x278254cc7810efa 0x4dc38c8739174a 0x118448e84d5024a 0x1dbc27186f909ba))) (q (q (w 0xa6c3c08a9903ae 0x2a662338ba68e73 0x2b743bb85e31545 0x1ce63c087390ee2) (w 0x2a8e06a80cd1499 0x2b161cc856d1679 0x2b3e2d985bd159d 0x2e0256fc3990af1)) (q (w 0x2b8e0928a4d01ce 0x131c1d38a9f093d 0x216c57185151576 0x134426a83e1024a) (w 0x1db458e846115aa 0x2c6414d84dd0eea 0x2a7e0eb876f0e72 0xd32571c8eb0d69)))))) (q (q (q (q (q (w 0xb6416f8b83043e 0x288c36b861f165a 0x250c25485bd1422 0xbd2585c7710942) (w 0x49417e87670c0e 0x87c13785791192 0x186c30f85ab061e 0x2b3c3bc81d70ede)) (q (w 0x2b7458585150afa 0x1db439c8b19153e 0xa6c26e81d70ede 0x1d94352877e8e73) (w 0x18ec3bb85e50bae 0x1e043bc85ff0b02 0x75e39c81d70ede 0x5d43b488c716a1))) (q (q (w 0x2a0c36b81610e32 0xa6c26e873903ae 0xa6e4a2877c83af 0x125a352c8850c75) (w 0x125a39cc3a708ca 0x187a3b3c461074e 0x100c30e4a838b92 0x15542f9839f176e)) (q (w 0x11e43ba876d07a2 0x187c2b68ba0953f 0x154c2aa8bb70c42 0xe7a567c7750eda) (w 0x2edc1fe861d08fa 0xf342c98555159e 0x18722c9c7750eda 0x15542c68bb70bea)))) (q (q (q (w 0x2b7612f8b028b1b 0x17ea581c56f1605 0x187a585c61b1092 0x2c0c2ca4b0f8b8a) (w 0x2b3e5678add95ba 0x1da45678a9f15b9 0x1dec323877f0c9e 0x2a7e32087810c96)) (q (w 0x15b41cf84731465 0x1de42288afe959f 0x1df42d984d10eee 0x284430d83f50af6) (w 0xf2c4248acf166e 0x1dfc3bd8781153e 0x1db4323864b0c82 0x75c31486270eea))) (q (q (w 0x2b3e06b8468953f 0x75c325857d0ef5 0x163456e4a9f953e 0x1da43bf877b0f02) (w 0x193c323864b0c82 0x19043c0458d83ae 0xb745db4add83ae 0x125a581cb030c42)) (q (w 0x25563be83c312aa 0x25543b884a90a0d 0x1ddc3bc877d0a26 0x1b5c2bd85b30b7a) (w 0x18a431382df0bf6 0x5f426e8593084e 0x111435a84ef0df2 0x193c3b48b03132e))))) (q (q (q (q (w 0x1db43ba8add153e 0x75c325877b0b1a 0x141c323877e8a0f 0x86c30e41d783ae) (w 0x163621c8b848a0f 0x183a2c9c3311235 0x29c23b6c6330c5a 0x1db23bac1d7059a)) (q (w 0x634571476d861e 0x164c37c477982c2 0x97435a459389c6 0x1b5c161887b15ca) (w 0x75c1b18b3f0eca 0x18b44a246b583d2 0x1ad438c49458c6e 0x5bc58087648d6b))) (q (q (w 0x18b4284495586c6 0x142254fc16103ae 0x1c640eb862d12aa 0x164c35a837692ab) (w 0x164e3bd81d712aa 0x1b5c35ac2cb14e1 0x164c548877f096a 0x1e0454f859383ae)) (q (w 0x138c3bc86f892ab 0x1e042c9877b12aa 0x12d43ba877e8b27 0x75c35a86d70b26) (w 0x1be61d8849c8b27 0xc223baca6309ad 0x7c4114477983fe 0x2a4627189da92ab)))) (q (q (q (w 0x143254fcad10939 0x17fc4ba4ad1896a 0x2b76047815c92eb 0x1972571c24306d9) (w 0xdaa580c12d025e 0x8f432b4b03863e 0x8f40d24b118472 0x177459041a58472)) (q (w 0xc2414f830c962b 0x44006873c9633 0x4f41844b1d8f22 0x2c760038b1c9643) (w 0x2cae23d84730b51 0xc12596c29f0c3d 0x2d8c26a4b3f8506 0x2d0e277813d067a))) (q (q (w 0x1c6a58ec7911639 0x9745704b4982ea 0x2d46145830695c3 0x2f40f783d50041) (w 0x25c049873c83df 0x1cf44498b5c96a7 0x17042d54b578f12 0xcb458e4b638506)) (q (w 0x34c1824b81865e 0x87403d4b838612 0x2c725cfc14f02a2 0x16ea5d0c2d505b6) (w 0x2d1a5d3c73512e6 0x165c2898ba7135a 0x25c426683d90c62 0xf8442d8991172a))))))))) (q (q (q (q (q (q (q (q (w 0x1c8c49889291312 0x16cc2dd49ad89f6 0x14544d687330b52 0x2e5439a84cf0a56) (w 0x26241f0885b1322 0x13ec39189311252 0x2e9e2c0872c935b 0x26b627d8989135a)) (q (w 0x1225dbc9e51325 0x254c024c12103d6 0x107c49483b1093a 0x16140ec41219312) (w 0x26a220fc9890b02 0x27324a9c6310c6a 0xa941b68007065e 0x7344a98305061e))) (q (q (w 0x4f437a817d083e 0x89c0f881f50e3a 0x18e431581210376 0x24bc4b8873308a2) (w 0x160449589e108c2 0x1ac412289311252 0x15f439885851346 0x212421d84d71312)) (q (w 0xec424e87231262 0x4861c989891252 0x2eda20fc17d0de9 0x18e411585a10386) (w 0x9144a9c6310c6a 0x277403f80970d62 0xec409089a9884a 0x15f4398873308a2)))) (q (q (q (w 0x118449785851346 0x1604495892913c2 0x21644d441219312 0x24bc0908b9510b6) (w 0x1614398892b1346 0x1c8c498857d0b02 0x115c22883b1093a 0x26244f084610e66)) (q (w 0x24e45da41219252 0x11e420e4939893e 0x1c8c1cf845709a2 0x107649889291312) (w 0x26b449981031325 0x125c42484d5019a 0x24e420e83e50832 0x24c41cf84571312))) (q (q (w 0x10ec21f89290e46 0x33449944199312 0x152431a8b22883b 0xa4212443b8e6a) (w 0x1c7249cc3b113c2 0x258e092813f12c6 0x24cc0a0835d0e39 0x25c44b1c12512c6)) (q (w 0x13445c386f509b6 0x266439b85851346 0x106449c87231262 0x136a4d4c9291312) (w 0x127c2128093083a 0x24a449c89a9074e 0x157a20ec4191312 0x1c742b189a983ea))))) (q (q (q (q (w 0x18c426581410812 0x7c44a887368813 0x1b420480651192 0xe7c4d18971125e) (w 0x24c21283a70b0a 0x24ac39189310c62 0x1cc420c89890b02 0x24a420e846108ae)) (q (w 0xec404b842480db 0x24a4231841c8813 0x24cc2be806c883b 0x26244948409083a) (w 0x15f44c4406d8832 0x10764cb84d48833 0x24aa4a8c1bb0455 0x1cc44c4858112c2))) (q (q (w 0x2e5439a84a10832 0x1b41f08929092e 0x273639189311312 0x24a408081031265) (w 0x26241d389cc93bb 0x18d44c549cd9252 0x27744c94bb58c62 0x24ac4978bb493bb)) (q (w 0x118426487330b02 0x262449489cd099e 0x27724e6c06d12e2 0x24a424b849f135a) (w 0x29e24d6c98907ca 0x14ac28a8abb125e 0x1cb24eec9290c6a 0x12dc39a89dd075e)))) (q (q (q (w 0xec449980cd0936 0x115c26a89ad0742 0x24c44e6839f132e 0xf941f087231252) (w 0x1064398898900da 0x2e5421d8732939b 0x334069849b0b62 0x28f221dc4630e46)) (q (w 0x10ec50d8a3d925e 0x24ac28a8933073e 0xe841d783b1074e 0xf6439189291262) (w 0x1cdc4c483e507c2 0x25c420c8731139a 0x16c4399443b80da 0x2e540678735161a))) (q (q (w 0x118c24b849f0942 0x286c5574a798e46 0x12d4586873308c2 0x28f25dbc7370e6a) (w 0x26445db8b951086 0x145453c89331102 0x1c8c49489310a56 0x26241f283e107b2)) (q (w 0x1064398806d12e2 0x145621d89cd0e6e 0x26b24c8c5811311 0x26444958515099e) (w 0x1cc2036c06d0876 0x12844c489610afa 0x24a424b8b950e6a 0x27221dc7231262)))))) (q (q (q (q (q (w 0x136c42484251272 0xf8424b858509a2 0x262449489310876 0x17ea04ec06d0e46) (w 0x1284287443b9736 0x2e1c4b186f48a1f 0x161426884db1346 0x25c439b87231262)) (q (w 0x262404e83a70762 0x262404e84211252 0x27ac59489f2813b 0x18d44b9859a8a2b) (w 0x2e5429c492b8c62 0x138c4ba4539873e 0x4ec38e86f50636 0x124409089330282))) (q (q (w 0xf841fe84d70a2a 0x24c431585390726 0x118c39b87231312 0x1cc4494846108ae) (w 0x9144a889528a73 0x1fc28a89a30922 0xe4c1f084250b0a 0x14ac4c489310c72)) (q (w 0x24a422b846108a2 0x6fc0f9865e9273 0xe9434585851346 0x157c2cd801f0b6e) (w 0x18c431a852d0a5e 0x1c544c4840b09ee 0x280a2dbc5650e52 0x2e541dd85b70a8e)))) (q (q (q (w 0x24c429c8939073e 0x24ac22b852b0e46 0x25c439b806d0d62 0x1ccc49784190e62) (w 0x274228892908c2 0xe9c24785148a73 0x24bc20c892b0a72 0x114423084570e66)) (q (w 0x26244948931013a 0xa8c148409d8a56 0xa64335868c8a57 0x6fc2b3856907be) (w 0x157c2b0859b0b42 0x18c431a8639044e 0x14e638e81f50533 0x91439487150816))) (q (q (w 0x7c44f785a08ad3 0x1c5431886350532 0x15a412287330e52 0x1ccc228840b0996) (w 0x50429c429988c2 0x102c025829909ae 0x1ccc22887290e2a 0x264a14cc24508c2)) (q (w 0x48408180e713c6 0x1cc44d182991266 0x1ac44c4857d0b0a 0x24bc231897100da) (w 0x2ed2090c92908c2 0x24bc09084cf0992 0x25c449484610e66 0x277439a4121813a))))) (q (q (q (q (w 0xe841d38b31073e 0x134426a83e1135a 0x2744c489291262 0xa6639881210e46) (w 0x1bd424b817d0a1d 0x13744cb84ef074e 0x106439884390532 0x262449489310c56)) (q (w 0x27403686b10e46 0x1b64c48ba70242 0x158204ec47909a9 0x13ec036412183ea) (w 0xa661fa844880db 0xd4204ec09d073d 0x68220cc217053e 0x11d45d5450f819e))) (q (q (w 0xa3229cc4db09ae 0x15a62d885a90546 0x126c2dbc3c5076d 0x18c6231862b893e) (w 0x16c231ac4610b61 0x19ae23085a90546 0x1184335828d0b61 0x1a360ff8b7c8d17)) (q (w 0x27238ac24b1469 0xf9c269409d93d2 0x24a60bd8a1c8e53 0xec44f084730939) (w 0x24be1ec85609257 0x2e32498c3ab073d 0x6fc4b7493393ea 0x90c45c41bf838a)))) (q (q (q (w 0xde434483a4838b 0xa44151861c874b 0x24e60e185308d13 0x25461e883c70939) (w 0xbca4a9c6171635 0x884032496183ea 0xb42db4963842a 0x2e322dbc49f0936)) (q (w 0x2724b7c9330056 0x240c24f849b0756 0x25c61218228813b 0x1aaa4c4cb6f060d) (w 0x11d426b49918b02 0x11a24c9cabf08d2 0x1aac2d549a388ea 0xe7c22e841c935b))) (q (q (w 0x139c583841c939b 0xada4eec9bd072a 0x15cc31049e381e2 0x27960dd89e493d7) (w 0xee24f7c3c70771 0x16f45274a03878a 0x1b0451686ac943b 0x18fc5374a3d8d62)) (q (w 0x21c04786b094df 0x1c9404186be94f3 0x24143c24a7994f2 0x192c5b5485f90be) (w 0xd941b0871a920b 0x2c6e047815e960f 0x2ca607a85e70911 0x2dbe38f81730d75))))))) (q (q (q (q (q (q (w 0x1c0a528c5e714a1 0x2e6e3d287250256 0x1ebc398812b0e19 0x1ff45358702974f) (w 0x2ed623085a89757 0x2ede3dc808f0e3d 0x2eee1b283591199 0x207400680070d05)) (q (w 0x94c1268006977b 0x94c12687d6977f 0x2f0e39580109783 0x1ea400680070e7d) (w 0x34003867c978b 0xd8c5e1cbc30e56 0xd6c38d4bc7963a 0x8d42c181dc86b7))) (q (q (w 0x2f2609f867c83bb 0x10b431c862d0a15 0x1acc2b98a329797 0x138c39b861f0c42) (w 0x1c943988bcb09ba 0x1bd42c2857f060a 0x28ca5e6c1f90e46 0x1acc2b98bcf8b0a)) (q (w 0x138c3ce861f0c42 0x7e4182878909ba 0x15fc3c587971796 0xd8c37d83630b0a) (w 0xddc0b0818b179a 0xb541658bc7065e 0x1ad25e5c2db05be 0x1ad65e582cb160e)))) (q (q (q (w 0xd6c1b1835f0f05 0x1ad616586b51797 0x19f25e2c0111789 0x1cac5df800d0022) (w 0xb2c1268b1d06c6 0x1ad635a82db05aa 0x1ad4538cb0714e1 0xd6447b46b58596)) (q (w 0x2754396487f90fe 0x187423e85ce91ef 0x4fc1864b078c42 0x1ccc4b985ec979b) (w 0x1cd431b862d050e 0x18dc31685ec97a3 0x25cc2d5873297a7 0x15245e88bd30b66))) (q (q (w 0x2b043934bd58e6a 0x86c26582350b6e 0x1c9431b861d0c3e 0xaec49689c90e5a) (w 0xc141848287057a 0x1cc42a48bd50676 0x160c2bf86a90e5a 0x1cd45e181f90b0a)) (q (w 0x18dc316871d0e46 0xb4c162892706a6 0x2f5e35a887f059e 0x1c5ecc0110e85) (w 0x2f6e3df81f903fe 0x2f7631b862d13a9 0x1f245ee85830f81 0xd6443f892705a6))))) (q (q (q (q (w 0x249a5efc6b517ae 0x2b043dd4be18b06 0x15cc289802d1102 0x16430e87c30e86) (w 0x152428382351776 0x2f7c2d98be10f82 0xa1c15d87d70f8e 0x18dc1828b830612)) (q (w 0xb4c3e487b70f7e 0x21fc16282cf17b6 0x2f5c1ac879f124e 0x2f625ddc6b506a6) (w 0x2f663df8007001a 0xcec5dd857f0f89 0x2f6449383530f3e 0xb141678bd706b2))) (q (q (w 0xb025ddc6b510fe 0x22525efc1d101f6 0x1f1a5f0c5ab15b2 0x2f742d985b5149e) (w 0x15fc35487c10f8a 0x1f245dd87cb0b06 0x2f5c1ac87b70f3e 0xd4c493887f05a6)) (q (w 0x35c26d46b58d6a 0x2f5e217850a9777 0x1eea43ec87d0f3d 0xc125f1c7c10746) (w 0xcec2064be5854a 0x26ee4dd85ce97cf 0x15e25f4c8a5042a 0x187410184030afe)))) (q (q (q (w 0x80a5f5c8a50c3e 0x188410a85790afe 0x2fb65f5839908fa 0x132c5c7cb8f0c35) (w 0x16d45ee4bef8d66 0x2f9614e8be497bb 0x2fc60f481e50469 0x1fda4ddc9bb0b99)) (q (w 0x16da5f9c42f0872 0x1aa42d54bf595fa 0x1c4425a86d097ef 0x21f6447887c97f3) (w 0x2982447c9510ab1 0x1eba530c6390c5a 0x12ec0244bfb8e8a 0x16a2024c49d006a))) (q (q (w 0x21ea5fec49b0bee 0x160c3154bff896a 0x300e232862a9803 0xf9a0eecbf103b9) (w 0x35c602c4db13d2 0x30260e882c0980f 0x17ba52fc4e314bd 0x2512605c6370c5a)) (q (w 0x15ec3554945896a 0x1e5c1b0877a981b 0x1e341b08770981f 0x304e2de861c9823) (w 0x1e4a60ac3a30f15 0x8bc5f24c178a26 0x187420185789833 0x30761548c1b8c3e)))))) (q (q (q (q (q (w 0x1b6260fc3370609 0x1ad43694c218d6a 0x308c1b18c209847 0x308e0688c049843) (w 0x30963cb83630e61 0x29c2613c5110abd 0x21fc19683771832 0x18e43168a5e9853)) (q (w 0x1bec16e81630f36 0x30841bb83311702 0xdda52fc36310fe 0x21fc52f879d0666) (w 0x94c5e34a5f86c6 0x29c46148a5f049a 0xcb460e4a5f90fe 0x94c60c8bc69703))) (q (q (w 0x3066538887f049a 0x308624d8a7f0209 0x18b427189750e5d 0x19f2614c737061e) (w 0x3092615c0950122 0xccc37a857f1852 0x297c60c83770662 0x8d252fca7110fe)) (q (w 0x9540e58c19812a 0x30b64cb86209853 0xda617c13b09ad 0x113200cc3c10032) (w 0x112201bc44b0726 0x296c39743c18732 0x113602181228897 0x142a52dc33d1641)))) (q (q (q (w 0x6441bb4c318c9e 0x193c487871f05be 0x1bd40be806d0a16 0x30c438f4c338d62) (w 0x1bd40be8c3304be 0x15bc31084dd09de 0x1114358806d084e 0x29e4120888c9863)) (q (w 0x1c7c2bf87190e5e 0x30c419d83450e3a 0x10f622286b1087a 0x1ad4618c4ef0321) (w 0x2a4c493862106ee 0x97c4934a938afe 0x111421e8a9304a2 0x7d4397443d8ade))) (q (q (w 0xcec38e83530452 0x1c7c358824114f2 0x15bc21e8c2d068a 0x1c62549c7230e56) (w 0x1c662be8a930afe 0x28ca0a1c0610285 0xe7c273861b08ee 0x10f438c84410886)) (q (w 0x10f62b7872b0e46 0x11062ca857b0ab1 0x15662e483370c39 0x259238cc64f0c75) (w 0x15fc549cbe510d6 0x30d60368b649867 0x30de3698b650e3d 0x1654327818514e9))))) (q (q (q (q (w 0xb840f4871f0da6 0x1554511861505ba 0x30da53ac06d09ba 0x1b426e82dd05c2) (w 0x29ca53aca750942 0x21fc3698a738c9e 0xb84168830f0e3e 0x1cba61bc61f05ba)) (q (w 0x15fc4934c39962e 0x29d42fb8c369877 0x1ccc2f08c38986f 0x21fc036864f1873) (w 0xb74168871f0e36 0x2f0c61b8a230b7a 0x30e2619cc33186f 0x288c2de82dd1176))) (q (q (w 0xb441ad871b00da 0x17242fd435b9866 0x13c44c686f49873 0x1b4c32781850c3e) (w 0xb5c16c871f06a6 0x17243958723054a 0xd6c5e18c390aa6 0x30d21adcc330e3a)) (q (w 0xb5c38f84dd0942 0x2f0a619c2d90da6 0xd6e1ad8c3314ea 0x30dc2e482a50c3d) (w 0x614510435b86b6 0x30ce222839e94eb 0x14b261ac13d09a9 0x4f438e4c378bba)))) (q (q (q (w 0x30e619183150dea 0x156a61ec3490c3d 0x7b62fc81ed07a2 0x156e38e86010e6d) (w 0x2dc0c6805500f9 0x17e61c983c90176 0x30fe32086471081 0x31063d984ab0db5)) (q (w 0x310e3cd84ab0db1 0x1a82622c2eb1795 0x1bc2623c6d50956 0x1b8a624c4a70952) (w 0x12d43694c4b896a 0x35c1494c4d8e6a 0x202a627c2a30b4e 0x1fba625cc491896))) (q (q (w 0x22da628c6e10952 0x40433e4c539202 0x315e2c1872c98ab 0x2a0262cc35f1899) (w 0x316262dc497078e 0x31661a98c45059a 0x1bba62ec4a90dd5 0x1ad462c4c5f8952)) (q (w 0x1ac42c686f498b3 0x31860b0818f0316 0x318e1a1833f1785 0x2f0a03dc40700f5) (w 0x319e16e8c6585ae 0x2a92634c3630e5d 0xe8c4ab4aa582c6 0x149426285fa98d7)))))))) (q (q (q (q (q (q (q (w 0x31b61cb8529073a 0x31be3c683550f75 0x1ac2638c4dd09a9 0x1e2a639c175030e) (w 0xd7263ac797085a 0x4ac17a4c778256 0x23c3c54c798636 0x172e2e5839e98f7)) (q (w 0x101c039834d0c41 0xe4c1cc84c498fb 0x14661c3851898ff 0x254a354c3870d51) (w 0xb2c5d0495388fa 0x2dbe6398b6e9743 0x2b0a00cc1df0031 0x190c51a41df8b86))) (q (q (w 0x15c62218570946b 0x23b23ebc0110fad 0x18fc4ba48ed8c7a 0x2b0e27f8b2892eb) (w 0x2e72594c1031811 0x1b42c94b9d872e 0x2c0e31e8b028b27 0x2412578c4ff15e1)) (q (w 0x192c5c5490589f2 0x26a630389a89717 0x2202514c6331451 0x234c51948818012) (w 0x2abe49b8aae9467 0x25623a8c4f70ea1 0x14842dc49598c06 0x114e25484528a43)))) (q (q (q (w 0x1c522dcc3851759 0x26f429c47158c9a 0x2eb61aa88748a73 0x27724b8c35712e1) (w 0x6cc5c049dd873a 0x2a460bf8a909703 0x28c25fac02917e9 0x18fc3064a318c7a)) (q (w 0x2ade2808ab69813 0x1842582c4ff1609 0xd5c1144c818c86 0x32161aa836e9907) (w 0x2c9a0dfc199037d 0x191c28644ff89fe 0x2c4e27e8b12964f 0x21d25bac8d316e9))) (q (q (w 0x192c6304c8786ae 0x31f603a8c7c98c3 0x262a3aac93f0ea9 0xc050498b8c06) (w 0x14085409f813e 0x6e43eb40a18212 0x42e27b8a508213 0x30023ebc36315e1)) (q (w 0x13e45c54a518b0a 0x256632289589717 0x2eb2346c00b0d19 0x17f45184bad8c9a) (w 0x30062ec8b049463 0x28da5c2c6411709 0x17fc5664c89830a 0x322e2ee8b16959b))))) (q (q (q (q (w 0x31f2643c64d190d 0x177c58b4c7d880a 0x323e10a8578991b 0x3246199832d0ba5) (w 0x2f12649c1690e25 0x174c2d54bc58f52 0xa45a04c9595b2 0x325e0e88b8c9683)) (q (w 0x326631c862d14d5 0x326e3fe842f0d9d 0x203264ec31b11d9 0x2b9264fc705170a) (w 0x20b2650c2c90586 0x246a651c7fd0746 0x3112652c2eb0afe 0x10b450a4c45859a))) (q (q (w 0xd4e6228352994f 0x29a2622c42d0829 0x41a534c6390c6e 0x226c3964ca98052) (w 0x18b42c187310e6a 0x329462c835f0c6e 0x265c51d435386a6 0x246a1afc00f139a)) (q (w 0x23b21a9c35305d6 0x152441e489b89ba 0xd3430f4a3b9052 0x34008868098b3) (w 0x2efe129824d177e 0x329640887c10586 0x1c00680110d41 0xb0c1668cab9042)))) (q (q (q (w 0x302a656c1e9049a 0x13bc30f4caf896a 0x32ce23b849a9963 0x187a65ac4a71931) (w 0x101c03e4cb7932e 0x32ee15d83049973 0x29c265ec0cd060d 0xc1a65fc57f059a)) (q (w 0x6cc4a0886b90d6 0xb0c5384cc1865a 0xd945e14cc38afe 0x2c941648cc59942) (w 0x330c2bf8a711236 0x15fc6628a70998f 0xa1c5f04cc59986 0x332e2b786209993))) (q (q (w 0x1e0639b83650f01 0x332451784cb0c41 0xc1c1828215181a 0x25cc2f74ccd850e) (w 0x15bc4dd8b6c999f 0x33343998ccf1377 0x330c31b862d096a 0x331466383731236)) (q (w 0x1cd42bf8a710592 0xd9435a86d3197e 0xa1c6068be09987 0x18b43c0829b199b) (w 0x12d4538891b0c6e 0x330c36b8cbf0efe 0x302a14dc6b50afe 0x12d414d8b6d0b66)))))) (q (q (q (q (q (w 0xb246628cc706e6 0x1b5c65f877f14e2 0xa6e35a857f1986 0x29a23c0c4c9092d) (w 0x16d4411491b8956 0x2ef265fc821103a 0x4435088c30b6a 0x32fe65f8007001a)) (q (w 0x8d203cc0790445 0x330e02c8cbb9976 0x1c00680110345 0x9f40844cc58a46) (w 0x333e008819c998f 0x1e522e8c4770ba1 0xd8c37d4c6998d2 0x319c39a4cd18dea))) (q (q (w 0x1b4c3588bff19a7 0x63414d8c250c72 0x2f2c52f887f0316 0x335e2c2878a99ab) (w 0x1adc21c80a7010a 0x33440c68cd506c6 0x8241058327041a 0x2f2c52f816114e2)) (q (w 0x82643f829b184a 0x118419482970521 0x30d433d830701ae 0x13843c68671027a) (w 0x12a425984af09ba 0x18e4316887b0a16 0xc3c52f816106a6 0x82e21c878f0f0e)))) (q (q (q (w 0x1b62106c66d0cf1 0x30941b386b70416 0x62c0c682090536 0x2f2c52f887f19a2) (w 0xc240fc8cd48413 0x33441048363027a 0x8261878bcb14e2 0x822105c5830f25)) (q (w 0x1614538420989c6 0x1e2c1b18724864f 0x145623e85148653 0x2b02336c56518d1) (w 0x18dc393872d125a 0x2f1c0fc840c8cf3 0x1e4a33dca711796 0xc1a560c72d06c6))) (q (q (w 0x246a5ddc13f1776 0x1c6c39a872701e2 0x1aa45da4cd58da6 0x297c0b08b8a99b3) (w 0x21fc14d8c251796 0x161419442098412 0x826538820919b7 0x21fc14d866d1849)) (q (w 0x31a410489748cdb 0x31a643f829b184a 0x2f2c590c3311641 0x118453f4cdd90fe) (w 0x4a4093865c99bf 0x33862718b8a824f 0xc9c1948cdd19a2 0x30945e58a5f02c2))))) (q (q (q (q (w 0x2f1a193c87f0536 0x12d43cd8a23053a 0x183c2d9850d0942 0x1adc36c83070872) (w 0xcc40c6818b027a 0x18b463484e319a2 0x297c0b086390c66 0x82443f829b184a)) (q (w 0x2f2c19381f90cda 0x3ac32e420994e2 0x19b609e84d68653 0x2f2c52f863918c1) (w 0xd8c43f829b184a 0x12d46694c618412 0x18e40c686b111d6 0xa6c6128a5f02c2))) (q (q (w 0x29c419381f910fe 0xc9e10483631796 0x31a2669c5b31769 0xc9e1938cd109c6) (w 0xd8c1938c610da5 0xc8c4ba42098412 0x31860a0830c864f 0xc2261dc29b1875)) (q (w 0x1cca634ccc70672 0x31a4186495992b2 0x3346143830498d3 0xc0a66ec18d06ed) (w 0xb1c5e14303826a 0x18b461c837099c7 0xc143b9867899cb 0x1c940fc821719a2)))) (q (q (q (w 0x160c1a9871d0b0a 0x339e04a867c8ee7 0x151c15e89510cf1 0x33402c867c8cf3) (w 0x33a6160830d0052 0x8d43548a4f0cf2 0x155c1e883c70ee6 0x7e42c285830e4a)) (q (w 0xd4c38e85471552 0x33a438e4679835a 0x30e439b477386a6 0xdc42ce85b30c3a) (w 0x60431b86330c5a 0x9bc38f86b50da6 0x1cbc39687330a26 0x8dc2c183050612))) (q (q (w 0x334412786b10436 0x85c0fc824d10fe 0x249c1b8c3530e3a 0xe8c5fa87268b3b) (w 0x1fc02c84150cfa 0x114465d840b0c72 0x2e0c496826f0b42 0x18dc31983050612)) (q (w 0xd4c38e8cd10e66 0x7e443f84310b3a 0x16761a9871d124e 0x1594319892d0abd) (w 0xaa42d54aa98e5e 0x30e61688ce297eb 0x32ba60ec1b31839 0x7f45f58ce38b66))))))) (q (q (q (q (q (q (w 0xb3439a86b50da6 0x33a61a9871d065e 0x33ae35984cb0c3d 0x127c48183c513b1) (w 0x12ac28449d98936 0x1cac30f89d90e4e 0x1ad436986390c5a 0x5842b982bd0e6a)) (q (w 0x33ac583821b06ee 0x33a46688a0b060a 0x1c741618bc3065e 0x1b4c67182cd06a6) (w 0x338e16687350d6a 0x33ac24d894d0e4d 0x282c182899b057a 0x187c10a85b319a2))) (q (q (w 0x18b467184dd15de 0x1cd435a86d30c6e 0xb0c5e1832f059a 0x1b4a4a6c3530e3a) (w 0x1cd4671c6b5195e 0xcbc668873312e6 0x25ce16683530e3a 0x1cd42888cc912b1)) (q (w 0x18cc2af872f0e6e 0x159416683530e3a 0xa6c39887370e5e 0x63427186f492b3) (w 0x33a45ff86b099d3 0x7c4107837712b2 0xcbc4a6873712e6 0xb0c39887351786)))) (q (q (q (w 0x1c7431c829b059a 0x18e635a86d306a6 0x331c61c8be11551 0x1c7439581f103f2) (w 0x1cc4354860906a6 0x249c2c1872d0afe 0x299c668494d8c72 0x1dce3b9823492b3)) (q (w 0x1c74319862d12b1 0x1cc4397856506a6 0x15943b649598afe 0x1db44ae83048edb) (w 0x18cc4ac8733125a 0x1cc41a9871d0c6e 0x160c396872f0afe 0x92c672476d924e))) (q (q (w 0x19f404a86b10302 0xaec1b882351986 0x1c7418283091706 0x1c7c35a86d306a6) (w 0x2566493857f0e62 0x19e42fd84a11931 0x1ad436981770576 0x5045e446798e3e)) (q (w 0x19e4186877303a2 0x256419c82170dea 0x2f545e1876d0b66 0x1cc4396894d17ca) (w 0x1c742bf86a90b06 0x182431c892706a6 0xa9419d8bc28cf3 0x2542ce86b08edb))))) (q (q (q (q (w 0x1cc465d8cc30cfa 0xc24396857f06e2 0x16140fc85830e4a 0x249c3958285198e) (w 0x19e439b876d0c72 0x2faa1b8c3530e3a 0x7e40ff8bc30552 0x1cdc3b68371060a)) (q (w 0x1c7431c89270cf2 0x246c393437186a6 0x39c33e8b290b3b 0x1c7418382c1019a) (w 0x79435a86d306a6 0x160c39682d10e6a 0xb2449385850e4a 0x16cc5e9463986e2))) (q (q (w 0x7fc31c8bd117d6 0x1cb42a483530e3a 0x1cc416887350b06 0xdc416489270afe) (w 0x2f4c20189a48c73 0x2f546688b070af2 0x6bc1a9871d0c72 0x1cb42a486a9035a)) (q (w 0x1cc416887350b06 0xdc416489270afe 0x1c9c4d885b68c73 0xaf4399892d1096) (w 0x1dcc11a826f050e 0xd4c38e86370c66 0x161439281e903ca 0xb4439a85830e5a)))) (q (q (q (w 0xb24493857f0e62 0x2ca462a467986e2 0xbec16080e70b3a 0x1c9431c867903fe) (w 0x1cd42c185850e5a 0x79416482d1124e 0x1b4c1a9871d06e2 0x335466d43718d6a)) (q (w 0x16761b88a710d6a 0x29c40fc8c6718ae 0xd4c38e837110fe 0x187c26585a88c73) (w 0xb9c2de86a90cf3 0x160c2ce8ac08edb 0x2e0c148876d05ba 0x18e45f28309060a))) (q (q (w 0x297c1b98a710d6a 0xdc4104873710fe 0x2d022cec3530e3a 0x16cc671463988c2) (w 0xdcc10487371836 0x21fc538857f14be 0x1db61a9871d06e2 0x306c5838adf0b9d)) (q (w 0x252c3b687348ee7 0x33623b6c3710d6a 0xb7416b867b0b7a 0x297c1b98a710eda) (w 0xdc4104873710fe 0xdc62ce83530e3a 0xc322ceca890af1 0x23b439b476d819a)))))) (q (q (q (q (q (w 0x246e07f86d29097 0x24b63b9821b160d 0x31c24a6c2450d61 0xb245e1495988a2) (w 0x18ea4aec32f065a 0xe8c392497386e2 0x26c62538508934b 0x15ec39685e50895)) (q (w 0x1b44ae871b06e2 0x112e19987370c82 0x1cba4aec64112e5 0x1cdc036895d0bfe) (w 0x25ce4ba872e92bb 0xc3c225873109c6 0xccc39b83310dea 0xb7416b8cc48897))) (q (q (w 0xb1c1688cc494cf 0x8542c182029553 0x2b7e19b83069583 0x27425a0cbaf149d) (w 0x1b6a5d7c05f00c6 0x1b525e4c35314be 0x1c373800d0022 0x1c3534bd18dce)) (q (w 0x2f5640a8011001a 0x67a61cc1f91705 0x325262ac011000e 0x315e16682c9198a) (w 0x4400680070e8d 0x70c3c54c718fe2 0xd4c17b4c998fe6 0x246648c81d685ef)))) (q (q (q (w 0x1422661c3531119 0x26a266ac06d0c4e 0xd4c4b04cd98a26 0xd4c1b0878292c3) (w 0x338e2398a3299b7 0x15bc572c57f15c9 0x2f12672c2dd05ae 0x15ec3408cd91772)) (q (w 0x242c341819f19ca 0x424008800717aa 0x15bc66281b9001a 0xb7416b85270ac6) (w 0x17940e1898e99cb 0x2ee45e2898f86c2 0x67c340890b177a 0x33141668b1d0342))) (q (q (w 0x33a616b82dd0372 0x228c485898f1779 0xb3458e82eb19db 0x33be16b82dd198a) (w 0x1ea4678c3330c39 0x1c294881119de 0x339416e82d719d2 0x33c46768bc499d3)) (q (w 0x33a400685291022 0x33141668b1d19ca 0x2072674c2d705ba 0xb3458e898f176a) (w 0xe742628811198a 0xb7c1cb85250bf6 0x442948cf1178a 0xb5c16e8ce519d2))))) (q (q (q (q (w 0xb7416b8ae50af6 0x15fc33d81d695cb 0x1b416e82cd05ae 0x339457283451826) (w 0x1e342f0899c99d3 0x22da676c8090dc6 0x26f4610812514b2 0x241c280130dbe)) (q (w 0x1114111899703fa 0xa6c0c8843d015a 0x2c940da82df059a 0x18742fa85950bee) (w 0x2b9412f8ce5068a 0x180c3d6443d89de 0x179441446df8c0a 0x3d407686e299df))) (q (q (w 0x265c007820699e7 0x30c405684450446 0x18742fa859506ee 0xd1412f81b505be) (w 0x33a41128ce515ca 0x178415a40ad887a 0x7d43ca443d84ee 0x2b43104ce98f06)) (q (w 0x2b66728ae5068a 0x1ab2572c6470a15 0x1e9a672c17d02f2 0x33d636d871d01de) (w 0x33cc36c80ef0f19 0x56006801499e7 0x3400880070d01 0x445de4cf79022)))) (q (q (q (w 0x1e6c0e1882a977b 0x27a44ec84d499f3 0xf444214cfb88c2 0xf2c42143c7878e) (w 0x140420b4cfd8786 0x29be1a98a6e99ff 0xda217ac35305e9 0x26dc1824d018486)) (q (w 0x34161418b549a07 0xdaa683c1c313c5 0x5b41b54d0982ce 0x284c2e489109a17) (w 0x343e04188629a1b 0xdc2688c35906e1 0xd4c31d4d1386ca 0x203465887049a2b))) (q (q (w 0x17842f388089963 0x3466036863a9a2f 0x17ea68dc12b05e9 0x1f1268ec5290a4a) (w 0x9aa422c9c7108a 0x9641bb49c783d2 0xe141c88aae9a3f 0x7f46684d21870e)) (q (w 0xa1c2d64d23865e 0x349e35482029a4b 0x1052694c25d06ed 0x6cc4f34d2b8746) (w 0xd4c679815a93cf 0x88410d80b89a5b 0x34c604187269a5f 0xc82338c4df0ce1)))))))))) (q (q (q (w 0x10cc3434321863e 0x138426f86869a67 0x29762588a5c9a6b 0xc1a338c4e10ce1) (w 0x39c5024d37826a 0x24be0f8892e9a73 0x1c1269dc3d90e2d 0xc3c198897509c6)) (q (w 0x34fe09786509a7b 0x190c6a0c35306d5 0x342c3714d43862a 0x4ac3824d4586a6) (w 0x35263008d149a8f 0x233a6a5c3531a31 0x49417a48cf8b0a 0x353e1a186769a9b))) (q (q (w 0xd0c6a8c2db0ced 0x23fc3c64d5386ee 0x160c401860106a6 0x355e2bf88069aab) (w 0x354a6aacd550c7e 0x1e9a6a9c18b05aa 0x33b2467c8cf1aaa 0x1e3440482771aa6)) (w 0x93433b4ced8f4e 0x354e6a982d504a6 0x6aac1bb0469 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,564555065922452710034360025104),(12,1188999232510689289),(16,515043509127709532471063355532),(23,70126220951342823417389230),(27,131955422773392),(29,62870636635062723996123271),(36,616559126632581996418067185799),(39,8295738284802350148030596496154642),(54,95),(59,9334975834338937225364),(60,4787153802823830210221431613161610),(61,1067447679351627914),(78,8523422700980447428758),(79,113261375783055),(80,117659959230615),(86,139104932995265),(99,148112384208340102012529485600803426861523084094229770030329487432),(110,64383048328715367900954771),(132,1026919683100868776),(133,47834259185689),(144,4501487493026295537711),(147,123615100178952994481725446),(161,914332989407846546),(205,37178785752499914044407826),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,122105197422654854925770786),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(220,107214464712872),(223,2089335797133173826439968242941962),(226,38689795484595757036986400),(227,10847144912192706764806),(235,95663820357678),(236,126456052433063),(237,1035923583082487942),(238,6715407572583371096198),(239,139104530301141),(240,7301964598591474057116801623982150),(246,16108036313),(247,70427603630808318149271692),(256,102266259734699),(257,95669055742090),(258,102266125508746),(259,102266259726474),(260,12214837311),(261,100067303014454),(262,11695686131284848214050),(307,1139547609687875765),(308,864788446912544912),(312,16616688732438838669006218255830958086),(314,136355885326525),(317,355818457503318033),(326,837769598330101906),(327,1089973376620331187),(328,1089971177462849682),(329,1089973376486105234),(330,1089973376620322962),(332,941365585442832528),(333,16174817343),(336,116560246309013),(370,136352328237229),(378,549472143847866394),(379,549472143847800858),(385,6936818042713054355603),(400,123617277192009961460531234),(403,4612194984015327404061),(404,1012654900665982928595003260938),(425,516155),(429,1139547611097038878),(430,4612167936026263920666),(431,9335147001364232749195),(440,516126),(453,14794739153262386675778),(466,247614002861602096447494873094),(474,1035945575865450695),(475,1035941177416278150),(476,1035945575462789254),(480,959381633421082768),(483,133606300901577),(495,1486230763086635018),(499,113263389532298),(504,423389497565749318),(505,549497984988717133),(516,7933036814230610911367),(518,8929070911221921120426),(520,130305953980554),(524,9298023808193931911324),(526,9335079437474217869466),(527,85764121804817),(541,76171514204269013838307544),(542,517948045967941654),(544,74962293209714411527602344),(549,106115557187614),(550,65289410570967669760229521),(551,131955691233424),(553,531472589483401241),(554,1522279351851835410),(564,1089988771796639890),(588,564565645425489045818807885974),(608,9187505488733100589209),(632,9335079443521531822237),(639,3210012709596625575950),(643,1139544858761240749),(647,873796744135131270),(650,41875732793879927379801613684080050376),(651,16242229475),(652,1982691),(654,13282196226605859799080),(655,13429788193594314162220),(656,297140974714950986839901093940),(661,1103514961828012178),(668,1026935627563204762),(677,7545363418564829420328417107804242),(683,1080992019110232232),(684,1139547610761617589),(685,138550948356126),(686,842273746773524627),(692,8966135548799832473746),(693,30238650343438),(696,1085495067303846033),(698,138554573168844),(699,138554573168812),(700,131957301805228),(710,38690238422644998065594385),(713,1135039060446134318),(716,8154384215269987958920),(718,131957301854380),(731,8486470663288824971407),(732,76473745663681218561597640),(733,66528238559257),(741,76473598022154291630325941),(742,1135043461982863540),(743,1117027414004367540),(744,1135041812513841332),(745,1135043461982617780),(764,4219238909606520932819894937985166),(773,1139544862318362829),(789,8486470663288824971398),(792,8486470661086043594886),(794,133605831139506),(796,133605092352135),(808,14351864145614343323654),(809,6604465837232600956950),(810,14499438098204019736582),(811,14315123789751604543522),(812,9298028306845622304814),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(817,3252489),(820,3318043),(821,133605831139509),(822,120959836577949),(823,14499591248083033849922),(824,14942425704639981224002),(825,120960171851915),(826,3350823),(827,963869287847886934),(828,9335151513211942437019),(829,8929070908473007734847),(830,80273610948638),(831,2028448957264014187361744988487686),(832,1035908187906162790),(833,1089951383434608754),(834,1080944184179867760),(835,15052993570294320398402),(836,76473487377709849090875538),(837,8966135551548611543186),(838,8929066404873044705419),(841,12507189738243388162054),(843,702641815480746012),(847,13466573562360965169186),(848,1116972981198831736),(850,74961887282221612415041598),(851,80273610948714),(852,1859759),(853,1884387),(857,136355885244595),(858,1253439),(862,544971292731129894),(874,684627416971264024),(879,12483256435),(891,1139516821147582617),(892,972895730904776839),(896,391843406298734618),(906,4612194960923368357905),(907,62127709175822),(908,549504032034005054),(916,8117513261617339646090),(924,8966090515553747280019),(926,819735405792378934),(927,837749804301860922),(929,864771402066083904),(930,66528037625881),(931,927821796849270862),(933,14315123807345938333762),(936,47833453879321),(938,74962256217134969624412192),(940,102266595106962),(942,1035923583082487945),(944,824256598411174023),(945,1135006073687965820),(947,1094493471136932041),(950,842270998262898835),(953,76473708765688919074701484),(954,7453178230496327041056),(956,846779546028163211),(960,995414279334748358),(1003,391843406298734606),(1057,133605160050886),(1058,8855301942176215605295),(1059,62127709175878),(1060,1026942225639678146),(1061,9297704011932618948638),(1062,2287612463763440263185),(1063,4722659250933439135761),(1064,4353895526037841174575),(1065,1117019161626460249),(1066,1117024659184681049),(1067,4722875425365826994193),(1068,1117012018828288152),(1069,8412692696941886718105),(1070,851282596369686674),(1071,105565331505215),(1072,48383880863775),(1073,3468280637427441385486),(1074,1080990364070625361),(1075,131951059673118),(1076,4722915988551550877758),(1077,6936818042713322913963),(1078,752166015937077346),(1079,1026940026280878283),(1080,8412670175645416308881),(1081,1094493471136735379),(1082,4722875425365827117088),(1083,8855139778499468304443),(1084,576527280676700247),(1085,508958440845156369),(1086,105565599940671),(1087,12886392895),(1088,8412683683694915035271),(1089,126458199482487),(1090,136354878636151),(1091,819738705199775883),(1092,136353804632183),(1093,136354878374007),(1094,3947882487389555646478),(1095,9150634525731381903510),(1096,1035943925054292115),(1097,8965991420966902775942),(1098,138555110105300),(1099,4169256928722152669222),(1100,118211527385238),(1101,995364245246730300),(1102,563016481458937944),(1103,1040450275608158358),(1104,869297543963680892),(1105,102266796662930),(1106,139104596893867),(1107,4722929468561355661344),(1108,76472675527300427052957836),(1109,1139547611231568050),(1110,4722659249833994616863),(1111,851266649557827642),(1112,116011027513491),(1113,1121530463808848073),(1114,1139513522008596634),(1115,963850593868234838),(1116,4722659249834732945440),(1117,12885958686),(1118,105563317870616),(1119,86322065752122),(1120,105565599572026),(1121,1134987379708313724),(1122,1067459227176771744),(1123,1139531664957218976),(1124,139102114128026),(1125,1139536612692541596),(1126,105558351282222),(1127,7896044233145682206806),(1128,107214867234971),(1129,1802435),(1130,16980418780),(1131,1117005969500332110),(1132,963875885588340800),(1133,117659958960158),(1134,869298093920985248),(1135,1139516820342284448),(1136,9335079443522337177794),(1137,1116992769119412278),(1138,1117010367546597430),(1139,1135013220513423484),(1140,869298644481941628),(1141,508958440845213713),(1142,563016481593065532),(1143,16980418748),(1144,136353804115998),(1145,136347428249630),(1146,136351656632350),(1147,69517957539324481074241566),(1148,133606032556210),(1149,16309330098),(1150,1139516821147631770),(1151,4722915978655341985847),(1152,7932924192900087103622),(1153,14430003350),(1154,62128313196576),(1155,1117025761380720704),(1156,1116998272918937664),(1157,1139547611231699122),(1158,1139547611231748312),(1159,16644055070),(1160,16644571265),(1161,136351656714294),(1162,1085473625686253728),(1163,1139543209829310624),(1164,102266259095598),(1165,968374535332282392),(1166,120960373612683),(1167,1134992872366907451),(1168,4722929497701970853950),(1169,8486340029205837258813),(1170,8929061886975671803965),(1171,12886327359),(1172,4722659249284238778385),(1173,968391031765778567),(1174,76473708765688919074701489),(1175,914324740788543586),(1176,69823878766432928203858114),(1177,599232499111764944048062873734),(1178,136354877939814),(1179,16309330130),(1180,4353900032386247614511),(1181,133055269232743),(1182,1035930179346415643),(1183,16644964481),(1184,869297544702107818),(1185,1117010367009726510),(1186,563016481592827929),(1187,562985691710226461),(1188,1121529913046376658),(1189,136351657074840),(1190,648580472037040158),(1191,6494024117452704669832),(1192,128107534688406),(1193,134706416558269),(1194,770149624362426382),(1195,531473140380385302),(1196,10335526995),(1197,8412683687543608770754),(1198,16912400414),(1199,7969930299079226892424),(1200,4501487472134567903279),(1201,8744666513181148037259),(1202,12550840474),(1203,963869288183464022),(1204,770149624295243790),(1205,3947882487389488463886),(1206,8965959893570152513674),(1207,599232499111764944048062873743),(1208,508942495175229454),(1209,563012082002788382),(1210,563012083009683516),(1211,102266461053066),(1212,1135028616293875868),(1213,6530723898583773839392),(1214,806209208646557718),(1215,851250702679785504),(1216,4501523526773063106602),(1217,9150422825756194070571),(1218,3800308532600855977998),(1219,4353895506245625200687),(1220,9334894772295564476554),(1221,76472675351636949022367842),(1222,4722659250934244442141),(1223,517970585956311087),(1224,1859791),(1225,73147908202978552159813771),(1226,4169243409676597600270),(1227,1139536064882999490),(1228,9335079437474352136386),(1229,1117027414004408500),(1230,531454995955179545),(1231,4353949549441422123030),(1232,1094477525197996179),(1233,1089992620221554834),(1234,927798153926205470),(1235,120960373448851),(1236,486447590205251631),(1237,139104060407989),(1238,134156727926962),(1239,752166013118111794),(1240,4722911470107778277408),(1241,1103514963975757970),(1242,139102986403949),(1243,806209208646557734),(1244,6973445756352802979872),(1245,76473708765689468830515373),(1246,1597594),(1247,842270998531358858),(1248,1139544860908855483),(1249,1080959577744744497),(1250,4722911483302723117081),(1251,1080969475564880044),(1252,1103452285571088488),(1253,76472675504764834313846888),(1254,76473524235177996792119450),(1255,972895730905194646),(1256,133605092835482),(1257,7084252354570109820987),(1258,4722911483303528636519),(1259,118211594215559),(1260,8412710711340798935190),(1261,423388948413816864),(1262,139102516641946),(1263,1103501219409182857),(1264,968389382498336903),(1265,4353823448651587174425),(1266,100615380688935),(1267,136352328163480),(1268,14094540954),(1269,1139531665762648237),(1270,7084401006900636123292),(1271,1049465171377447046),(1272,936862535705477262),(1273,75264635363109006095352008),(1274,126455515504774),(1275,8486326530506415587462),(1276,1103452285571088472),(1277,73449991975810790912344152),(1278,106115020226720),(1279,58337054090517623562469515),(1280,74960522106096258303393944),(1281,1035947225669755014),(1282,1094477526070509718),(1283,4169243409676329164814),(1284,1094477526070542490),(1285,869297544030929050),(1286,139104060407869),(1287,139104060383445),(1288,1139547611231781084),(1289,16913006721),(1290,576509136184401952),(1291,133605160050838),(1292,133605831188693),(1293,133605831123098),(1294,9335174031210079281335),(1295,67624327675936),(1296,553993337540182041),(1297,136905573990569),(1298,118211594494102),(1299,6715398548333900587023),(1300,553960348433203222),(1301,5718914035301942026262),(1302,3210012709596625584153),(1303,1094498968359362743),(1304,563016481593081918),(1305,120960373604556),(1306,562985691509030944),(1307,544971293200973856),(1308,4501537040869876047934),(1309,9150675058121249792105),(1310,64683139808133501899980816),(1311,109412682498185),(1312,13355909257),(1313,134702725243050),(1314,2914864804417272758289),(1315,28412044422938897871511574),(1316,3468253615829677219862),(1317,846779545692643467),(1318,1040449725517127830),(1319,1099011914909311159),(1320,968389380350853254),(1321,423381800648433681),(1322,28412671625748202878320657),(1323,1040450275608019079),(1324,391847254522282009),(1325,139100771664029),(1326,4722911470106905747488),(1327,102816552321087),(1328,396360202146021393),(1329,995365892702011424),(1330,6862972492132048093278),(1331,136904432951468),(1332,3800425643785434161174),(1333,4722929484506018873373),(1334,5718882510104550432793),(1335,563014832191422523),(1336,12215238719),(1337,35738289143833),(1338,553993337540452377),(1339,531454995955179542),(1340,113259361722383),(1341,725149915059814488),(1342,553978492321259549),(1343,118761685926023),(1344,69521204589670402503540930),(1345,1139547609687883957),(1346,465521978620834229968569622550),(1347,1094473127419174958),(1348,15906521293),(1349,63475173277808086433841299),(1350,76471679376098848704438396),(1351,35667112131297494145056847),(1352,563001636373930013),(1353,102816485327020),(1354,1089992070465749194),(1355,1121529913046130869),(1356,133605428011155),(1357,725149915059781712),(1358,1121530463808970968),(1359,65289927034733297062764558),(1360,1089992070465708237),(1361,1040449725315375251),(1362,28412044404923949471973401),(1363,76473745663678469782438082),(1364,136904432869548),(1365,1121529911972389045),(1366,74961333870937287085834423),(1367,9298276039463033012434),(1368,4722659250934311526425),(1369,544999334170386520),(1370,118761684885527),(1371,508950193568473105),(1372,977351494192562208),(1373,1139544311555875029),(1374,119311307522250),(1375,115462278439051),(1376,130307631440010),(1377,396364601467789343),(1378,9335169527061703000269),(1379,6604483851631446155306),(1380,869297544366366874),(1381,1040450275608510671),(1382,4612217505313006010430),(1383,1089988771796639923),(1384,4722911470106972520473),(1385,279240771163602966),(1386,76473745663674070997852354),(1387,4722915973707069898807),(1388,133605831123122),(1389,531472588476923935),(1390,28412671625756449282711578),(1391,1139513522210095258),(1392,869289846577012881),(1393,38689795484596856615723040),(1394,544987238133006368),(1395,76473302770657523882410158),(1396,76472675581359017757655214),(1397,3210012709046735552537),(1398,3210026236888182112281),(1399,1139540462862344379),(1400,3210012722241076453390),(1401,4722897966455855759419),(1402,76473265944686529046102048),(1403,14765211731),(1404,66495273933792749386162198),(1405,4462422295065642622761284552351769),(1406,1040449725516931207),(1407,36876591452328371157786706),(1408,123615100291544634567647238),(1409,4612230989720588820512),(1410,4464643538428000198681),(1411,9335169527061367193780),(1412,118761685827607),(1413,626472924513747514806054297794),(1414,4612231017211802476632),(1415,1139544311153000629),(1416,117269494144196338226946082),(1417,26297051306314062910111761),(1418,4722884453457950392379),(1419,4722897970854774947902),(1420,102816485294234),(1421,28412671625756449282711574),(1422,819754099772031030),(1423,53199119357155448965939336),(1424,106115422830749),(1425,4353949574183454040134),(1426,1085473625619144864),(1427,544987237864570912),(1428,968374537145409671),(1429,133605831155925),(1430,1139544860908757171),(1431,1139544862251253964),(1432,626472924366137526820678467778),(1433,8117513196186397573151),(1434,13556752411),(1435,76473745632148872733720770),(1436,698105774689484831),(1437,14765211723),(1438,9335169527061367455956),(1439,1094478076094881962),(1440,73450582312183786861117594),(1441,139104529899677),(1442,423388948413816861),(1443,9335169527061367455961),(1444,100059920646177),(1445,118761684885575),(1446,1085473625686147217),(1447,4722911481653657059390),(1448,1094478076094660755),(1449,7637771781922016583734),(1450,1139544311555596466),(1451,73450582312183234219262006),(1452,1040449725516685447),(1453,62871706699349633019265160),(1454,133605830836371),(1455,118761685434439),(1456,576496490592567327),(1457,1121529913046163637),(1458,423388948413816857),(1459,990905181410640010),(1460,1103448436743397464),(1461,4722875441310490812448),(1462,1139544862318100653),(1463,12886081569),(1464,1139516821147566234),(1465,8892393620597372199057),(1466,8929215041255417430220),(1467,1135043461982617789),(1468,103366643826845),(1469,1089975025887764626),(1470,8929066404872709161106),(1471,972895730502123655),(1472,1139542660073611445),(1473,103366643761299),(1474,563001635836788765),(1475,1026942224498704541),(1476,623997044361353740367232049351),(1477,62128581632032),(1478,8929061901822569136274),(1479,139104597278893),(1480,1121523315238314134),(1481,5718914035301942026254),(1482,9187505488733838868674),(1483,1040450275608289415),(1484,8116959251233207746591),(1485,927843788289327131),(1486,9298280542513911234761),(1487,544755278406032920444406988938),(1488,106114416058422),(1489,15620234283016632912183898308027228174),(1490,680077630741143578),(1491,1080966175620202523),(1492,1094478076094898330),(1493,623984045235502475384292229152),(1494,508942495712141344),(1495,133605092581515),(1496,8412625134700467560602),(1497,76473708738656327737770163),(1498,134156727894231),(1499,927847080649941007),(1500,1139516821147631786),(1501,111063292403859),(1502,8929251051358054056050),(1503,69521647212432485109850214),(1504,564559297937638673671957897362),(1505,98967590600734),(1506,837768498281513018),(1507,819754099772031039),(1508,819743103312715800),(1509,12483739711),(1510,102816283967635),(1511,990907380434223279),(1512,810742502202212376),(1513,66528238960703),(1514,98967590600810),(1515,4722789871817454780433),(1516,864790096045736000),(1517,58035339234529919429312576),(1518,4612231017211802476607),(1519,824256600088977543),(1520,1135043461848514738),(1521,8486466149785069477952),(1522,12550840490),(1523,76473487157030168680571050),(1524,76473708765660331235451051),(1525,1139544858761191562),(1526,1139527816330961034),(1527,9335169510015111635099),(1528,96218677321870),(1529,131955220422673),(1530,133605830860978),(1531,1099011912761753775),(1532,1116978479696125980),(1533,8855274891438641856537),(1534,9187573047676051800214),(1535,544997683627237393),(1536,544983389170819097),(1537,73450730012249808406995078),(1538,115462546604170),(1539,927839939864977546),(1540,4612235521361185701980),(1541,66528238829631),(1542,1974499),(1543,1080963977804906559),(1544,963870387493060671),(1545,1139547611231781052),(1546,7600878270131204579382),(1547,8486321992267675230262),(1548,6494042137350181625991),(1549,1139544862250991788),(1550,139104328581301),(1551,1139513522210095274),(1552,7969961829223346929810),(1553,927826195768303754),(1554,131953610063935),(1555,1022384192871030826),(1556,788223404620783751),(1557,788210208870621214),(1558,9335115476166841483452),(1559,120959836332171),(1560,1139532212565377168),(1561,72846193301957052991029393),(1562,120960373448861),(1563,517971138665267270),(1564,846779546028318867),(1565,1974335),(1566,1139544860908757149),(1567,16913465473),(1568,9150422813659485626426),(1569,9150404799260976144438),(1570,508958440241545230),(1571,74959009283906837427200087),(1572,136349643120727),(1573,136353804386393),(1574,136349643120670),(1575,134704335896755),(1576,963883580156223566),(1577,6752183951195412414550),(1578,68915929865476964667949194),(1579,76171292622636806326075564),(1580,626471412470831097305934168220),(1581,70428415467721786926940354),(1582,83569997979735),(1583,1089954680358510679),(1584,102816283967627),(1585,869298643206905886),(1586,1121502421631434782),(1587,136902151077918),(1588,68915671624569631903293594),(1589,4353895520541424082966),(1590,136904567341208),(1591,963875885588070463),(1592,927840490828922958),(1593,9664208929),(1594,1080977172481056822),(1595,4612167936026263937053),(1596,37783433147766762685849629),(1597,7600878243190485016591),(1598,76472122120488911333630093),(1599,119311374590104),(1600,4612235521359776063548),(1601,292760367212609550),(1602,576496490122706976),(1603,62126769430560),(1604,544971293200973849),(1605,4722884455657577889854),(1606,4722884455656973852734),(1607,131957301805227),(1608,9150688559029829476539),(1609,1134992876326101023),(1610,9298276039463032750258),(1611,73146875099735434166681735),(1612,8486430115490425069607),(1613,1135020365459718225),(1614,4612231017210392829981),(1615,76170222544798410382901280),(1616,869295345074798638),(1617,9298194954321929101383),(1618,8486326529956726489152),(1619,576522880616620064),(1620,963853893275631759),(1621,1116991675178483832),(1622,869295345276149880),(1623,66528238624793),(1624,9002974981652933689372),(1625,1103500670391722134),(1626,4612231001815283662877),(1627,9335151504963860447420),(1628,1067447680156934282),(1629,56826413428426639160983694),(1630,846779546229465235),(1631,76171477310752275358351477),(1632,7121285486199667310766),(1633,481917598943272974),(1634,124806650757288),(1635,8412557571359201657000),(1636,9298276039463032807607),(1637,1139543211641372845),(1638,9298276039464039440567),(1639,564559297457987292910505246854),(1640,1094478076094898346),(1641,133605831139445),(1642,67626139844640),(1643,100067302817846),(1644,4243237584543737667631),(1645,102266795712559),(1646,869298093987963025),(1647,133605160050823),(1648,563012081130143773),(1649,990911229328998604),(1650,83572547657757),(1651,6457018031068129869854),(1652,837769589873303595),(1653,9335169510015715664027),(1654,4908873020758052190306069010628639),(1655,1089997561647743031),(1656,1139544861982597307),(1657,963870386016215063),(1658,963872585039691799),(1659,1035926881885814886),(1660,9150620988537844391975),(1661,1094500068206264470),(1662,133605092892873),(1663,355825057190371342),(1664,4722875425365827223599),(1665,56826413369847950583717926),(1666,1139544311555645621),(1667,35667112099758000954531865),(1668,4722659250934311542813),(1669,4722659250934311542809),(1670,134703060787329),(1671,28412155049360144600317969),(1672,532543),(1673,516143),(1674,576527830432333883),(1675,133055269232695),(1676,70376932425790),(1677,4501275802401721540637),(1678,16711983320),(1679,869298093920878737),(1680,138555110088899),(1681,8965986917367544127627),(1682,1099011913835569335),(1683,124806113878154),(1684,869298093786661009),(1685,3800452665383265624078),(1686,529893348547168792494691573786),(1687,8744693534779314937998),(1688,963817602411536399),(1689,123314603015258981840519234),(1690,15053106169082238533698),(1691,846779546229514387),(1692,1094477526070509591),(1693,111608014168078),(1694,529896674458650665234094448726),(1695,963137300016918435382201303046),(1696,576496490458341408),(1697,68723839295520),(1698,529884280718041941741217996831),(1699,7895909072372517560347),(1700,576529479699775547),(1701,70376932425787),(1702,698125016478736434),(1703,64684652643874409628803158),(1704,7896075757243361075286),(1705,7896075754493575372886),(1706,792729753094307879),(1707,117659489140822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8a6a7c33f1a9d 0x5a40b787051aa6 0x18fc036858c9ab3 0x18041a98c788b1b) (w 0x356e042856a98f3 0x19da6aec8890c75 0x20126afc3490696 0x22244ea4d6195e6)) (q (w 0x242c40185b31016 0x1934354858317ee 0x20343e9857f100e 0x202a6b1c7bb119e) (w 0x1e342d985bd0b76 0x19346ab45bb8dc6 0x359e326836e9acb 0x34526b4c64f1a29))) (q (q (w 0x1e3440486051a2e 0x1e9c3dd806d1aca 0x35043d34d6b9ac6 0x35043dd4d6d8f76) (w 0x27b610f89ec9a83 0x35b63dd864f1ad9 0x554312818900f5 0x3240d982a302a2)) (q (w 0xa54147800b01a6 0x624110807a852b 0x34c064815102aa 0x169462785690016) (w 0x1c1414a861f0c42 0x35ac6b6830f0626 0x1eec467880d0f4e 0x9dc6b1880880f7)))) (q (q (q (w 0xa563c687a704de 0xd4c6a286290569 0x18963c6872719e6 0x267e4048d17133d) (w 0xc3c40685bb0c3d 0xa5403d87bb0c4a 0x33cc4cf87a7119e 0x1e343d3835300f6)) (q (w 0x35946a0407b8e4e 0x13bc38242958f76 0x1ec3dd82950626 0x5d4467880d0f4e) (w 0x2fda03dc7bb0e4e 0x18146a542958b7a 0x189630388048b77 0xa5614a89ed1421))) (q (q (w 0x17ea4cfc5bd0c3d 0xd4c6b049ed8c2a 0x1b440586471112 0xd4c5524bf78f4e) (w 0x19144ea4d418256 0x19dc1a08a8293ab 0x19da541c253049a 0x2fdc1a0834505ba)) (q (w 0x351603d88cf101a 0x34b40958ced0e09 0x35646a2899f05be 0x1b43d38a830e4e) (w 0x1ec467880d17ee 0x13bc52387049507 0xd4c6ac82df19e6 0x1c9c03d8bf70f4e))))) (q (q (q (q (w 0x233c4068a8300da 0x233e1a988fe80f7 0xbca47fc2431469 0x291e1138a35855e) (w 0x200c541c57b100d 0x1b40ba88cf11fe 0x190c30087710f1a 0x190e393880d0f76)) (q (w 0x1e9a467c353148d 0x201a321c07b0c86 0xef428e4a478afa 0x26a21dec52f0a66) (w 0x1804467451d8ac6 0x7be0f78594919f 0x203432086011ab9 0x33b63d3835300da))) (q (q (w 0x20343208d490f4d 0xd4c51a822c9a5b 0xbca51ac80d0c02 0x291c11d823f04e2) (w 0xd4c3a487ff0fa2 0x23c46787ef0c02 0x1dc451a80890116 0x34b43d3880d00f6)) (q (w 0x634360423b8f1a 0x4b60968d3e85e7 0xabc0de865705f2 0x8b41a981c1037b) (w 0xd4c3a487ff0fa2 0xc643c686010ee2 0x9c415841c1862e 0x291c16f823f19e6)))) (q (q (q (w 0x1d243ff87d1044e 0x6f211fc78d06a6 0xd4c3a487ff0fa2 0x1fbc11f808b0c02) (w 0x704044808b011e 0x34b411d8319062e 0x203403d87710f1a 0x2012044c6430f4e)) (q (w 0x1dc43d3808903ea 0x1c9c676806d00f6 0x201413789608113 0xd4c5b08726837b) (w 0x1c9a0e0c64f0f4e 0x7043dd423b82ea 0x1eec4448d688383 0x1af211fc7a700da))) (q (q (w 0x189411f42718386 0x13bc4cf423f8f4e 0xac627789b4855f 0xabc17ccd170c75) (w 0xc3c327806d06a6 0x202218bc3130e0a 0xc5c3028cb10b7a 0x7041878313047e)) (q (w 0x18243c687a70f76 0x34543d341c18112 0x202c323888900da 0xc5e0c780ba847f) (w 0x299a18cc6250f4d 0x14746094643868a 0x242c28ec5110c86 0x6f43d34643900a)))))) (q (q (q (q (q (w 0x704321807b0ee2 0x1e9c03d87710112 0x1e9c1a982f917ee 0x201c325806d0f1a) (w 0x7040448bf7015a 0xa320dec7a70c4a 0x16a40d982f981ae 0x100c28e85791216)) (q (w 0x16f4609899f100a 0xc3c03d87710f4e 0x70404480ad037a 0x192c68a407b847e) (w 0x2b4403806d0f4e 0x2260e08089047e 0x1e34044807b1a2d 0x1c9a03dc7a70c4a))) (q (q (w 0x15f43f7408999e6 0x14642a241bd811e 0x8fe3278b608383 0x5d43d38d431019) (w 0xb1c16886768a3b 0x147628e87268c4b 0x201a321c4431865 0xd4c58a4657838a)) (q (w 0x147628e87ba8d7b 0x233e15482a50c39 0x20224dac93b0c75 0x3dc45b4a358baa) (w 0x2d861a986a4948f 0x2fde3d386070c9e 0x2022619c6071a29 0xa7c60d4b15962a)))) (q (q (q (w 0x2d52658c1b30b92 0x137430f4ced84fe 0x147e34f851e9a2f 0x1a7e327806d16c1) (w 0x18962de8b6d0c49 0xd4c45c830f136a 0x26d63d3860700f6 0xabc58ac3531629)) (q (w 0x200c45c83130e0a 0x306a157c8070486 0x23c3934d2d8b92 0x351643a88069a7f) (w 0x2fde3b8858317ed 0x223232bc57b0cad 0x34fe3d383531a7e 0x1a7e3d386070d3d))) (q (q (w 0x201c3f782431a7d 0x2fdc34f857b0b02 0x241234fc06d100a 0xb446af4bf78942) (w 0x181c6b44d3f80f6 0x1eec03687a7100a 0x357626e8b8a9ab3 0x34fc6ac893b052a)) (q (w 0x16143f788030fa6 0x1eec28e869f0b06 0x2c5214ac57f100e 0x2c5640187a70c9e) (w 0xa5458a8d5d133d 0x160c2c288070fde 0x147434f806d0afe 0x2b1c48542958f76))))) (q (q (q (q (w 0xef2563c30f06a6 0x9cc0df865f0d3a 0x26044b083dd04f2 0x2b1c404893b0a26) (w 0x8e4403857d0fde 0x1aac45c8243047a 0x1d243ff87d11006 0x1a7c2f486070c9e)) (q (w 0x1e9c14a877103ea 0xc3c3dd851d100a 0x1dc4327830f0cae 0x9e63dd87a7052a) (w 0x202428982b11351 0xac63d3807b0c4a 0xf6c139851f1351 0x2024289898112c2))) (q (q (w 0xac438283130c4a 0x26d43f7823d0472 0x200c15785890afa 0x182403d87490ffe) (w 0x20143d381f50c0e 0xabc2bd8d44855f 0x1a7c14a877104f2 0x193c03687a706a6)) (q (w 0x1eec11d851d0f76 0xa561448b5c84f3 0x1eea157c0871905 0x34a433b423b8476) (w 0x9e416182c91a9e 0x177c41e42b180f6 0x7e466343bd8bb2 0xf760ff8a4a87b7)))) (q (q (q (w 0x14763cd87010e69 0xd4228fc13d18d1 0x1896183830d0422 0x600086670265) (w 0xcaa099c2411159 0x17f4418420d841a 0xc8c381432b8bfe 0x199e5c5882e8caf)) (q (w 0xe7a34ec5b31901 0x179c56d469f87d2 0x1f5a4dac26f1303 0x2edc0af4a4b811e) (w 0x1f5a563c71f03ae 0x10b43644adb80fe 0x1e7258acbf30d7e 0x826104837106c6))) (q (q (w 0x14340af84830829 0x10e4253883896bb 0x1fea5f9c50b0a12 0x137453d4d3f9636) (w 0x35162ff879c94f7 0x35662f385e30f25 0x1c6a6afc9050f2d 0x24143dc4c7b98f6)) (q (w 0x33cc07886d29ac3 0x3bc58d4d638902 0x6e40068c549acb 0x35a6531862098ab) (w 0x13c41cf856d0c41 0x98413281089ad7 0x35be49b881c9adb 0x35c63fa86030ff1))))))) (q (q (q (q (q (q (w 0x2ef2435c86b0609 0x2dac3984bbd903a 0x35d658a850c9ae7 0x332a157c241055d) (w 0x18c2084d778676 0x35e630188368823 0x2e4a6bdcb170e65 0x180c40a4b93811e)) (q (w 0x20f430188329afb 0x36060738b1a9aff 0x1eea6c1c5fd1011 0xe8c49c4d858c9e) (w 0x332e1a58cca9273 0x19926c3ca6b0df9 0x176c38846638cc6 0x7c464146658df6))) (q (q (w 0x362e1ac836e9b13 0x7f46344d8d8c9e 0x363e0fe830898d3 0x2b7a6c8c07102a5) (w 0x1d1a6c9c00d198e 0x1b326cac141027e 0x365e36786cb1462 0x5600380110029)) (q (w 0x5d4327835912fd 0x366e18782229b33 0x367641d86010f5d 0x53a6c8c34b1b21) (w 0x1d1a6cfc4e901c2 0x20ca6d0c13b026e 0x17543fc49839306 0x21d632488749b47)))) (q (q (q (w 0x2d269bc2851a6d 0x19340e24da580d2 0x9c6138872c838b 0x2d26d3c6030e65) (w 0x28c43994405880a 0xef451a880a9b53 0x1aac0ea81a2946b 0x30262b28c089b57)) (q (w 0x36b641d85ff105d 0x193c6d7c4a70be1 0x36ce14183069b63 0x2f0a6dac8f10c75) (w 0x1fda6dbc339066a 0x1e326dcc7f50aca 0x36ee6ac88030bca 0x3400380110d2d))) (q (q (w 0xd2c1a48bc49b7b 0x200c2ef88289b7f 0xd5c1b6493b9276 0x1cd42eb872c9b83) (w 0x371627786209b87 0x3400380110d09 0x37260bf87029b8f 0x1d726e5c0431b49)) (q (w 0x8740a741e783ce 0x21f431d475d869e 0x373e0b486fe9b9b 0x31526e8c1390e85) (w 0x178438d4dd3841e 0x17743c94dd58e66 0x33bc3cc4dd78bc2 0x5a437e4cef9bae))))) (q (q (q (q (w 0x2f143038bd49bb3 0x1ec430388309bb7 0x180c4024ddd8dbe 0x377431d4ddf9012) (w 0x378e1a289ba9bc3 0x20ca6f2c6031069 0x379e41a882f015a 0x37a63d286070fe9)) (q (w 0x37ae1d184a712ad 0x37b61a283411bb5 0x37be3d986071065 0x37c639786070e39) (w 0x37ce0b481730d5d 0x37d61a283411955 0x37de0d983411835 0x8ac0ae894d0e61))) (q (q (w 0x37e60c78376929b 0x1eb2155c2ab0b55 0x17fc3da4dfb8c02 0x190441d4dfd8c0e) (w 0x324c39b4dff8c96 0x1e0c30387949927 0x1ebc0fa882e9c03 0x1cbc2ff87369c07)) (q (w 0x37cc20f86b09c0b 0x1e94047871c883f 0x381e2ee88249be7 0x2922704c6050e65) (w 0x180441f4e0b82d2 0x17f43d84e0d8c0a 0x2dc2706ce0d0f6a 0x1fea4aac12512aa)))) (q (q (q (w 0x351c3d34e0f8bb2 0x38462e28c1a9a8f 0xcbc6944e138366 0x5d40b786dc9c2b) (w 0x5d40c286d29c2f 0x1e5c2ed88389c33 0x1b642f286e89c37 0x1ab412e8bd09c3b)) (q (w 0x1b4270fc17302de 0x1bd2710c16f02d2 0x388e71086d302f2 0x56a6e3c8191b8d) (w 0x2c6c3fb4e259736 0x38a604784fe9c4f 0x38ae3f78b6b100d 0x1fea716ca350c75))) (q (q (w 0x1cba717c6e1096a 0x376c31d4da79b4e 0x1bc46b2880a9c63 0x38d625a87b29c67) (w 0x10bc36684b50d59 0x38de284850b1c5e 0x2ee2568cad10e69 0x23bc6638e3998aa)) (q (w 0x1b440c186ae9c77 0x12d44204ce599ca 0x38d436d4e3d8de6 0x38fe53c815e9c6b) (w 0x1ff2720c4e30e21 0x2032721c70309c6 0x2102722c6f30952 0x31445d54e419c82)))))) (q (q (q (q (q (w 0x391e2ec86769757 0x142c717842d10a9 0x60c3694e498a12 0x5bc356418382e6) (w 0x1fba725c1830d62 0x178c4164e0f9c1e 0x12a43744e4d901a 0x39466dc87fc9c9f)) (q (w 0x20e2729ca311779 0x38a72ac8070bb2 0x11fe0a6815308fe 0x38ce6898e330e69) (w 0x395e12e825f1629 0x39666898d651785 0x396e6898d650d61 0x39766898d650de9))) (q (q (w 0xd0c1bb818d1c7d 0x2eac63880ef1cae 0x43c2408d130e4a 0x12042ec8e329757) (w 0x395c1a18cdc9c67 0x10bc72e8e591cb6 0x138c28682c31756 0x2be657c815a9757)) (q (w 0x221266ecdfd1bf5 0x37ee16684810b02 0x2eac6fd84dd15f5 0x29bc3984e3f9a26) (w 0x38fc38e857d1caf 0x36d25d5cbab1bf6 0x36d63008481059a 0x1c726fdc57b0e61)))) (q (q (q (w 0x344c5d5816f1b6a 0x162c2f54bab8a12 0x2d3472b458b8c1a 0x1ac438e82cd11e2) (w 0x388c0c1816f18c6 0x43c2408bab02c2 0x16046b287fc8bd7 0x2d360b785e3105a)) (q (w 0x2bee531816f15f5 0x17ac39b816f169a 0x38cc70745eb9a26 0xb242f54b4d8902) (w 0x2eae084890a8bd7 0x5bc08782cd1699 0x16041668884969b 0x25b25a6c481169a))) (q (q (w 0x318e083800b019a 0x344c6b2cb1b1c49 0x12a40b78afa9b6b 0x1eba57dcb4d1a26) (w 0x378a5a6c82f0c0e 0xa45024de38366 0xcac6f2883e9c1f 0xc141618c549bcb)) (q (w 0x23bc0568de3198e 0x337441a4e258666 0x181c4124dfd9bfa 0x27745674e338f56) (w 0x4f42778c35060e 0x225423d849a959f 0xaf44428bb508c2 0x15ec35582cd17c2))))) (q (q (q (q (w 0x395e51584da9c7f 0x2a0272ccb2b155d 0xdda72dc39508f6 0x8dc1228d4f05e6) (w 0x10b4402888d193e 0x1e9c3f78807011e 0x225423d884285e7 0x11845f085ad0a7a)) (q (w 0x14f459584c6993f 0xaf424f849b0756 0xbcc2308587193e 0xb341128e3f1a26) (w 0x327e72d889485e7 0x22541cc847d1465 0x5bc08782f2912b 0x337431d42f395f6))) (q (q (w 0x327c5da4d4f901a 0x15ec3558d4f08c2 0x2daa64fc2cd1a42 0x38fe3f788071896) (w 0xeac0308abd098d 0x33ec24f849b1202 0x1aac14482bd15fa 0x24dc44a85a90b5a)) (q (w 0xb3464f8e3f08c2 0x5bc0878d1305e6 0x353a179c2c915f6 0x2232480c2cd110a) (w 0xac2446c083048a 0x160448042b1831a 0x108426849019a26 0x11845958a191086)))) (q (q (q (w 0x10841668aae8843 0x240423085810d56 0x127a179cafb05e6 0x223436644218a82) (w 0x38d425a88551066 0x38d47058bf88a83 0x2af60c68ae09203 0x2b863d585d70f65)) (q (w 0x11c52083d30939 0x38fe1cc84c69a9f 0x2a1262bc2c318ad 0xb3464a8cc5065e) (w 0x2a161438cc101ce 0x332472dc53f0d55 0x2a165428a05059a 0x397608081030345))) (q (q (w 0x89417982c91509 0x1a5a179c16f1a26 0x1cfc46186a718ee 0x28ae51589e898ef) (w 0x394e3b18e531955 0x344c7298abd1ac9 0x175c4144d6582de 0x2c6c3f74e5f8baa)) (q (w 0xac46a3815a9cc3 0x57c0418d969a8f 0x365e073816f1a26 0x3592731c2f3059a) (w 0xb34731857d01ce 0x1502731c2c305e6 0x177441e4541821e 0x109451f80b69ccb)))))))) (q (q (q (q (q (q (q (w 0x24c035850d084e 0x97455e8c7707ca 0x29ba51fcd131ca6 0x214c41e8c778bba) (w 0x38d471e84b510aa 0x40c6b28581147e 0x398c6cb8d470202 0x5bc0878d130586)) (q (w 0xb3407382f315f6 0x1fe421786ca947f 0x202c51888089a8f 0x16043944d65901a) (w 0x1ca42be862a8e53 0xf1426384790732 0x34c06b849f0936 0x2e3416080050016))) (q (q (w 0x1b3413d87fa8e53 0x351c26b8a31024a 0x38dc28684dd1936 0x16541f38221016e) (w 0x131c42c857d0726 0x97c24e84a108e6 0x94019802b13ae 0x76c4478e530006)) (q (w 0xb0c6b287290af6 0x28fc1668d13044a 0x43c0b78afb05e6 0x210463c871083b7) (w 0x28c441b47298f66 0x10b47214a3f9076 0x390263cc5090a1a 0x31e62848c79147e)))) (q (q (q (w 0x326e3fc8a310ff9 0x2e3416080d70139 0x76c2a08d749b2f 0x1506689816f059a) (w 0x2e3416080d31b2d 0x31e425a8e409b2f 0xb0c7298abd1c92 0x43c0b782cd1a26)) (q (w 0x16042a081db05e6 0x20cc44688388a83 0x18ea63cc7b30d9a 0x344c63c8e379cbe) (w 0x76c1798ddd059a 0x7d441a41db8a82 0x38dc7204c798f6a 0xd744194e378a12))) (q (q (w 0x38f425a8bf90256 0x394c55e8e371c6a 0x37742a081db0586 0x5bc0878d13059a) (w 0x31dc41c41db85e6 0x1ecc420883d1056 0x31de0b789048a83 0x38d65c681d518a5)) (q (w 0x31de41c8c770ff5 0x22445c680331265 0x135a448c49b093a 0xb240ed4e3787f2) (w 0xcac0a088c283b7 0x404197863b060e 0xaf46b28e530206 0x39c69f8e5f0586))))) (q (q (q (q (w 0x1b32195c2cd02de 0x14242178e41157a 0x390a731c7fb0a1a 0x5740478a79157a) (w 0x165410a8309024a 0x398c5938509084e 0x223c12f832f1a26 0xcac1618d651ca6)) (q (w 0xb3457d816f1a26 0x76e17981db0af6 0xcae72f8e651055 0x33020edc57d03b5) (w 0x7b42a24a7984fa 0x326e64d87fa83db 0x33066e38b6b18e1 0x326c5b58a3f1071))) (q (q (w 0xbcc0ed82cd1a26 0x18ea0edc58102de 0x37941668a3f8656 0x35966f2863a9937) (w 0xbcc68981db1935 0x326e2ea883883b7 0x368c3fd4e63906e 0x39962ee88269b47)) (q (w 0x17743fc4e67906e 0xb240ed4e698fe6 0xfac028867e83b7 0x12741d08417082a) (w 0x39c07480eb02ba 0x5bc7178d3f011e 0x312c25984af0942 0x207c3af87e9021e)))) (q (q (q (w 0x344c166857d096a 0x39c54f43eb83b6 0x38bc047842d1636 0x344c1668c4b1072) (w 0x12d4250816f021e 0x12721f5c3eb03b6 0x16041f54a9f875e 0x20f4195892087d7)) (q (w 0x344c1f582cd1c7a 0x76c25a82f3021e 0xbce703883083b7 0x18d21f5c5dd1059) (w 0x30340738e61057a 0x226461648318afa 0x24862b7825f0b2a 0x202c3f58cab111e))) (q (q (w 0x34fe0568df51042 0x376c6f689f916d9 0x221468c4e3d8c5e 0x27da735c0ad1cc3) (w 0x2482736c109000e 0x30346768e6d068a 0x15ec056888f1206 0x223c2948bb4911f)) (q (w 0x20c469f8e3d1cd6 0x3034676857b044a 0x223e0fa82f69063 0x20c668982c91061) (w 0x15bc490c4cb15dd 0x2ee4183805f0406 0x20c41438333145e 0x333a418c225181a)))))) (q (q (q (q (q (w 0x6e600681b9000e 0x344c6ee857b147d 0x2bec0ed8831015a 0xb247124ccf82de) (w 0x5bc4188ccf1c4b 0x34fa418c1db15f6 0x38bc67682c91b02 0x344c2bd857d181a)) (q (w 0x2d2c2a54ccf815a 0xe2c34c86a303c2 0x15842af83ef0cde 0x15ec429832b0a26) (w 0x260c6f78ccf107a 0x12842c48609044a 0x20cc40f87e91896 0x2e4c18341e1815a))) (q (q (w 0x38942be82871c5e 0x12cc25a81e10666 0x344c0568831095e 0x76c57d816f021e) (w 0x277c67e80b683c3 0x1ac030805d139a 0x28ac24b85ad04ba 0x14f472e8cc51cae)) (q (w 0x18d423083870a46 0xaf47158d7501ce 0xb2416185811a26 0x152e0b78e2a87df) (w 0xf1429e8abb098d 0x1184337c49b093e 0x160416683ef0a96 0x78457d816f021e)))) (q (q (q (w 0x141c60d43ef83b6 0x1a6611285868a0f 0x1aac31a83191cc1 0x2bec68982cd057a) (w 0x10b459346a387de 0x127c1e284c69063 0x1d1440549cd8936 0x2d2e18c86a49457)) (q (w 0x2e4e3d98bfb0f55 0x27325fdca630c3d 0x1aac5a58abb08c2 0x344c1f786a3059a) (w 0xfbe0ed8afb021e 0x11641d5869f0e95 0x3ac337849d0ca2 0x57c02580e701d2))) (q (q (w 0x2e5c439808f0352 0x1d7c40f8e2f1956 0x312c41087eb0fd2 0x160416182cd0592) (w 0x12bc250816f021e 0x312a328c4b50966 0x1aac16682bd0c6a 0xb3450b8c4a8cdf)) (q (w 0xfbc25086510cde 0xfbe0ed810f1a26 0x2ef45c583451a2d 0x18ec73185d51b46) (w 0x7b2328c4570b9e 0x18420e466f8926 0x389c48287f10e8e 0xe0c33784970756))))) (q (q (q (q (w 0x14646ee86511cae 0x5bc0738e2b18ee 0xb0c16682c9057e 0x344c71581030202) (w 0x7840ed8afb02de 0x2fea328c58107de 0x131c1cb800d068a 0x2e3471a85cf113e)) (q (w 0x365a337c46308ae 0x127c4e68543073a 0xb0c16682c90cde 0x2bec0b7810f0a96) (w 0x19440ed83ef03c2 0x11dc519454b8b02 0x187c31085cf0ae6 0x21547178df51aba))) (q (q (w 0xb0c16682c91956 0x160425a816f021e 0xfbc0f081db0a96 0xb341958de08a97) (w 0xfbe2a583ef1a26 0x152e4cd8cb30b9d 0x17c5608a6315dd 0xccc6688287060e)) (q (w 0x21cc5cb86a08ca3 0x304c25084b51896 0x8942c38ac10ca2 0xc1c02f816f021e) (w 0x19461998cd1050e 0x28bc337c2151241 0x19442c086ab0406 0xa1c668830700be)))) (q (q (q (w 0xfbc19981e1044a 0x276430f465183b6 0x38ac351c54b0d3f 0xc145b882bd19d6) (w 0x1dcc5838573042a 0x29e419988ef059a 0x33ac24d475f844a 0x8541828b71057a)) (q (w 0xb343b98b071896 0x89453c875f0942 0x2bec0b7810f0666 0x19440ed83ef03c2) (w 0xcac6ef863a8ebf 0x2dc415e8ceb0d46 0x2c1c2b98215060a 0x23bc53c82cd0ee6))) (q (q (w 0x89468985810666 0xfbc57d81e10ca2 0x327a0edc1db0ebe 0x344c2bd872d0bae) (w 0x76c16685eb0e6a 0x344c16687351b52 0x1c946b981db0e6e 0x2af45e141e183b6)) (q (w 0x1ac40ed82c30592 0x43c0f08e230306 0xb3439a41e183b6 0x7860ed81e1096a) (w 0x16041f7c8690e59 0x1cd439b86011a26 0x162e2c585048bd7 0x1c740f082cd0bd5))))))) (q (q (q (q (q (q (w 0xb3456841e183b6 0x1cc42c08725085a 0x1ac22f5c1db0af6 0x60e7118183157a) (w 0xb0c1648bc30bd6 0x35a22f5c1db021e 0x1cc2328c3450ade 0x2f0c25a86510e8a)) (q (w 0xb0c1648bc30306 0xb3439a81e1021e 0x7860ed85eb0e5a 0x160439888310e49) (w 0x344c5188733199a 0x78439b82cd0e6a 0x76c1668735096a 0xb0c5e1810f0306))) (q (q (w 0x33220c1c1db0592 0x28c439985eb8d56 0x1cdc16687350306 0x60e0f081db1a26) (w 0x83c5778a7b06ed 0xccc6918cd11582 0x24b454d83768ca3 0x1c94398842d0ca2)) (q (w 0x194619985810af6 0x3344517866f060d 0x35ec337c333050e 0x194439686ab0bae) (w 0x1cd45e184b50e5e 0x60c16182cd0592 0x60e68981db03c2 0x520edca6b0e15)))) (q (q (q (w 0x560b986c305aa 0x1ab20f0c21b04d9 0x1bb4136c6eb111a 0x180443446518db6) (w 0x10bc5ae8c9e8d87 0x15f437486e10bae 0x1ab40b080830af6 0x344c12f8abd06ee)) (q (w 0xd0c16686f10da6 0xb2c16482c317a2 0x2af4328475f8306 0xb0c5e886d31a26) (w 0x60c165875f0592 0x18046898d188ca3 0x194437785d50db6 0x60c16586f10de6))) (q (q (w 0x28c43774651859a 0x4ac1ae86ea8ebf 0x1b6c37986510da2 0x19460c182cb0da6) (w 0xb245e8856f1b89 0x1fa61a38c0d19da 0xb0c1648de317a1 0x194405681830fd2)) (q (w 0x1b6c30386ea8ca3 0x2f4455e826c8fd3 0x194437682c30592 0x344c16586d30db6) (w 0x175c68c426d8306 0x160456e86e08ca3 0x388468985d70dd2 0x1b4c13686d10256))))) (q (q (q (q (w 0x1baa136c6f10db6 0xb34136481f95e6 0x1b6c689881f0306 0x15f4392426d8306) (w 0x9b6165826c903f 0x20c60c182cd0de1 0x2a143af488d8596 0xb244468d13044a)) (q (w 0x1d7e0c186f304da 0xb0c1648abd17a1 0x1d7c0b98e210d5a 0x1c1c6de475f8306) (w 0x135c4bc84da911b 0x1d7e165875e913f 0x30340f889950dd9 0xccc6898cd10cde))) (q (q (w 0x2d3c37749218106 0x1bc4689892112f3 0xb0c5e882cd0dd6 0xb2c3af826d0592) (w 0x2e2c37049218306 0x1bb4577858109ba 0x19bc60682150d56 0x388c4bc833319a2)) (q (w 0x1bac49086ad157a 0xb341648bd10de2 0x344c3af82c30596 0x1b4a136c26d0306) (w 0x60e0c1826d0596 0x9b637684a9100d 0x201a3afcc5d1009 0x1c12490c8270bc6)))) (q (q (q (w 0x34ba4bcc6d10952 0x15de2bb857507fe 0x18ea4cacb930db5 0xf3c0234a7b9bfa) (w 0x1cfa023c0b30172 0x25143d94a859a2a 0xd4c36d87b50f62 0x24561a189149537)) (q (w 0x2b4636680870ff5 0x2f446558cbf195d 0x1a844a288c295e7 0x32e24a2c6830daa) (w 0x182466e4afb8442 0x2a1e6898a869697 0x358a422c2251089 0xcf46df4b4f855a))) (q (q (w 0xac6158827896bb 0x34aa5c9c811177d 0xa9460e44fd89fa 0x13ee27d8e0a977f) (w 0x378a5fdc3331bd9 0x33c65e4c1d815a 0x2a961b18aa498bb 0x342a5a0c27d1681)) (q (w 0x13e452e4c7786aa 0x213e1ab884e89f3 0x385a52ec5db1b61 0xf0c2fc4c9f9c3e) (w 0x26ee0d989ba8bf3 0x25824f1c5db13c5 0xd844c249618c0e 0x4ce0b88132930b)))))) (q (q (q (q (q (w 0x21d2659c1711a1d 0x26f45d8487586c2 0x32e632385ee9763 0x2fca280c5011635) (w 0xd8415c44f789ee 0x2b3e19e8ace86c3 0xdaa58dc16b1745 0x344c4a64ba386e2)) (q (w 0x10f61a9843c929b 0x38a227cc64709f1 0x178c49c4bf386ca 0x32163248c849273) (w 0x140211fc359047d 0x10bc27e4cbd86ca 0x333e02e8992999b 0x2d9a1e0c3950781))) (q (q (w 0x301423484750732 0x337610a8c5496cf 0x32aa687c1091c71 0x9146614d179c8e) (w 0x34ae10782029a47 0x1652697c4cb13b1 0x26943964d3f8a8e 0x358e2ff86c6934b)) (q (w 0xb2466e4d698d9e 0xccc58388ef16e2 0x134414481429ae7 0x16a26bac5b109aa) (w 0x31043d34d7b870a 0xcfc1a18caa9883 0x1cdc0b187129b03 0xcbc1968caa9b2f)))) (q (q (q (w 0x36a61618e529b47 0xdda468c8d11379 0x2f126d8c2c3125a 0x13f26decdc714de) (w 0x25d43d64dbf8862 0xcbc62b4de18f6a 0x201425586ea98af 0xddc1078e3a9bc7)) (q (w 0x37b6161833319a2 0x36a26fac2850341 0x32bc5e84da995e6 0xc240fc8caf997e) (w 0x18ec1a98995027a 0x26566f28a350322 0x32ec04880951289 0xb0c6d481f91872))) (q (q (w 0x18ec1658a9b0596 0xb0c6f28a35132a 0x6424a2c2cb06ea 0x50409e81a9012a) (w 0x7e461c8cbb0612 0x265435e87b2932b 0x20f43f5882b1956 0xb0c1ba82cb128a)) (q (w 0x160c0c185930592 0x38b24a2c1830b26 0x1ca439a4da99c1a 0x138c253858a8e53) (w 0x19dc65f87631b8e 0xcc4196832f111a 0x32d437e458b946a 0x18ec1a987a70f6a))))) (q (q (q (q (w 0x28d66f28161146a 0xd0c62585851981 0x162c51a818b067e 0x184a2c5cde502c2) (w 0x15946c088411c82 0x162c42088391066 0x60c2c9830f1bca 0x24622c5c9450592)) (q (w 0x15fc0eb46138afe 0x162e0c1858b0536 0x32b44a2ccaf1ca5 0x28d612682530586) (w 0xcbc16489451955 0xb2c51a89fd06ee 0x25160c1858b0b26 0x25141658a9b1b51))) (q (q (w 0x27f668a87b2928b 0x184a51ac57f1941 0x162c4a28a35164a 0x1aa4664458b8306) (w 0x1e9251ac593128b 0x33d424583a30b0a 0xd4c3d387ab1882 0x60c51a8919110a)) (q (w 0x361c3da448b8b16 0x37f4245863a9537 0x162c4428183146a 0x32d6253880c8917) (w 0x196246ec34311b9 0xb2c2454cc19b7a 0x60c51a89190b06 0x17ac309448b8b16)))) (q (q (q (w 0x15ec2c5848b0306 0x60c2c9448b8916 0x209c12286c48b17 0xe041c88aac8b27) (w 0x2f4425a889c946b 0x329465686591b8e 0xb0c1128367049a 0x4f4505489d8592)) (q (w 0x7e41bb8191155b 0x15d41c78994994b 0x32ec65280ab0446 0xb0c1bb8af303f2) (w 0x32ba055c89d0592 0xb2416180ab065e 0x32ac4ca83768157 0x227405587eb1b46))) (q (q (w 0x18ec2c582c30592 0x2c22055c32b1bca 0x3324055438f8742 0x3302055c2cb0d56) (w 0x22761268253044a 0x1ec43d78bdd0f55 0x37f431d83530f6a 0x2ac2a0832b0156)) (q (w 0xc6c669860e8a83 0x1ba45ff86c495e7 0x2992584c18b031a 0xb0c0558dfd113a) (w 0x29960c18918913b 0x2ac44e85d71726 0x334c2f6489d8586 0x1504355848b0a92))))))))) (q (q (q (q (q (q (q (q (w 0x12d421c86ac9727 0x2e4c68a87aa97bb 0x1c225c9c0ab1bfa 0x2c262eb8af31612) (w 0x1eaa579caf30e11 0x2c262b285d71612 0x2ed423085851129 0x33dc1a18af2912b)) (q (w 0x20942b28b0906ee 0x2e4c2eb882d0f56 0x37f4355848b113a 0xb2416185410156) (w 0x2bce2eb8d14913b 0x37f444e88270f5e 0x22543bf40ab8156 0x2ac165848b1062))) (q (q (w 0x29ba055c6ab0a82 0x1b0c3d7448b8bae 0x4945224541904e 0x20c623084d08d87) (w 0x330a426c2451099 0x160c2c54895811e 0xa6c51f40ab8156 0x32f214dc0ab1bca)) (q (w 0x15ec14d458b81ce 0x2864557429b8156 0x299244ec4611aea 0x2ac2bd829b0bd6) (w 0x1b5a055c0ab0afe 0x1dec2a482cb138a 0x1ddc0c187710efe 0x1a8a14dc32b0306)))) (q (q (q (w 0x33745dc82bd19d6 0x1dcc58381ad0ae6 0xccc4778a791ae6 0x1a8e1648e3a8bd7) (w 0xa6e05585eb0535 0x17c355866f0405 0x1b5e1438cd1060e 0xa6e05583330536)) (q (w 0xb244dd82c31c75 0xccc14d86d70666 0x8bc4a0429b8156 0x1d1a36bc333125a) (w 0x26523bbc685120a 0x58462587770012 0x32ec2c280591872 0x2c1c71d8d7319ba))) (q (q (w 0xdd416182cb0592 0xa6c055833311de 0xaf467585b686eb 0x35cc66e8bb91976) (w 0x1b5c16182c9160e 0x16de19988ef0b0a 0xccc2db83751b61 0x1a8a1bac0ab0536)) (q (w 0x33443558b5503f2 0xa6c2bf8375050e 0x299414dc0ab0666 0x16de47b873486eb) (w 0x1c72351c26f12c1 0x18143d746d79c12 0x20e425388068eef 0x63c53086b891ef))))) (q (q (q (q (w 0x1eac3d28a6919ea 0x1a940b083530f4e 0x250663587a48f4f 0x25043038c6b0fe9) (w 0x3bc16587e89283 0xc646f88e331282 0x312a3d3c8850f4e 0x30023d3c7a70596)) (q (w 0x181c6f1499588a2 0x1e9a4e2cc411bde 0x1e9e1ba829b0b0a 0x2f141a988851c61) (w 0xdd446f82c90536 0x1e9e05587a70586 0x1b6c3d987450f55 0x298614d83530596))) (q (q (w 0x28fa584c5850ff5 0x1af43d74a6194c2 0x37745308827106e 0x2dac3f94a618536) (w 0x6342308d749727 0x142428684dd162a 0xa6c0b08a610b0a 0x29861ba87a70d56)) (q (w 0x376c67b8af31955 0xb0c46f82c9178a 0x2ac1ba829b14c2 0x2ffe16586da94c3) (w 0x144c0738b5f0a59 0x1b4c37786eb1492 0xe925fcc4a117f2 0x12741f980e714aa)))) (q (q (q (w 0x1ab41d0801f15ca 0x634296852f17ba 0x1bac3728bf90a26 0x152416586d30dde) (w 0x12d40b084a10902 0x7e1a984b1095a 0x2ffc00f82cb10a5 0x37741958a61096a)) (q (w 0x262a00fc29b0f4e 0x14ca1d2c12509de 0x11441d085a113ca 0x24021f9c49b093a) (w 0x39c07f815b074a 0x144c1a9873507e6 0x20ac41e88330f66 0xa6c1958ddd003e))) (q (q (w 0x298425080ab0f4e 0xaf424d401f82c2 0x1aac00f84610c6a 0x7e53084a10f4e) (w 0x2f420adc2cb10a9 0xb2465584b50596 0x56c00f82c311be 0x7e055837514c2)) (q (w 0xdd20adc5850fe5 0x1dba00fc01f0afe 0x60c3bd8943120a 0x7c05585810bd6) (w 0x1dfc60581d68537 0x127a1bac1831896 0x19bc29e8e5d0b46 0x2fac2d982cb06ea)))))) (q (q (q (q (q (w 0x3344183805f0406 0x7c199829b050e 0xa6e53281610156 0xddc49682c91bd9) (w 0xa6c53282c30666 0xd1469440ab8156 0x7c2c180aa8537 0x21b200fc01f0af6)) (q (w 0x7e462a40ab8a22 0xe341c28a3486eb 0x16b423d89cc874b 0x119443982890202) (w 0x12c64428d6487e7 0x14b63a18c870d09 0x14be70b8e190e3d 0x2ec05b80690325))) (q (q (w 0x1f2c58687c68a67 0x17ae00f89268b47 0x168e3e085a30f89 0x168a337cde5147d) (w 0x168e00f837106b2 0x3252258c4b11896 0x1b9614386ab1682 0x318c3b7c9f51409)) (q (w 0x1b6a258c4b1128a 0xd4c3d787ab0e8a 0x1dec4428a7a8ef7 0xc5464444b18962) (w 0x1f1c25a8b0c8f4f 0x1b743e087c50f96 0x21b600f837106b2 0x24b6142810113ed)))) (q (q (q (w 0x1b92436c86d0cdd 0x75c29689438282 0x14bc4a283f3124e 0x12c6258801f10da) (w 0x14b61a98d110f3d 0x20b43e087a70dd1 0x37f431d8ae10bae 0x12c6258877b003e)) (q (w 0x30da3bdcd110f89 0x12742a485130742 0x1f043e387c301fe 0x1dec1b883590f76) (w 0x7c2d184a1094e 0x27d42ae45a38962 0x168c33747a781ee 0x19be0ba87308b47))) (q (q (w 0x314a436c9b9060d 0x4e437f498b81fe 0x1c7c3a181690dca 0x1bd409c86e49373) (w 0x26e40bf81750cfa 0x250c0d18cc89373 0x12c42d189450f4e 0xb0406b8b8c9287)) (q (w 0x1f2c245879e93cb 0x23fc416448b8f82 0x18ec57085d713eb 0xfba51ac01f0916) (w 0x7c2458a3502ea 0x13744ed4a359232 0x2464643848a947f 0x156a530c943003e))))) (q (q (q (q (w 0x122c51a8a6102ea 0x122e00f89430a5a 0x294251ac8690f81 0x18ec44180ff08c2) (w 0x168c296848b1bfa 0x122e00f84b11286 0x20ea258c13b1761 0x7c296848b0a82)) (q (w 0x2dac3dc448b9286 0x293c30b84d68a83 0xc1c18686ab00c6 0x250e2c28d608b47) (w 0x2986184833b1b25 0x250e00f852f1285 0xcf41ee8d370e85 0x250e35a894294cb))) (q (q (w 0x250c25a86b50db9 0x7fc6304943803e 0x17ac688894294f7 0x168a2f5c01f0ef6) (w 0x10fc21245a3850e 0x136c26b8495132e 0x2b1c3bdc09307ca 0x1aec07387b70f7e)) (q (w 0x1d0c083814111d6 0x26224a1c6dd096a 0x250c0058285019a 0x28d430187c29287) (w 0x250e4a1876f0f8e 0x2c36142813f1311 0x364a4a1c52f1285 0xb3c530ca6103fa)))) (q (q (q (w 0x1efc3d387430282 0x6840fe87729683 0xc1c142827d050e 0x37425eec33d0612) (w 0x1c7c0b486ff026a 0x7c5a0894297f3 0x1dea4a1c5eb0916 0x321c0eb477b801e)) (q (w 0x2ffe4a185eb1683 0x30061d388c9073d 0x67a605cd890619 0x30de1848307050a) (w 0x291a620cd7d1039 0x1c8c5ee4a4781fe 0x5d40bf848b0dea 0x1bd25eec94317fe))) (q (q (w 0x4d433e4c618272 0x5d45ee8c610dea 0x250e4a18bff02fe 0x18c26b84dd16c9) (w 0x2d946cc830896cb 0x1f1442a86ed0e62 0x20ba42ac943003e 0xb3c42a4b658c06)) (q (w 0x250c40c848b14c2 0x32243d386ec90ab 0x1a140098c37061e 0x7c3e285eb10aa) (w 0x4fc34248559286 0x21545ffc14117bb 0x137433948559286 0x19ce5b585090f72))))))) (q (q (q (q (q (q (w 0x23ac35d877b0a81 0x321c3df86dd096a 0x75c245801f020e 0x1f0a2a0c00b0bd6) (w 0x1e7c434877b8c0e 0x28e25b5c7c11287 0xf945c984a71282 0x9e42538b6b0eea)) (q (w 0x39c2a080ff110a 0x150642a85eb003e 0x30045db8c450f71 0x126c24e84570742) (w 0x19cc25084a704f2 0x1504643800f0f7e 0x17ac0eb848b003e 0x37c4434454190aa))) (q (q (w 0x15045b581750e5a 0x150642a85eb003e 0x7c3e0801f1285 0x2d04339c8550bd6) (w 0x13bc54c49418bd6 0x1bd41f789438dae 0x25040bf81750cfa 0x17ac24585410ce6)) (q (w 0x126c13c43ef90aa 0x1c7a2a0c4a1094e 0x118472f46739b9e 0x2e4e09d86f49683) (w 0x2e4c33e81370de9 0x2dac4a0817f02ea 0x21542f5801f07de 0x21a4303882e87df)))) (q (q (q (w 0x209c42a87af0bd6 0x2bdc2d043ef87de 0x180c2898ae509ba 0x16143dc87c3085a) (w 0xa1c13787c10f8e 0xc2242ac1ff061a 0xcac42a81ff12fe 0x7c0ff830d050e)) (q (w 0x3fc48086d290ab 0x248c644490181ce 0x135407f84ef0dd2 0x175c408846119f6) (w 0x28d431d88831cbe 0x1e7a4a0c855003e 0xf946f4477b8ef6 0x142421684dd09ae))) (q (q (w 0x11846ee4a358a1a 0x9e43f480ff0a82 0x250451a84a7096a 0x17ac245801f10aa) (w 0x10b40ad485587de 0x126c5a0863a82b7 0x129c429827901fe 0x21a40ad8b270942)) (q (w 0xfbc2f5801f0282 0x11642d6415b90aa 0x14342168de89283 0x39c72b4a358b0a) (w 0x37c46ee846114a2 0xfbc0ad814100c2 0x28d2572c8550bd6 0x7c5728279094e))))) (q (q (q (q (w 0xfbc42a815b0282 0x2156080855c82b7 0x31540e4863b1106 0x30dc1868adf0676) (w 0x20443408013050a 0x262c36a4a3590d2 0x2b965b087aa9317 0x21cc1f9811b01b1)) (q (w 0x18ec72f828908ca 0x21a43408ae50202 0xfbc2f5848b146a 0x67c186411b82b6) (w 0x1a9a1f9c9bd0342 0xba251ac73f0c0e 0x262c0d381ab021e 0x28d2087c481074a))) (q (q (w 0x72462a498b87e6 0x293c06885290aba 0x180c3e34ae5945e 0x36bc6ef4af78f86) (w 0x2b7c355833b15ca 0x18bc1428c37061a 0xa546ee4b418026 0x15245a08b618d56)) (q (w 0x31545728c409683 0x2b7c355833b0392 0xa1461b855d061a 0x15765b081010026) (w 0xcec3018ae51051 0xc3456f86ab104a 0x38cc0098285186e 0x46c4c5855d1682)))) (q (q (q (w 0x46e0ad83ef0916 0x1c622aec8690d01 0x17ac43487c1110a 0x33406a8a51003e) (w 0x56c1f785eb0aba 0x34e4514455d8236 0x68c5178385033a 0x1a0c30186a69453)) (q (w 0x28d4092867d1452 0xb0405585b09453 0x2ae31785491bba 0x1f0409b8923146d) (w 0x33406a813f0156 0x46c2ae8a2901a6 0x2ae2f5801f02b6 0x19cc0bf81750de9))) (q (q (w 0x56e0ba867c8237 0x46c19e8a6507ba 0x1ee40ba87248abb 0x248e27784d48ce7) (w 0x28a63e081750e59 0x28a251ac33d186d 0x4d40ad4a5190d2 0x1d0a532c11b17f2)) (q (w 0x7c528415b82b6 0x37c2528c0ab0bd6 0x15745a0c77b02ea 0x5d43bd455d8016) (w 0x4c51a894316d7 0x157608d855d1316 0x250e09d813702b5 0x2ac528811b0aba)))))) (q (q (q (q (q (w 0x2ae1f7848b003e 0x2ac41385eb10d1 0xa1c5b288368abb 0x17ae5a681ff061a) (w 0x1aac4178ae51af1 0xa1419b833b061a 0x2d343428013186e 0xfbc245855d0bd6)) (q (w 0x2ffc5a643ef8156 0x2ae05583ef0aba 0x21b21f7c3570c75 0xd5c1f7832b050e) (w 0x122e41c877f0486 0x1dfc00f83ef0f91 0x1cd4047822887df 0x27441f287fb1306))) (q (q (w 0xd5c1f788850656 0x122c41c877f0486 0xfbe055801f0f92 0x1f243bf83571471) (w 0xa244fb448b803e 0x122c442832b0202 0x2ac41c83ef0d42 0xd661ac873487df)) (q (w 0x2ac00f87c90c76 0x1576504832a8917 0x122e1f781ff0916 0x25940fc81c90021) (w 0xcac08089a1140a 0x1a841ac863b110a 0x7c3e488210916 0x27f41acc3ef0156)))) (q (q (q (w 0x13bc38843ef8156 0x286c56985d30256 0x39c355866b176a 0x1cd42308cfb09aa) (w 0x20841f788850656 0x2ac1ac87b306a6 0x35fc2d186e486b3 0x2b8c3bf43ef9bde)) (q (w 0x20f419b8ae48917 0x20cc2ff86031082 0xc34108848b0d56 0x1fac61b8285061e) (w 0xd641f786a10c66 0x2ac41c801f0f92 0xd661ac80ab1bde 0x8fc39a43ef8282))) (q (q (w 0x1f243d987110626 0xfbc09d848b803e 0x1a821f7c3590156 0xd6405583ef027e) (w 0x17ac09b848a8bd7 0xd6405583ef0d42 0xfbe0ba873486b3 0x7c05587c906b2)) (q (w 0xd6602080b68157 0x1f043e38c8b0f85 0x18c00589928917 0x1de63bc8c368bd7) (w 0x21a63e08aff0f85 0xc22436c57f0155 0x17ae4de8c370bd6 0xcac00f89270c75))))) (q (q (q (q (w 0x1f1a4c5c0ab0afe 0x1cfa4d0c79f0d7a 0x2cb24fec68115e6 0x13bc4804a358546) (w 0x9e425a84d50a82 0x2f8c3dc4541894e 0x1b944368dcc94a3 0x7c26a8461110a)) (q (w 0x13a4557486d9316 0x118424d89010d56 0x128425384b504f2 0x13744c586e50a12) (w 0x2622436c01f10da 0x1a922d1c2870b46 0x168c43e84d508c2 0x1a9600f898b10da))) (q (q (w 0x129c13c84610a81 0x168c35284dd0a12 0x15fc00f898b10da 0x360c40645418156) (w 0x21b66f285408d4b 0xfce4c4828507e5 0x240637586030ddd 0x12d46ef849b01fe)) (q (w 0x2bdc51f84a1094e 0x262e2a0801f09aa 0x20a641486031049 0x4ce39781330d8d) (w 0x4cc3018d470a19 0x164416781930172 0x2402099caf70b1e 0x4cc2c7c4b5059e)))) (q (q (q (w 0xc3418786b30c36 0xf945308a5b0612 0xfcc02e806300ae 0x262c31981d7003e) (w 0x21b405588d509ae 0x163c53141338a82 0x150462083f314c2 0x15046ee813310da)) (q (w 0x37f2099c0ab0afe 0x36d46f843f38dca 0x26c413c8cfb01ce 0x137427781a107ca) (w 0x135449b84db0b62 0x18cc0eb86ab137a 0x37a22c7c5a316c2 0x1dd431783e5151e))) (q (q (w 0x38cc228846104f2 0x1b961f9801f0b46 0x1b940d481a71bb5 0x163c2308279094e) (w 0x26f400f85a316c2 0x4cc2a083f319da 0x4ce055857f0d56 0xfce3e584e30dfd)) (q (w 0xbdc0fa81db18f1 0x2a6c28483f3123e 0x76e092813b0c26 0x22da296c52d0c75) (w 0x344458b410f821e 0x50434187430d4e 0xcac099801f027e 0x163e2bf89f68a83)))))))) (q (q (q (q (q (q (q (w 0x7c6ee832b0a59 0x33643e3452d8a82 0x15063e187c10f3e 0x19f407384a715f1) (w 0x1dbc2658927021e 0x4cc00f8a2f0282 0x2a12087c52d0d56 0x76e2538dfd03b6)) (q (w 0x163c3598bef18b1 0x1344228848901ce 0x13744fe80610276 0x76c67684a70a12) (w 0x14b400f80ab0266 0x2b746f841db8d56 0x15f40ed8de9024a 0x246413c81330156))) (q (q (w 0x221400f810f10fa 0x34c06a85b0821f 0x1b742eb871881ab 0x142425a88530fd2) (w 0x137427589d901fe 0x18409d84d1113a 0x28bc49b81a1150e 0x43c1d284610c6a)) (q (w 0x14b435580d5003e 0x43e055857f0266 0x4ce0c381850d59 0x61e08d813914c9) (w 0xa1c3d388b51371 0x22ba0edc11b0a5e 0x17ac61a830f1136 0x39b21d2c2eb08d2)))) (q (q (q (w 0x27dc13e82cf18d2 0x1f1c1d2852d81fe 0xe960348d9f0f7e 0xc3c19e84dd1095) (w 0x1ccc23485eb186a 0xe940ba872b0a5a 0x2dbc0ad80691b3e 0xe9608d81610a5e)) (q (w 0x28a2296c57d14a1 0x43c1d2858f9342 0xe8c40f45a3803e 0x1ccc35e871c8c27) (w 0xe942d1863b82ea 0xe9600f810f1452 0x163c2d1c7a70a5d 0x18ec00f810f074a))) (q (q (w 0x43c51483a50b46 0x1aac55743a5803e 0x121a2c7c4d509de 0x121a296c2790a5a) (w 0x129c29681750c26 0x163c228846104f2 0x14bc0b080691b3e 0x28a42eb811b16de)) (q (w 0xa2407b8a8a8a5b 0x76c296815b08ce 0x46c29780ab074a 0x46c4a1801f021e) (w 0x1efa07bc10f003e 0x3da087c72b02ea 0x33fa07bc0ab0afe 0x40467d41db87b2))))) (q (q (q (q (w 0x14b62e18940874b 0x163e14484650b61 0x2cba2d1c34d1835 0x5044c946139366) (w 0xf8c268463b8016 0xe141c084968dcb 0xe641fc8a948e33 0x1e9e1878dc08e57)) (q (w 0x135a318c1010c61 0x269a40fc3e30282 0x1b94519484b88c6 0x214e1f2863a8dcb) (w 0xadc044cb4f0111 0x145628a89f290db 0x2062043c0871a45 0x1174519487d990e))) (q (q (w 0x1334212489b8732 0x210c38c8930899b 0x6dc0d882e2913b 0x1bec1ae8782916b) (w 0xf0c24b49318f2a 0xe140098568926f 0x32c0714941870e 0x48c15380e48197)) (q (w 0x262e2ed879481cb 0x264e322863d1075 0x12724d0cc850f65 0x20e2016c02d0052) (w 0x1aba31ec63d0c7e 0x1c7a4d8c17102ce 0x21436747158e2a 0x1fec2eb87f29373)))) (q (q (q (w 0x1e142f287c093fb 0x29460ba87c2947f 0x1cba453c353114d 0x58c38f4a6394a2) (w 0x1b42532c6ff0dba 0x1b453746d182da 0x2a160368ab894df 0x20ca284c06d0a11)) (q (w 0x5d45c5498b9316 0x2a2e0368bd6950f 0x2a3e3e485d70f81 0x1e2a54dc2451309) (w 0x1e5255cc7f30bca 0x1d6256ec8250bca 0x34744f94759819e 0x17ec29b85a893e7))) (q (q (w 0x2b960b78b8a8a6f 0x2bce41385e50f2d 0x142a4c9c9931081 0x2af44734af980da) (w 0x1b460b386d091cf 0x187258bc5d7104d 0xeb44404b2d843a 0x2d860368e48969f)) (q (w 0x126c2b480cf0b61 0x2c5e58b883896cb 0x2e4e06d80f90245 0x2f5e392842d0e61) (w 0x1f125bfc10316fd 0x142a5f1c64b0c9e 0x1fea285c06d17ae 0x191c6554bef8c8e)))))) (q (q (q (q (q (w 0x13ee27d870a97f3 0x165261bc6471305 0x37243dc4c4584be 0x21de43b87c498b3) (w 0x1bd2622c56f1889 0x299436886d302ee 0x195e32b87fc82ef 0x264a368c35715c5)) (q (w 0x70c35b463d8c7a 0x7e408449938d8a 0x1b45294a658506 0xc24532830694a7) (w 0x576036815c94cb 0x80a571c893137d 0x1e12630c06900e2 0x26165db87c1130a))) (q (q (w 0x572631c6410ff9 0x7fc0cf4c69824a 0x11d423c8a80990b 0x209c0e187969913) (w 0x2a960368aa4994b 0x1402656c08f02b9 0x5ec3584caf81da 0x32bc375417b8dea)) (q (w 0x252c60d4caf8e5e 0x33145d54cc18666 0x2ea402f8cd09757 0x5ee4d8817a99a7) (w 0x26c62ed85e11079 0x26c43cc85d50f35 0x2ca4080819e99eb 0x1b40af4d158582)))) (q (q (q (w 0x121e036848682bf 0x562286c06d0a19 0x1b443d415980da 0x1416036850490f7) (w 0x1222246c06d0919 0x1b4209448980da 0x105603684148827 0x218a20bc06d082d)) (q (w 0x1b44ed486380da 0x23ae03688ea93b7 0x2922518c06d1461 0x1b456b4a4980da) (w 0x13e036804e95af 0x2e121f8c06d07e1 0x1b435e4b8580da 0x75e03681d68d7b))) (q (q (w 0x2b32548c06d1521 0x1b46454acd80da 0x2c9e0368b269917 0x30ca646c06d1919) (w 0x1b45a24c3380da 0x24660368918968b 0x3522691c06d1a81 0x1b45634d3780da)) (q (w 0x32ce0368cb2958f 0x2c6a52ac06d14a9 0x1b44a64b1b80da 0x28e60368a38929b) (w 0x29aa0c1c06d0305 0x1b400f4a6b80da 0x3de03680f6803f 0x2aa245c06d0915))))) (q (q (q (q (w 0x1b43ba40ab80da 0x20dc056883e80db 0x2ef23bac64b0c82 0x4ac0ae4d3983d2) (w 0x35261c38d7a9a83 0x28442de856d073e 0x22438d4d6591aa 0x33ce244808999e6)) (q (w 0xd826b9c451090d 0x2240af43618386 0x16f44598d649aeb 0x105e1d184169167) (w 0x12326bcc4510919 0x26043924d7b8746 0x1e4a6bec7ef0f16 0x3606401872d1302))) (q (q (w 0x360e36989810db1 0x57a6c3c3d90825 0x364e0eb8d898106 0x8a2698cd310d81) (w 0xb5c2064d998c5a 0x23bc1ba4da98666 0xccc16e8da905ae 0xab42c08cee86eb)) (q (w 0x26c616f89b09b5f 0x20dc6d8c175190d 0x33bc2c1877d0af6 0x1ccc4d887c7055a) (w 0x36d61d084149363 0x53a1c7c38f0829 0x92c4564dbd80d2 0x373604788629b93)))) (q (q (q (w 0x12ce25784b30d0d 0xdba6e7c6290a19 0x1ec26e8c6370c52 0x18dc0af4de3914e) (w 0x160c0eb4ded82de 0x18dc6f6808f1c13 0x1bbc0768daf0ff2 0xab46778dd51362)) (q (w 0x36be0928ad29363 0x29526f6c6d11c11 0x6044274e0b81ce 0x38362c1832a909f) (w 0x57a70fcc871c11 0xf6a712c637071e 0x2ca45c6823505a2 0xf6e002810303a2))) (q (q (w 0x8d405b82bf1a9d 0xb4c5de81fb00d6 0x26c43cc83db058e 0x1c40c94d4f903a) (w 0xb4c3cc4e27816e 0xef61de8c5f1362 0x2ca37cc1030df1 0x18dc1b74c5f8326)) (q (w 0x18a40c187c702ea 0x38ae39989b10f32 0x18a40c18db10f8d 0x38b639989b10f32) (w 0x351a717c08f0829 0x15bc2ca857d04c2 0x174621385f50ba2 0x24ea718c57f03ad))))))) (q (q (q (q (q (w 0xb343e34e358b06 0x1f1a71cc9b10f32 0x26c43cc8629003e 0x109c57c4e399c72) (w 0x40c08086829c77 0x2e5424d4e3d9c6a 0xaec4f287e7103a 0x38d44d88799057a)) (q (w 0x1dc4928a729c6b 0xa4c06980c91c6a 0xb1c5de8e390c6e 0x1e6416986ef05a2) (w 0x38f416040779362 0x155a064c9b10f32 0x92c365429392a2 0x24ec2c286308aaf))) (q (q (w 0x3240e981d1033a 0x26c43cc87e700ee 0x3261878a7280ef 0x92c65d80950d95) (w 0x1a0c41b836f046e 0x7e419d8c390afe 0x2ef431b862900ee 0x1bbc0c282d1058e)) (q (w 0x38e44d8879905a6 0xafc44c844680ef 0x353c11a822307fe 0x92c365809100d6) (w 0x15fc41b836f046e 0x1bbc0c286370c52 0x1dc0fd8e3905a6 0x1e6416882c7177a)))) (q (q (q (w 0x16142c1893b1362 0xb4c37786370192 0x1de71c89b10f32 0x38e40c28637128d) (w 0x2942c28d4683a7 0x1b2c1278d4e888f 0x160c49d8427088e 0x1e6416882c7177a)) (q (w 0x85c0aa44479362 0xafc22b823501c6 0x7ec005849d092e 0x2e22071c13b00de) (w 0xf9407183b7072a 0x128426e813b00ca 0x18a440e850d15f2 0x1bc0018e39030a))) (q (q (w 0x160c49d81d30e1e 0x1bbc03b883f03f6 0xb441638bbd05a6 0x1be22389b10f32) (w 0xdac387830f08fd 0x61431b8629128e 0x14c0cb8e390dde 0x2c037809100b2)) (q (w 0x1e6416982c706ce 0x1dc41f8e391362 0x38e074865c80df 0xc0a0cbc24b106d) (w 0x65c36541d3850a 0x74c34180950afe 0x1c3c3d8830f03f2 0xdbc4a388a706d6))))) (q (q (q (q (w 0xb1c5de86370c52 0xb4c377818505a2 0x20fc71c89b10f32 0x322037c06f00ee) (w 0xb4c3778e390c6e 0x1ec2064c9b10f32 0xdbc45382371976 0x1bbc0c286370c52)) (q (w 0x38e44d8879905a6 0x3240378077107e 0x1bc0fc8de280df 0x2ef43148077107e) (w 0x1bbc0c282d1058e 0x38e44d8879905a6 0x1de1078d3880df 0x3832064c1750e65))) (q (q (w 0x2c083406f80de 0x32471c41978006 0x11b4062867e83a7 0x1bc715877c83f7) (w 0x111e18487b08607 0x1df2236cdd11c71 0x20da33fc06f1c5a 0x23c3fc867f0afa)) (q (w 0x57c399806f0efa 0x1ccc0e980e70c6e 0x22942e8892283a7 0x402582031376) (w 0xc240f8822d003a 0xc743d8883f0e1e 0x1f9414b8311063e 0x38e40478dcf0eb6)))) (q (q (q (w 0x1df428080bf024a 0x6187863700de 0x4a41068d350a11 0x2fc314812d0cb6) (w 0x4a632f86370a02 0x8b40f882ed088d 0x6945888129003a 0x206c1b5830f0002)) (q (w 0x23c314875b0fca 0x8e411e8dcf0856 0x1df428081251c72 0x631b87f900de) (w 0x87c5ca83091121 0x207466e8e6d0ae2 0xb1c49d806f0fce 0xb440e989b10f32))) (w 0x15ec4d887990b2a 0x18dc000815c8253 0x1fe4037877d011e 0x6399857d08da)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8929309564614212255776),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,58337017233056073467043871),(12,1188999232510689289),(15,136352395354240),(16,515043509127709532471063355532),(22,118761685377159),(23,70126220951342823417389230),(27,131955422773392),(29,62870636635062723996123271),(35,435805674616520401644369838214),(36,616559126632581996418067185799),(39,1012659133566734209357168435218),(54,909811795714834464),(55,133052651987058),(59,1089970077749829746),(60,4787153802823830210221431613161610),(61,117660227911766),(67,4169446089253156413457),(68,117659959230487),(78,8523422700980447428758),(79,113261375783055),(80,117659959230615),(85,9150666050926625734784),(86,139104932995265),(99,148112384208340102012529485600803426861523084094229770030329487432),(100,133048557903905),(101,954879131560116373),(106,133605830647955),(110,64383048328715367900954771),(113,1012654900665982928595003195398),(114,534854175943384603354314457224),(123,9150620989088540393593),(132,1026919683100868776),(133,47834259185689),(135,15369502753),(141,12886179873),(144,4501487493026295537711),(147,123615100178952994481725446),(148,41377130308686814556102783849265553522),(150,117570471193471488694116358),(153,83572547919905),(161,914332989407846546),(172,144132232251097102),(173,864771402066083873),(174,279240771163602958),(175,279240771163570190),(187,105563586494497),(189,85771571175457),(193,106115154051119),(195,864793943195303969),(203,117657945956491),(205,37178785752499914044407826),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,122105197422654854925770786),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(220,1026919682631073959),(222,8892294461130415529999),(223,2089335797133173826439968242941962),(224,1089998668676251814),(226,4169256927623446388768),(227,10847144912192706764806),(233,133051041374322),(235,11677450286),(236,126456052433063),(237,914274159763382286),(238,6715407572583371096198),(239,139104530301141),(240,8855504605810728960144),(243,126455515504777),(246,8855477611153885544614),(247,596758433233548811791408177292),(253,16617236416925606785221221818539524102),(256,102266259734699),(257,95669055742090),(258,102266125508746),(259,102266259726474),(260,16912924735),(261,100067303014454),(285,117660629778465),(287,4362567711),(307,1139547609687875765),(308,864788446912544912),(310,1080981568514555993),(312,69517699032671230961770526),(314,136355885326525),(316,117660630597718),(317,355818457503318033),(326,837769598330101906),(327,1089973376620331187),(328,1089971177462849682),(329,8855486620552029077654),(330,133605830877331),(332,941365585442832528),(333,1139516820207960209),(336,116560246309013),(341,1094498966950027442),(343,355820107844632593),(344,963872585375948886),(370,136352328237229),(377,133056342974570),(378,549472143847866394),(379,549472143847800858),(380,950361788171845811),(385,133048893849648),(395,62871263855890825760325768),(396,117660227428438),(400,123617277192009961460531234),(403,4612194984015327404061),(404,1012654900665982928595003260938),(405,136355684073591),(425,516155),(428,62870636635067122243977356),(429,1139547611097038878),(430,4612167936026263920666),(431,9335147001364232749195),(432,4353895502396998934550),(440,516126),(442,76473745659151227903459503),(453,14794739153262386675778),(455,7969961757748177854478),(466,8966144558747664728211),(474,1035945575865450695),(475,1035941177416278150),(476,1035945575462789254),(478,1089936538416652375),(480,117112015798416),(483,133606300901577),(493,5050919223204984701856975389048967),(494,846779546028187787),(495,1486230763086635018),(499,113263389532298),(501,1135033558257033331),(503,136347495440417),(504,51132592922694),(505,1135012669683376192),(514,66800826302568819349110920),(516,7933036814230610911367),(518,8929070911221921120426),(520,130305953980587),(521,43985767317518),(522,43985767284750),(523,463918595677175822),(524,9298023808193931911324),(526,9335079437474217869466),(527,10470162465),(528,8523418197380820164758),(541,76171514204269013838307544),(542,63225878470678),(544,74962293209714411527602344),(549,106115557187614),(550,65289410570967669760229521),(551,131955691233424),(553,531472589483401241),(554,1522279351851835410),(564,1089988771796639890),(575,465519862336850895076083253388),(579,531473140380483654),(580,531473140380483606),(581,8929260065151424921662),(582,531472590289027094),(588,564565645425489045818807885974),(600,1026931779137937547),(601,15052993573043099418649),(608,9187505488733100589209),(614,8154397743114857177230),(632,9335079443521531822237),(635,74962255829773725093593105),(636,66525755678752),(637,702619819945746454),(638,463918595744325646),(639,3210012709596625575950),(640,2914864812663677116438),(642,70374918914128),(643,1139544862250991793),(644,70374918914080),(645,8855364967278741553182),(646,70374650413088),(647,873796744135131270),(650,5111783787408652626005326196048072),(651,16242229475),(652,1982691),(654,9150404781668655431706),(655,8412557571358597644445),(656,297140974714950986839901093940),(661,1103514961828012178),(662,1139544310817661106),(663,12886147105),(665,515041091275998237371667669128),(667,75264635376620353927921863),(668,1026935627563204762),(672,73148498453752361748267055),(677,9150688575523980214422),(683,8928872712701510950961),(684,1139547610761617589),(685,138550948356126),(686,74961887160654662267519095),(692,8966135548799832473746),(693,30238650343438),(696,1085495067303846033),(698,138554573168844),(699,9298240007363049431182),(700,131957301805228),(709,680086977596620831),(710,563012077976002577),(711,1094498968694874259),(713,8855473062466562695215),(716,8154384215269987958920),(718,131957301854380),(721,626471413208700860254316232860),(731,74961886894906546500542494),(732,76473745663681218561597640),(733,70376663965755),(741,76473598022154291630325941),(742,1135043461982863540),(743,1117027414004367540),(745,1135043461982617780),(757,73147908139928159322849414),(764,497712046973484638866670493838),(773,1139544862318362829),(777,626470808745917169124538679442),(786,76169411027718040785748122),(789,8486470663288824971398),(792,8486470661088258187398),(794,133605831139506),(796,133605092352135),(797,1089988771125354635),(798,138555110064257),(801,8892357580805304238225),(808,576527830633734206),(809,6604465837232600956950),(810,14499438098204019736582),(811,9298086840439994327101),(812,9298028306845622304814),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(817,2203913),(818,1116992773615968284),(819,1080922190859853856),(820,3318043),(821,133605831139509),(822,120959836577949),(823,131948912058401),(824,14942425704639981224002),(825,113262583201825),(826,3350823),(827,963869287847886934),(828,9335151513211942437019),(829,8929070908473007734847),(830,80273610948638),(832,1035908187906162790),(833,1089951383434608754),(834,1080944184179867760),(835,15052993570294320398402),(836,76473487377709849090875538),(837,8966135551548611543186),(838,8929066404873044705419),(841,12507189738243388162054),(843,702641815480746012),(844,131956832059439),(846,9039467613147485446204),(847,626471412766082598472466792598),(848,1116972981198831736),(849,806203161198420015),(850,1135040161366630486),(851,80273610948714),(852,1859759),(853,1884387),(857,136355885244595),(858,1253439),(862,70376462540859),(865,5718846481307531468817),(872,4722875425365692899360),(874,684627416971264024),(875,133053390217246),(879,12483256435),(882,120960373604491),(891,1139516821147582617),(892,972895730905047175),(896,391843406298734618),(906,58033051536459823407415313),(907,62127709175822),(908,14497276099),(916,9298276008122253246514),(917,1090001416717254861),(924,8966090515553747280019),(926,819735405792378934),(927,837749804301860922),(929,864771402066083904),(930,66528037625881),(931,927821796849270862),(933,14315123807345938333762),(936,47833453879321),(938,74962256217134969624412192),(940,12483715223),(942,41875144472763757057525538908229812372),(943,117657945587801),(944,824256598411174023),(945,1135006073687965820),(947,1094493471136932041),(950,842270998262898835),(951,73450729886136376067539078),(953,76473708765688919074701484),(954,1121529361075282034),(955,1080966173405634672),(956,58639839069354977142194310),(957,105565599522880),(960,995414279334748358),(979,6973445756351863447584),(1003,391843406298734606),(1012,102264782938136),(1039,120960037904523),(1044,133056343007334),(1048,133605428486346),(1057,133605160050886),(1058,1080969473349263407),(1059,62127709175878),(1060,1026942225639678146),(1061,120960708993171),(1062,4169243409676597714961),(1063,576496489585647633),(1064,4353895526037841174575),(1065,1089988771460898955),(1066,968376736504135827),(1067,4722875425365826994193),(1068,1117012018828288152),(1069,8412692696941886718105),(1070,851282596369686674),(1071,105565331505215),(1072,48383880863775),(1073,292751570045681678),(1074,1080990364070625361),(1075,131951059673118),(1076,569510451012153471174535954496),(1077,846779546229653676),(1078,64684246648837509831122982),(1079,1026940026280878283),(1080,8412670175645416308881),(1081,1094493471136735379),(1082,4464621008333423632416),(1083,8855301932278463569979),(1084,576527280676700247),(1085,62128312754193),(1086,1080989809012760608),(1087,12886392895),(1088,8412683683694915035271),(1089,126458199482487),(1090,136354878636151),(1091,819738705199775883),(1092,136353804632183),(1093,136354878374007),(1094,810742502202245148),(1095,4501487472134567878682),(1097,8965991420966902775942),(1098,3947959048583220944927),(1099,4169256928722152669222),(1100,118211527385238),(1101,133605428469966),(1102,73450766964290252902662348),(1103,1135019269840666778),(1104,869297543963680892),(1105,102266796662930),(1106,139104596893867),(1108,76472675527300427052957836),(1109,1139547611231568050),(1110,4722659249833994616863),(1111,851266649557827642),(1112,116011027513491),(1113,76473745663681218024767700),(1114,125906967773336),(1115,963850593868234838),(1116,4722659249834732945440),(1117,12885958686),(1118,105563317870616),(1119,86322065752122),(1120,105565599572026),(1121,1134987379708313724),(1122,1067459227176771744),(1123,1139531664957218976),(1124,139102114128026),(1125,1139536612692541596),(1126,105558351282222),(1127,16980476085),(1128,13087752348),(1129,1802435),(1130,16980418780),(1131,1117005969500332110),(1132,963875885588340800),(1133,117659958960158),(1134,869290946961080477),(1135,1139516820342284448),(1136,9335079443522337177794),(1137,1116992769119412278),(1138,1117010367546597430),(1139,9298028294199628144764),(1140,869298644481941628),(1141,62128312811537),(1142,563016481593065532),(1143,16980418748),(1144,136353804115998),(1145,136347428249630),(1146,136351656632350),(1147,1117024663345430617),(1148,133606032556210),(1149,16309330098),(1150,1139516821147631770),(1151,4612194960923368480800),(1152,133051108515864),(1153,14430003350),(1154,62128313196576),(1155,1117025761380720704),(1156,1116998272918937664),(1157,1139547611231699122),(1158,1139547611231748312),(1159,16644055070),(1160,16644571265),(1161,136351656714294),(1162,1085473624679514269),(1163,1139543209829310624),(1164,12483674158),(1165,968374535332282392),(1166,120960373612683),(1167,1134992872366907451),(1168,1080990368768385136),(1169,139102315061402),(1171,12886327359),(1172,4722659249284238778385),(1173,968391031765778567),(1174,69521167570066619963170950),(1175,914324740788543586),(1176,56221765929553351871422490),(1177,599232499111764944048062873734),(1178,136354877939814),(1179,972895731106586825),(1180,3837386685927263756335),(1181,133056343752823),(1182,1035930179346415643),(1183,16644964481),(1184,133603750527158),(1185,864777450520887329),(1186,9298276039460415529135),(1187,562985691710226461),(1188,1121529913046376658),(1189,136351657074840),(1190,72540862050861054188273678),(1191,6494024117452704669832),(1193,134706416558269),(1194,626455997448560358092339109902),(1195,531473140380385302),(1196,10335526995),(1197,8412683687543608770754),(1198,16912400414),(1199,7969930299079226892424),(1200,481918149437308975),(1201,8744666513181148037259),(1202,12550840474),(1203,963869288183464022),(1204,770149624295243790),(1205,3947882487389488463886),(1206,8965959893570152513674),(1207,599232499111764944048062873743),(1208,508942495175229454),(1209,563012082002788382),(1210,563012083009683516),(1211,102266461053066),(1212,963856092365529116),(1213,6530723898583773839392),(1214,806209208646557718),(1215,851250702679785504),(1216,47832447205407),(1217,1116994973847191595),(1218,69520835551190734189494319),(1219,4353895506245625200687),(1220,9334894772295564476554),(1221,136351656632426),(1222,4722659250934244442141),(1223,517970585956311087),(1224,1859791),(1225,8486322008206566809616),(1226,950326047667380249),(1227,1139536064882999490),(1228,9335079437474352136386),(1229,1117027414004408500),(1230,531454995955179545),(1231,1139547611231649980),(1232,74960263297668294092652576),(1233,1089992620221554834),(1234,1035941169831927838),(1235,120960373448851),(1236,486447590205251631),(1237,139104060407989),(1238,134156727926962),(1239,752166013118111794),(1240,133048893849655),(1241,1103514963975757970),(1242,98412129607711),(1243,806209208646557734),(1244,9297807599670978142223),(1245,9335169527061702738093),(1246,1597594),(1247,842270998531358858),(1248,1139544860908855483),(1249,1080959577744744497),(1250,9150548933144977825881),(1251,1080969475564880044),(1252,1103452285571088488),(1253,76472675504764834313846888),(1254,9150553451042148909206),(1255,972895730905194646),(1256,133605092835482),(1257,7084252354570109820987),(1258,545000433883422823),(1259,118211594215559),(1260,8412710711340798935190),(1261,50583440990240),(1262,139102516641946),(1263,1103501219409182857),(1264,968389382498336903),(1265,4464503913093844484121),(1266,8929174493463661822102),(1267,136352328163480),(1268,14094540954),(1269,1139531665762648237),(1270,9335174027911947329752),(1271,1049465171377447046),(1272,936862535705477262),(1273,9187577558973267247304),(1274,623991297203883063285142380576),(1275,8486326530506415587462),(1276,1103452285571088472),(1277,73449991975810790912344152),(1278,1117019165250478158),(1279,58337054090517623562469515),(1280,74960522106096258303393944),(1281,1035947225669755014),(1282,1094477526070509718),(1283,4169243409676329164814),(1284,1094477526070542490),(1285,869297544030929050),(1286,139104060407869),(1287,139104060383445),(1288,1139547611231781084),(1289,16913006721),(1290,576509136184401952),(1291,133605160050838),(1292,133605831188693),(1293,133605831123098),(1294,9335174031210079281335),(1295,67624327675936),(1296,553993337540182041),(1297,136905573990569),(1298,118211594494102),(1299,6715398548333900587023),(1300,126456722931745),(1301,9150548893009514774553),(1302,3210012709596625584153),(1303,1094498968359362743),(1304,68727597850686),(1305,120960373604556),(1306,139102986346675),(1307,544971293200973856),(1308,549504033309073470),(1309,9150675058121249792105),(1310,64683139808133501899980816),(1311,1035933479626268736),(1312,13355909257),(1313,134702725243050),(1314,2914864804417272758289),(1315,6752197464743073595478),(1316,265729972281516054),(1317,3210089283435748392991),(1318,1040449725517127830),(1319,1099011914909311159),(1320,105560230076447),(1321,43435675607057),(1322,2914864804417272725521),(1323,1040450275608019079),(1324,391847254522282009),(1325,139100771664029),(1326,544992735355478071),(1327,102816552321087),(1328,76472970648196653763477643),(1329,12885770273),(1330,73450656103665879947215002),(1331,136904432951468),(1332,3800425643785434161174),(1333,576529477686001693),(1334,5718882510104550432793),(1335,68727396507707),(1336,12215238719),(1338,553993337540452377),(1339,531454995955179542),(1340,869297544702107822),(1341,102816284008587),(1342,553978492321259549),(1343,118761685926023),(1344,69521204589670402503540930),(1345,127007955222614),(1346,119305602301984),(1347,508957340729876511),(1348,15906521293),(1349,576511335140163601),(1350,76471679376098848704438396),(1351,1117019164310954048),(1352,68725382848541),(1353,102816485327020),(1354,1089992070465749194),(1355,1121529913046130869),(1356,133605428011155),(1357,4169428061659701846030),(1358,1121530463808970968),(1359,1040450275608486038),(1360,1089992070465708237),(1361,1040449725315375251),(1362,247715023881977881),(1363,76473745663678469782438082),(1364,136904432869548),(1365,1121529911972389045),(1366,869297544030929053),(1367,9298276039463033012434),(1368,4722659250934311526425),(1369,544999334170386520),(1370,118761684885527),(1371,508950193568473105),(1372,1035941176207663182),(1373,1139544311555875029),(1374,106114483200145),(1375,115462278439051),(1376,130307631440010),(1377,396364601467789343),(1378,9335169527061703000269),(1379,62266764043539230660755478),(1380,869297544366366874),(1381,1040450275608510671),(1382,563014832191529022),(1383,1139543760994525341),(1384,9150512881256066572303),(1385,279240771163602966),(1386,76473745663674070997852354),(1387,576527828351696951),(1388,133605831123122),(1389,644062579161038879),(1390,126456051982442),(1391,1139513522210095258),(1392,1117019163908300858),(1393,73449401720558119835222150),(1394,508957340729597977),(1395,76473302770657523882410158),(1396,76472675581359017757655214),(1397,3210012709046735552537),(1398,3210026236888182112281),(1399,1139540462862344379),(1400,3210012722241076453390),(1401,1080990366620901488),(1402,76473265944686529046102048),(1403,133053792870464),(1404,70374918848544),(1405,130302598029450),(1406,1040449725516931207),(1407,36876591452328371157786706),(1408,123615100291544634567647238),(1409,4612230989720588820512),(1410,4464643538428000198681),(1411,9335169527061367193780),(1412,136351186878542),(1413,626472924513747514806054297794),(1414,9334894775044343488650),(1415,1139544311153000629),(1417,26297051306314062910111761),(1418,131955220938833),(1419,1117024664419229808),(1420,102816485294234),(1421,220377507796802436481744510990),(1422,819754099772031030),(1423,53199119357155448965939336),(1424,106115422830749),(1425,4353949574183454040134),(1426,1085473625619144864),(1427,66526359715872),(1428,968374537145409671),(1429,133605831155925),(1430,1139544861982433421),(1431,1139544862251253964),(1432,626472924366137526820678467778),(1433,8117513196186397573151),(1434,13556752411),(1435,76473745632148872733720770),(1436,698105774689484831),(1437,14765211723),(1438,9335169527061367455956),(1439,1094478076094881962),(1440,105565599522849),(1441,139104529899677),(1442,50583440990237),(1443,9335169527061367455961),(1444,100059920646177),(1445,12483272827),(1446,131953878589552),(1447,8412683683695116361863),(1448,1094478076094660755),(1449,7637771781922016583734),(1450,1139544311555596466),(1451,73450582312183234219262006),(1452,1040449725516685447),(1453,62871706699349633019265160),(1454,1139514620849135674),(1455,118761685434439),(1456,74962256181087484129280032),(1457,1121529913046163637),(1458,73450582442805770187129014),(1459,8929188015255713890442),(1460,1103448436743397464),(1461,864793391291179039),(1462,1139544862318100653),(1463,12886081569),(1464,1139516821147566234),(1465,8892393620597372199057),(1466,8929215041255417430220),(1467,1135043461982617789),(1468,103366643826845),(1469,1089975025887764626),(1470,8929066404872709161106),(1471,972895730502393991),(1472,1139542660073611445),(1473,103366643761299),(1474,68724845707293),(1475,1026942224498704541),(1477,62128581632032),(1478,8929061901822569136274),(1479,139104597278893),(1480,1121523315238314134),(1481,65289927079803932852248712),(1482,9187505488733838868674),(1483,1040450275608289415),(1484,8116959251233207746591),(1485,927843788289327131),(1486,9298280542513911234761),(1487,544755278406032920444406988938),(1488,106114416058422),(1489,576496490458120222),(1490,680077630741143578),(1491,1080966175620202523),(1492,1094478076094898330),(1493,76473745663674068514472104),(1494,508942495712141344),(1495,133605092581515),(1496,1026931779137937562),(1497,76473708738656327737770163),(1498,134156727894231),(1499,927847080649941007),(1500,1139516821147631786),(1501,111063292403859),(1502,1089970077414260850),(1503,16980508853),(1504,564559297937638673671957897362),(1505,98967590600734),(1506,837768498281513018),(1507,819754099772031039),(1508,819743103312715800),(1509,12483739711),(1510,102816283967635),(1511,990907380434223279),(1512,810742502202212376),(1513,66528238960703),(1514,98967590600810),(1515,131955220422686),(1516,864790096045736000),(1517,58035339234529919429312576),(1518,8855279413732316332144),(1519,824256600088977543),(1520,1135043461848514738),(1521,16107700353),(1522,12550840490),(1523,76473487157030168680571050),(1524,76473708765660331235451051),(1525,1139544858761191562),(1526,1139527816330961034),(1527,136353267327054),(1528,96218677321870),(1529,3210089279036695240729),(1530,133605830860978),(1531,119304595562528),(1532,1116991675178483841),(1533,1139516821281767547),(1534,9187573047676051800214),(1535,1080966725309087856),(1536,626466576583175281590834577562),(1537,73450730012249808406995078),(1538,115462546604170),(1539,927839939864977546),(1540,4612235521361185693788),(1541,56523849801464234482458638),(1542,1974499),(1543,1080963977804906559),(1544,963870387493060671),(1545,1139547611231781052),(1546,7600878270131204579382),(1547,8486321992267675230262),(1548,6494042137350181625991),(1549,1139544862250991788),(1550,1139543762806513837),(1551,1139513522210095274),(1552,7969961829223346929810),(1553,927826195768303754),(1554,131953610063935),(1555,1022384192871030826),(1556,788223404620783751),(1557,788210208870621214),(1558,9335115476166841483452),(1559,120959836332171),(1560,1139532212565377168),(1561,70376663900219),(1562,120960373448861),(1563,1116994973847265323),(1564,846779546028318867),(1565,1974335),(1566,1139544860908757149),(1567,16913465473),(1568,16242221179),(1569,9150404799260976144438),(1570,9335137996364538454189),(1571,74959009283906837427200087),(1572,136349643120727),(1573,136353804386393),(1574,136349643120670),(1575,134704335896755),(1576,963883580156223566),(1577,6752183951195412414550),(1578,1026919682631098536),(1579,76171292622640105330761906),(1580,927847086824210465),(1581,70428415467721786926940354),(1582,103366643605651),(1583,475422173577717847109814812808),(1584,783720353943920781),(1585,138552290582606),(1586,1121502421631434782),(1587,136902151077918),(1588,698092029250625550),(1589,4353895520541424082966),(1590,136904567341208),(1591,963875885588070463),(1592,927840490828922958),(1593,9664208929),(1594,1080977172481056822),(1595,4722659249834464370713),(1596,1135009369000632363),(1597,927841582420713487),(1598,76472122120488911333630093),(1599,119311374590104),(1600,4612235521359776063548),(1601,292760367212609550),(1602,7158178969948368552070),(1603,62126769430560),(1604,69521389057112788866498754),(1605,576523981403512894),(1606,576523981403381822),(1607,131957301805227),(1608,9150688559029829476539),(1609,138548935098401),(1610,9298276039463032750258),(1611,73146875099735434166681735),(1612,8486430115490425069607),(1613,1117024656970113136),(1614,4612231017210392829981),(1615,6641625096038660710431),(1616,869295345074798638),(1617,9298194954321929101383),(1618,8855473083357954695207),(1619,576522880616620064),(1620,963853893275631759),(1621,1116991675178483832),(1622,2914864812663677116442),(1623,45943092210917994177880096),(1624,1139547611030003891),(1625,292759816382890001),(1626,1135024762164027481),(1627,9335151504963860447420),(1628,66528373276760),(1630,355810211233259542),(1631,76171477310752275358351477),(1632,626472622282310604104041676952),(1633,481917598943272974),(1634,124806650757288),(1635,8412557571359201657000),(1636,9298276039463032807607),(1637,1139543211641249949),(1638,463918595676708878),(1639,73147908135406415270502539),(1640,1094478076094898346),(1641,1094478076094898315),(1642,67626139844640),(1643,100067302817846),(1644,4243237584543737667631),(1645,102266795712559),(1646,1067478468093370536),(1647,133605160050823),(1648,563012081130143773),(1649,990911229328998604),(1650,85772108693537),(1651,6457018031068129869854),(1652,837769589873303595),(1653,9335169510015715664027),(1654,1139544311555612853),(1655,133056343490679),(1656,1139544861982597307),(1657,64684246648837511576215634),(1658,136355683680375),(1659,1035926881885814886),(1660,9150620988537844391975),(1661,1094500068206264470),(1662,133605092892873),(1663,355825057190371342),(1664,4722875425365827223599),(1665,56826413369847950583717926),(1666,1139544311555645621),(1667,35667112099758000954531865),(1668,4722659250934311542813),(1669,4722659250934311542809),(1670,134703060787329),(1671,76472970675220451356410024),(1672,532543),(1673,516143),(1674,532372856547274895651708911754),(1675,9150548929847785488503),(1676,70376932425790),(1677,4501275802401721540637),(1678,16711983320),(1679,869298093920878737),(1680,138555110088899),(1681,265742616665235481),(1682,1099011913835569335),(1683,124806113878154),(1684,869298093786661009),(1685,97318457401482),(1686,9335174029558261653676),(1687,8412710711340395880598),(1688,963849490866233359),(1689,123314603015258981840519234),(1690,15053106169082238533698),(1691,70377133752379),(1693,111608014168078),(1694,529896674458650665234094448726),(1695,1085497266528452713),(1696,2287661995112265916430),(1697,68723839295520),(1698,1135007169910759478),(1700,16376553667),(1701,70376932425787),(1702,698125016478736434),(1704,7896075757243361075286),(1705,7896075754493575372886),(1706,792729753094307879),(1707,117659489140822),(1708,126456051982423),(1709,355814609212612625),(1710,121503618818080),(1711,8855256858896579870752),(1712,7600923311625103474720),(1713,79173226815504),(1714,76473745663681218024734920),(1715,508942496181911584),(1716,138548129783824),(1717,626470506071704371203474423965),(1718,8892357563211104788625),(1719,15369650290),(1720,133054732394574),(1721,950324398467506246),(1722,64684246648806721492082702),(1723,1139543211641364653),(1724,950324398400258070),(1725,4353895519991332724758),(1726,963883582169399346),(1727,136355683197048),(1728,1035945574254034994),(1729,819738700904022040),(1730,117660630130774),(1731,111605799575566),(1732,2287607951916737413137),(1733,576496489652813855),(1734,35737349390367),(1735,846779545893945483),(1736,76472675437228434505547921),(1737,6419746178422087532561),(1738,927844337978490958),(1739,1134992876326101017),(1740,580990743364321294),(1741,8707655931444491026493),(1742,1135039059975954544),(1743,7859033637662647066764),(1744,927827845304074318),(1745,9150454359204419666040),(1746,62870046285209169762017416),(1747,16241352734),(1748,76473745659151227903459498),(1749,1022417731935420554),(1750,138554572234864),(1751,698092029250625558),(1752,62126769430559),(1753,1094478076094881946),(1754,109406776320014),(1755,851283145185796126),(1756,1080977168656080974),(1757,126458199982199),(1758,66496823744058005491163275),(1759,4169428079254035374094),(1760,4722659249833994739744),(1761,136354877857822),(1762,139104060145821),(1763,1080962878159519856),(1764,38689795484595755224915985),(1765,515043810768819082324989821067),(1766,2914878323462559227926),(1768,65425304322080),(1769,1026919682966642856),(1770,133053121749022),(1771,126456051982451),(1772,837755296490463263),(1773,837768498281513083),(1774,16241868923),(1775,133055269265494),(1776,9297996744808886403130),(1778,16913416315),(1779,869262905857409130),(1780,113262180917326),(1781,4464643547224429158422),(1782,69820188958170200666505248),(1783,136351925100664),(1784,12483256350),(1785,927843781712404495),(1786,7158178974346951868550),(1787,1139544862251032757),(1788,869298093987930257),(1789,15503065118),(1790,16912957563),(1791,16913399937),(1792,102266796204086),(1793,1080966172666880043),(1794,16912441374),(1795,126451824091242),(1796,15502655534),(1797,5571272528717855055889),(1799,8965959893569615552647),(1800,9335147007960497430700),(1801,1139544312495177909),(1802,869297544030847121),(1803,105563317084191),(1804,10201079841),(1805,1117024661198004336),(1806,1035927980054863896),(1807,1040393640692138016),(1808,85772107784223),(1809,10470228001),(1810,534855081124773986020482080782),(1811,4219216619733752395862889345433736),(1812,26297051441430848226975769),(1814,1089936538416848943),(1815,360331405596942367),(1816,16173744174),(1817,126456320450662),(1819,130306893521050),(1820,133048893849664),(1821,114907555790880),(1823,1117012018358452376),(1825,1135020366264770638),(1826,1135024764043100249),(1829,10201727009),(1830,1135033564296872055),(1831,1035911484024758359),(1832,1135039061318017102),(1834,1117024663345487984),(1836,9298276039463033053394),(1837,1859751),(1842,1080990362393010288),(1843,1090003066655006832),(1844,1089997567486255182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a2106ce270175 0x28c1db80590aa6 0x2ef4520820d005a 0xd9c24e82c705a6) (w 0x1e6419582d103a6 0x90436582371362 0x202471c806f0efa 0x4250857d077a)) (q (w 0x3892051c57b0606 0x23c1de88090942 0x109c399806f0efa 0x28c000857d0ff2) (w 0x471688368003 0x1432000c06f0efa 0x324000406f8942 0x28e68c80019c72))) (q (q (w 0x1412094c5471271 0x34620e9c647094e 0xb545de42978c82 0x1b2c3878abd05b6) (w 0x1f1c399817302d2 0x212405e40c98192 0x5bc39942ed8246 0x55a064c0c90dde)) (q (w 0x24c6d240af815e 0xc4664388368607 0x134218ec3571471 0x23c67f41db83b6) (w 0x90c064836e863f 0x14321dec6270c66 0x2132223c42d0c9a 0x1dd441e446d9a26)))) (q (q (q (w 0x331c60f45058c8e 0x1f122e8c81d177a 0x1d844fb467f9b7e 0x1d6e25485088e1f) (w 0x160c2bf867f0f81 0x56604281588cff 0x1f046898a691199 0x1c7c35a86dd01de)) (q (w 0x4940b581588ec3 0x85c12783090d76 0x2f645ed88cd046a 0x12ac3e482c705a2) (w 0xd4c3cf80ef0ec2 0x21fc4938d130e3e 0x1db20acc6b50dba 0x2f6c28f4761850a))) (q (q (w 0xa141808b668edb 0x1f9609f8c228eeb 0x249a218c4311b69 0x7440ce8bcd0462) (w 0xd4c3cf87b70582 0x249a118c87f124e 0x2543dc86bb0cfe 0x249c0ac807f0136)) (q (w 0xa143db81a10576 0x160c1a9879f10fe 0x1db204dc9270462 0x16d43e5467f8f7e) (w 0x2fc45e982fb17d6 0x1f242a582e90a92 0x15fc3e2809b0f76 0x1ad413e85830f82))))) (q (q (q (q (w 0x8c414387c7124e 0x16d61a9879f10fe 0x1aec02480850861 0xf6c3e28007049e) (w 0x16d42bf88cd05a2 0x1edc0d08d130e3e 0xa1c13e82bb050a 0x1e7c493887f0462)) (q (w 0x26c3dd87bf06a6 0x15fc43d87c48093 0x128435a86dd124e 0xb404a86bb07b7) (w 0x68404d87bb0092 0x1e7c3db8231050a 0x12643f892706a6 0x21fc316858301ed))) (q (q (w 0x1f2402489270006 0xa4c1ed843a8137 0x15fc2c18ccf09ae 0x24435d805d0016) (w 0x282404d82d114c2 0x1efc43f892703fe 0xd4c3cf804900b2 0xaec20c82348137)) (q (w 0x19fc530830d0ef2 0x21fc3db87bf0282 0x2f9404d8bf10006 0x1e7c493804903fe) (w 0x32a40ac404986a6 0x12415f86b50902 0x26e493858310fe 0x21540818a7b0e85)))) (q (q (q (w 0xaf415f83530f3e 0x566493887f0092 0x1eec0cb87e50135 0x1ad4024858502b2) (w 0x1261a9879f124e 0x241204dc14b09ad 0x87405e414b8952 0xd6c39a4159842e)) (q (w 0xa4e3168a548463 0x343415dc64f17b1 0x15f45f143db8bf6 0x1f1c4c787848863) (w 0xaea21dc64f0f82 0x16d60db81b1036a 0xaea33fc64f0f6d 0x284c2ac861d0676))) (q (q (w 0x1f022aac5550d6b 0x193c3e1476d8c9e 0x20fe5f2840c9037 0x1e122a0c64f0a81) (w 0xcec184484d8c9e 0x2e3c15282ba90ab 0x123243dc61f1446 0x193c3e3487f8112)) (q (w 0xb4416382ba9123 0x193c3dc443b8876 0xbac2a048a78862 0x2496031863a8a83) (w 0x18545ba49278406 0xb4445149398b7a 0x16a414e80d70576 0x25464888a131216)))))) (q (q (q (q (q (w 0x10ea4d8c2d10575 0x30342bd891112a2 0x18b45f1857f03ae 0x24945f5443b9182) (w 0x2f944d8840c924b 0x15bc5ba8619124a 0x10c44888be31272 0x35cc2d449519426)) (q (w 0x15bc49c843b12a2 0x12842188a130c52 0x36141d18c0d1222 0x229c5f1857b0eda) (w 0x24440f486b49273 0x24e448885f70d6b 0x26c610b843a92a3 0x23042a085bd1826))) (q (q (w 0x12ec49c859512a2 0x284c1c9839507a2 0x15fc0eb857b1222 0x10ea2a0c62d17c6) (w 0x16d45098997171e 0x3364448443b8cfe 0x284c460843b0b7a 0x206c2bd876d1222)) (q (w 0x18b45f1857f03ae 0x17dc488443b8a82 0x2f8c2c886b49273 0x24442aa85948b23) (w 0x11e4671455597c6 0x16442aa856d073e 0x284c2a0843b1272 0x2f8c33f85b50862)))) (q (q (q (w 0xf44470861a8877 0x16d448885950be6 0x158c5078be30cfe 0x18722a0ca130876) (w 0x17dc50985911362 0x244421d85630a82 0x190c2218ce28877 0x10ec4248be30862)) (q (w 0x2bfa221c5b50cfe 0x186c40d84510b66 0xa64314862709a2 0x3594448844907fe) (w 0x284c5f184310782 0x15ec3b682999222 0x19fc4248be30886 0xf0621d83cb0b6a))) (q (q (w 0xa4a21dc5350d55 0x1c643e9429381de 0x2a7462d85fa8887 0x15062b68a328893) (w 0x85c3b682990b29 0x13ac2b886210af6 0x17ea14cca130726 0x193c35d45558c2e)) (q (w 0x22ec0478e308ae3 0x16522c8cbe30c5a 0x249c100464f93da 0x98413283da8403) (w 0x139c1cf85530c9e 0x244433f85b509d6 0x99650983c117c6 0xe7c2a982690c9d))))) (q (q (q (q (w 0x19fc2da84eb09ce 0x284c1e08be31222 0x1644661426584ca 0x2304634830884d3) (w 0x9942aa820f04d2 0x22ec2c8862d03ae 0x8dc40d84ef0236 0x139c1cf85530c9e)) (q (w 0x244433f85b509d6 0x15fc50983c117c6 0x22646c2426597c6 0x18b428080e701ea) (w 0x382c24e42699176 0xb4c45e82931b0a 0x15fc0eb8269109a 0x15c41e188bb0c5a))) (q (q (w 0xf044888be3088a 0x46c1cf826504d3 0x13bc27385b50cfe 0x2dd2132ca1309d6) (w 0x10c41c983951166 0xf0448882651426 0xa641cf429397c6 0x17ec15d85c70ade)) (q (w 0x99446a88d3058e 0xf0448882d11426 0x2c8c40d429997c6 0x151c0ed85b91122) (w 0x1f5c42682930532 0x12042bd876d0746 0x16444888be30c52 0x22ec509826511aa)))) (q (q (q (w 0xe7c2fa860a8527 0xa642a68c5b08ae 0x99446a88d30862 0x284c4888be30782) (w 0x85c13485948533 0xb1c15d856f0c42 0x2f8c16882990aa6 0x36141328a131222)) (q (w 0x144c40d42698526 0x166c14cc57b0eda 0xf6e5f186290c4e 0x151e1e0887b1425) (w 0x167a14cc29917c5 0x30822aaca77156a 0x166c1708451134e 0x230419d82990576))) (q (q (w 0x18a4313855504ee 0xf0445d8269109a 0x16f444885c90b66 0x9941498d850a8e) (w 0xf6a134c9111426 0x9a4310854108a2 0x151c2d985bd1122 0x9944888be30862)) (q (w 0x343461e42699426 0x332c29782e10576 0x24445f182690236 0x99645382651426) (w 0x180c68c42699a32 0xa4e688804884ef 0x1afa14cc85f03ad 0x12a403642bb909e))))))) (q (q (q (q (q (q (w 0x1ee457686e08783 0x27aa1edc2cd05a6 0xa4c13444318676 0x1c9c698815c8a8f) (w 0x1b8c0b187268aab 0x1c122b8c70505b6 0xac6158872702d2 0x58c382813d12c9)) (q (w 0xac416a86e30e4e 0xddc19885708b23 0x38542c8867704c6 0x8ee11d81610562) (w 0x1c9a158c3310611 0x8ee11d86c102e6 0x5722b8c4dd13b5 0x304a2c8c23b00fe))) (q (q (w 0x158c2b2880d0676 0x167e11d836e8b37 0x2be22dac23b1ba1 0x494532460b8872) (w 0x156433b464f95a6 0x158c2b2859b101a 0x160428087ee8ab3 0x159616f80890476)) (q (w 0x16d43dd858303ae 0x1c9c31b8dbb1112 0xcb419786768b37 0x19fe2c18dba8b6b) (w 0x1eec39385651111 0x19fc0eb859b0486 0x36ec54186371b76 0x20342ff855e8acb)))) (q (q (q (w 0x16241828c1b03e2 0x144414185c10366 0x6bc5b188050ab2 0x17fc68c451180f6) (w 0x994637880d0ab3 0x2014288832d066e 0x2032288c56500f6 0x166e199855f959a)) (q (w 0x166c13286d10f75 0x160c6088771100a 0x1ec2b2823b061e 0x20342de8c1a8b37) (w 0x162468c88050bfe 0x15941328c6f035a 0x2b322e0c2dd0b36 0x1c9a31bcc110aca))) (q (q (w 0x19fe371878d154a 0x1c12305c64b0c15 0xb7c0a481250cfe 0x141c45283770612) (w 0x18dc40685bd133e 0x166c2c4807b100a 0x52628885c10cee 0x9943dd82430b3d)) (q (w 0x160c60887710292 0x14462b28d188293 0x17fc0a4880b0c8a 0x5264068209100a) (w 0x35d22cdc5831821 0x5722cfc7270476 0x63c360824512aa 0x16043f7808f0b3e))))) (q (q (q (q (w 0x1dc403d823b0e4e 0x18de2d98cb88b83 0x5242cd85830b81 0x1dc409285548b83) (w 0x374c70a88df0612 0x141c0f482a90cee 0x8ec19985c106ee 0x5242cd807b1002)) (q (w 0x8ec70f41498b12 0x5260a487bb0b36 0x321a2aacdaf060d 0x1a9468c459b8476) (w 0x22c0938d328b83 0x3572045c3bf095e 0x35c14841278476 0x166e2cd8770895f))) (q (q (w 0x19fe450818f1c29 0x34c4608823b02bd 0x2fa441f46a58ee2 0x1b046988a068d6b) (w 0x70c43686090cfe 0x15943c681491006 0x166c3dd87711822 0x252c10046bf80f6)) (q (w 0x1eec19986bf107e 0x14223b6c07b0b36 0x57c5698af90116 0x2af426e87050c96) (w 0xb5c66e8c5515de 0x224352876d05ba 0x1f443a487ff0dc6 0x1dc460888010476)))) (q (q (q (w 0x1eec19986bf107e 0x2282045c07b0b36 0x22c16f82d50d6a 0x1eec19986090d7e) (w 0x20fa045c07b0b36 0x166e107821b1826 0x222045c08b0e4d 0xadc1bb86c1031e)) (q (w 0x1e341138237048a 0x89e3b88c110aca 0x1702352c2d51aa1 0x30442b288030292) (w 0x70c045880d0c7e 0x89c2e0c7710f1a 0x1594681878c844f 0x7c42e0807b1822))) (q (q (w 0x21b43c64227844e 0xcbc3528c110aca 0x20222e0c22700f6 0x70c40181491462) (w 0x16d416e880b0b82 0x30443c6807b044e 0x22e045880d0ee2 0x1dc40458c870f75)) (q (w 0x66c2f6408b8476 0x15241b78249048e 0x9bc060890b1016 0xacc15b88090476) (w 0x1aac2ac880d1a32 0x1594175878d100a 0x200c3dd8c6f04ca 0x30603d88090292)))))) (q (q (q (q (q (w 0x15940cdcddf1a31 0x165c6378265044f 0x180c28840c18182 0xd8c3934247900a) (w 0x2032159c78d0493 0x91a288c3331a7a 0x91e3c6864b0492 0xddc46f8b8112cd)) (q (w 0x7e44db8bb88493 0x9240c8880d1142 0x8ec2c680a5101a 0x21b2124c1450b12) (w 0x15943c68d1f031e 0x163606082b30116 0x1c9c32782dd1455 0x1c146a986e30112))) (q (q (w 0x8ec2c686c10492 0x200c2b288010f1a 0x1ec04588090292 0x144406082470566) (w 0x306060880500f6 0x1c9c1b181250b21 0x16cc4ea42478f1a 0x15944858c1b1016)) (q (w 0x52435588030b12 0x22c03d830503f2 0xd8c40285650abe 0x8d2124c78d0e4e) (w 0xc0406982831782 0x22c40087d30492 0x91c06081bb00f6 0x304325819a8183)))) (q (q (q (w 0x15943c6872706c6 0x1a944ce86e28183 0xc1c13785650f1a 0x22c060830903f2) (w 0x3152060c72700f6 0x306c151877305ba 0xccc104424783f2 0x17fc68c807b0182)) (q (w 0x304199880d0c7e 0x30603d8565100a 0x272a124c1b31a59 0xc3c2c287ef024e) (w 0x20343dd823b06d6 0x200c2a48d190bfe 0x994637819b0292 0xace04585650182))) (q (q (w 0x2cbc288c2fd1c6d 0x49c2de899f1422 0x202c48585850fde 0x17fc40685890566) (w 0x66c0a486ab1a32 0x1594060826518de 0x22e402807b0116 0x30619b8a430c39)) (q (w 0x355a093c8cf160d 0x304411341498116 0x191c40542278292 0x201c320880d015a) (w 0x89e11382650116 0x1dc439381bd0b3d 0x22c40382db1822 0x22c40386770afe))))) (q (q (q (q (w 0x15f454587ee837b 0x63c26e86c10c8e 0x15bc592894b15de 0x2b4405807b0476) (w 0x16b2159c08b100e 0x2b7c2afc9c10996 0xacc0de82830b8a 0x21aa0dec07b044e)) (q (w 0x1ec2b2878d136e 0x200c0e1897f18de 0x8ec0a487710af6 0x99404588070f1a) (w 0x5260de87bb18de 0xace18384cb0b61 0x303440181c3136e 0x15fc31087710af6))) (q (q (w 0x1e340a4833b0ade 0x89c04588070aca 0x1ee0de8c6f00f6 0x15fc4028c110ab1) (w 0x1ec40686410aca 0x21aa03dc08b100e 0xa0c0d98c0d0556 0xd4c52f87828117)) (q (w 0x128c25286868293 0x118c2308290837b 0xddc0f48dd2844f 0x15963208a6a8557) (w 0x2b43ce45898f3a 0x16460b0815c8b1b 0x1d2a134c36704d1 0x135221ac435086e)))) (q (q (q (w 0x2aa21bc4d10286 0x59c4c6459f8b06 0x50434245b59a22 0x7443f187791706) (w 0x17040ff8bdc8b83 0x7443f187790b83 0xcdc19d8dc68bdb 0x17b60e485ed0c7f)) (q (w 0x193e0e482a51b8d 0x1cc41498167128d 0xcbc3e285ed1076 0x17b632783390e1a) (w 0x17b40e887e30ef1 0x994166863c8c9f 0x193c2f685c08c7b 0x9dc41745c183a2))) (q (q (w 0x17b641b85831cce 0x18f2327c2cd003d 0xa4a31ec2650666 0x7a352c62d0c9e) (w 0x1b0616686bf927e 0x1a9436082650bd9 0x371a2e0c5c1140a 0x1dca371c2c5059e)) (q (w 0xb242a34705977e 0x114458288068e93 0x180c41b85b10c6a 0x160c3548b170e92) (w 0xaf4398882f1072 0x1b8c6e386ed0b82 0x1d2e0b6815e8e93 0x25923b6c1ff17c9)))))))) (q (q (q (q (q (q (q (w 0x1cc4149816d14da 0x1db45f28d15100e 0x1f8c3a482c30f8a 0x1bb42e082bd057e) (w 0xb446e342bf8dc6 0x342a15fc2bf058e 0xc143988293061e 0xafc0fc85c1057a)) (q (w 0x1bb416687c504ca 0x25142f646e385a6 0x18f4197833b0526 0xafc0fc83050dc6) (w 0x2b4a15fc5c1057a 0x40c34245c182ce 0x59c38845ed8202 0x21d441e463d8f92))) (q (q (w 0x33ba371c7990f8e 0x2d0c567474988c2 0x1dc613a84d48edb 0x180c4974779860e) (w 0x17846a5478d8a26 0x1ffe2ee80008fa3 0x142240dc0831535 0x2bc43cc484d894e)) (q (w 0x217e07a848c909f 0x23c11482ef1171 0xd8c1b842ef8c4e 0xd4c12182ee90db) (w 0x21d6064836c85df 0x213a43dc3f516b5 0xd4c06485050306 0x1df4399808f0f62)))) (q (q (q (w 0x213e2c087f90b06 0x10b40af84a1071d 0x213c4048505194e 0x20dc0648733011e) (w 0x1fe42c1877d015a 0xe3e3d883530b02 0x2c09f88b11809 0xc1c16682908f63)) (q (w 0x1b0e3fc86cb0d86 0x1bbc57784dd15c9 0xaac435818f042a 0x14140c1840d0522) (w 0x1ccc68987b10d86 0x1fe41c783330492 0x20742c1877d0b02 0xe3e05688370192))) (q (q (w 0x19b2361c4a71209 0x624226466d89de 0x1df615485ce889b 0x37123fcc393169d) (w 0x60c2954809867a 0x189c1b7481d99e2 0x291a448c633109f 0xa7415548a781f6)) (q (w 0x22e609a814c9167 0x90c3198c691815 0x2be05880ae9177 0x57a058c4a70a19) (w 0xf6459a48bd8c66 0x237e0c780bc9183 0x238632681711b91 0x1cc2488c36502bd))))) (q (q (q (q (w 0x38a437949278c96 0x24be6898737101a 0x122249cca591201 0x1bba4a3c50912b2) (w 0x24a8c6f30bfa 0x256668c89558bbe 0x1cdc4b3cacd0e5d 0x84c101498d8e62)) (q (w 0x130408349a7816e 0xd5c02449b1972a 0x1c7a4dbc2651a32 0x2dba4e5c7310da2) (w 0x11a4eac1610166 0x422023c00300d6 0x60a035c27d05a2 0xb0c6558ca10c8e))) (q (q (w 0x2b463149ed8592 0x190439b4a0797de 0x321c5698730941f 0x28ae11b836e9427) (w 0x28e60f2896518a9 0x1d92429c59710a5 0xd941b186a519ae 0x16f42834a4186e2)) (q (w 0x290e2e48df68a0f 0x2fe2523cc3f003d 0x2b416489170586 0x29662be86c094ab) (w 0x75c52c8a070305 0x1b042bf86c11482 0x15bc15986208d83 0xaea52cc2870676)))) (q (q (q (w 0x8546e985950c86 0x29040eb826519a2 0x1b043dc87f10f9e 0x1b842d585f515b2) (w 0x303452c8c9505a6 0x15fc14381ad0116 0x390c64042bb8afa 0x17fc15d830f0672)) (q (w 0x1ee43fa8a590ffa 0x16ac2d986c10afa 0x27f215dc287181a 0x290468c45f585a2) (w 0x17d4536c26514d7 0x15fc04582bb18e2 0x17d62be86c10af6 0x2874539ca370ff5))) (q (q (w 0x6142fa85ff0ffa 0x1b043dc87f51482 0x15fc15d886b061e 0x616143857d181a) (w 0x31c40c282cf0dc1 0x15fc2be808b0576 0xcc0188a04830b 0xae0158e0e8067)) (q (w 0xaee3b0821118b9 0x170638185c10e49 0x284c2facad30e3d 0x17d61b585f49507) (w 0x28e447cccc511f1 0x7941438a090422 0xe145174a39854a 0x3174545c19f0346)))))) (q (q (q (q (q (w 0x38644e54a9b99a2 0x28ba4e5c2650e3e 0x1d8406882bb1a4e 0x28e45d442bb8016) (w 0x1dba51cc2870582 0x28e406a86a90a7e 0xa1c00282bb0582 0xa1c72d82c08577)) (q (w 0x1dbe2548a908a7f 0x1aec35686cf0d5e 0x38142f185468d5b 0x34c435680830e5a) (w 0x21c44a6c94d0d5b 0x133c0bb8587084a 0x33242fb82d3093a 0x4940dd833b0672))) (q (q (w 0x28bc1c28ad91472 0x754015803303ae 0x16ac1548529000e 0x2a7614382c103ca) (w 0x21c41698e4b1299 0x133c31084251992 0x2b6409284cb027a 0x16ac2948a2f070a)) (q (w 0x11840158033050e 0x2a746688cdd0b0e 0x7940dd8a3903aa 0xaa42948a2f0582) (w 0x25360eb82870b56 0x29044a681410339 0x28e415d81850d82 0x14fc51783850582)))) (q (q (q (w 0x16146ca453f850e 0xb0451c853f03a2 0x17043dc453f850e 0xce431281251482) (w 0x1b040d9833b050e 0x1b4c3b787268b83 0x5dc569871f0dea 0x1f2c43187368edf)) (q (w 0x109443886ad0ede 0xcc0158103099e 0xa1c56c812501ce 0x5dc3558a2f070a) (w 0x5dc56989ca8067 0x75c3558cc905a6 0x29042e085850b02 0x1894092830f01ce))) (q (q (w 0x6cc19d82870672 0x59c45645c18d82 0x4f40eb86970486 0x1a1433e87470b0a) (w 0x1b041328a410e86 0x61418781410576 0x1c7c6c486ba8d5b 0x21c44228e4b06da)) (q (w 0x9940838495084a 0x14a462a82cf01ce 0x161c51785ab15b2 0x3c0ff86ab03ae) (w 0x2824545805b00c6 0xaec3608a410d5a 0x61429f85c1061e 0x1ee2356c287054a))))) (q (q (q (q (w 0x16040eb87f71a02 0x99452086ad0b06 0x1ab60c2830f0d82 0x1c7c36e8a2d0f75) (w 0x4f40bb8a130edf 0x29040eb896d024a 0x29ca456c0030d82 0x1c9437082d102da)) (q (w 0x8942c288cd18e2 0x3ec08182a5115a 0x290418785c10d5a 0x14fc07381850d82) (w 0x1b8457687ee830b 0x161446685c18e4a 0x4943608a41044a 0x2a6c08180fb1752))) (q (q (w 0x1ab629f818519a6 0x22b614381ad10d5 0x279c1748d2717e9 0x160409e803285d3) (w 0x17043dc403381f6 0x6d410a8c130066 0x75c45682e910d6 0x2a6c07d81030d5a)) (q (w 0x2ea46698cd1024a 0x2904143853f030a 0xf6c39240338d82 0xc1c09287ef1482) (w 0x1a0c13b86a6830b 0x24ec13289f7019a 0xa44ea8a8284ef 0x15f409280e70046)))) (q (q (q (w 0x1bb4516880687b7 0x4942e0cc870e62 0x4944ea876f0afa 0xf6c160870f004a) (w 0x6142c082d304ee 0xc1402f820f0426 0x75c01986c1060e 0x4f40bb40259482)) (q (w 0x6160928a410b82 0x1b1c211841b0171 0x26cc65984db0326 0x180c492880901de) (w 0x34646d38de51202 0x9de2c0893b04ca 0xe7c438803d0419 0x1b2c6f288c917da))) (q (q (w 0x218c6c48d1900fe 0x9dc377873301de 0x160449d81b504ca 0x85410780090006) (w 0x24ec132819b0426 0x11fc0bb419b8b02 0xc24109819b02c2 0x15f40d98a41030a)) (q (w 0xc243c684da830b 0x4f40bb8a2c8337 0x1684228819b024a 0x1eec3e38af70a26) (w 0x1f0c38f87c10dba 0x1b0452082d3030a 0x160449d828504de 0x59c39741858066))))))) (q (q (q (q (q (q (w 0xb445308c528337 0x12041cf8b9516fe 0x9de1fc8620841b 0x8321edc4eb09ae) (w 0x35fa106c285057a 0x323c001857b01ee 0x189c2e78b0717d6 0x2774183827d0612)) (q (w 0x108e5d48de507b6 0x16140eb81850401 0x17ac00187750816 0x27741ed8423041a) (w 0xc1c6f28c41137a 0x61631983091752 0x24e2100c2d11779 0x6146d382d3024a))) (q (q (w 0x18cc16382010676 0x8366ef8ddd1bca 0xada1edc6331c51 0x1e64211c62f0c66) (w 0x4946568da688ff 0xc3198d7116ce 0x28d414845a1800a 0x22c403189890b83)) (q (w 0x2f9a2f5c4d509ae 0x189c71d46ad8366 0x129c66a470f8192 0xcec100477589ba) (w 0x37746f28267030a 0x8042f58b7c8403 0x15fc2be87b11bca 0x23c0648c691bba)))) (q (q (q (w 0x75c2be8d711b4e 0x1a0a100c6330afe 0x6145bf85eb8282 0x37742bf857d0f62) (w 0x103403b85948f1b 0x254c30a878d0e1e 0x2e542a985fb0b92 0x80426e84eb132e)) (q (w 0x37943f38ddd1882 0x1e6407a850080ef 0x75c6d380c9041a 0x1dc6ef86330afe) (w 0x3da03bc57d1ae2 0x377c3eb87990b42 0x23c2bd80c90c4e 0x75c2be8d711b4e))) (q (q (w 0x1dc41e86330afe 0x2b144ad8a328403 0x64c05e45a1932e 0x7ac03e8035013e) (w 0xb3c0e6820314b6 0x174204fc003035a 0x27c2ca856f0406 0xf4451580030afa)) (q (w 0x40c1d68b7f1132 0x18cc2bf80c91bba 0x15f410085a10726 0x2bdc6f28c410fce) (w 0x3dc3138077003e 0x1dc41e857b0c4e 0x5044b48b7c813f 0x22f205ec08f0c66))))) (q (q (q (q (w 0xeb4440890101da 0x1e640e180bd0d06 0x8042d08393013e 0x1ec46d3808f00ee) (w 0x15f406488291ae2 0x18cc2bf81d70af6 0x1f9c6ee8c411bca 0x1bbc5a7807a80ef)) (q (w 0xab41c980ed01ea 0x27c06488bc813f 0x70c21140bd9882 0x31042c08829013e) (w 0x27e05e808f1ae2 0x1ab45de85790181 0xdd409340bd9852 0x1f462f40c18666))) (q (q (w 0x19b411781f90726 0xf405e8c8f0182 0x35c41f380850d96 0xc03b8de50b0a) (w 0x27c0eb82ad0726 0x57c03f8ddd0c66 0x31045a7890101da 0xf631983930192)) (q (w 0x2f664786ad0af1 0xf6156803d00f5 0x3242c28daf16cd 0x18cc04f81d70006) (w 0x1401e848101ea 0x377c0648774807b 0xf43cc820d107a 0x30603b8310813f)))) (q (q (q (w 0x2dd4060858503ad 0x83400f8af7013e 0xe4c06486330c4e 0x27e01e8799072a) (w 0x20dc2c187451051 0x321c0eb40c180ee 0x20f400f8af70182 0x2d3c5bf8901172a)) (q (w 0x189c01e8799013e 0x20dc3f38c410c66 0x1ccc1c980c900ee 0x26cc4bf8622807b) (w 0x3243198627083a 0x265c5778af7000a 0x1f9c6f28c41007a 0x1c046d3409f9bba))) (q (q (w 0x2f404f80c1824a 0x1e646f280c900ee 0x2ef204fcddd1bbe 0x49e19d82ff1852) (w 0x27c55080c116cd 0x265c00280030192 0x1f9c6f28c41007a 0x1b8a04fcddf0f32)) (q (w 0x20dc59880bd15de 0xf44cb80c900ee 0x18cc0eb87e71882 0x27c2060cde51bba) (w 0x35c436588710762 0x310403f808f0106 0x574100c3990fce 0x75c04f80c90182)))))) (q (q (q (q (q (w 0x3060928da70c66 0xfe457783bd15ed 0x107426b8457073e 0x377431981d70182) (w 0xf44cb8077106e 0x27c3f38de51882 0xee01d86ca8183 0x8cc1178717010a)) (q (w 0xf642958adf177a 0x2df40fc83fb07ea 0x35c46d3861b000a 0x20dc26b88c907f2) (w 0x310401e899700ee 0x377406087e71bca 0xc460938620841b 0x160c30f8a3b1391))) (q (q (w 0x189c19b8267107a 0x265c03b88370c5e 0x1f9c6f28c41007a 0x21d2211cddd0182) (w 0x49e18781270aae 0x3374448824b0075 0x8cc1178afb07fe 0x49c001840d0c42)) (q (w 0x20dc31986270846 0xf44cb80c900ee 0x3043f38de51882 0x2bdc6ee820d027a) (w 0x27041ba877c8077 0x265c6ee83990076 0x1f9c6f28c41007a 0x115c5e7403b8182)))) (q (q (q (w 0x27c060803b073e 0x3794620803d132e 0x144430f403b8fce 0xe644cb85cf167a) (w 0x27e594827d0fce 0x27c16884311779 0xf44cb8b2904fa 0xec3f38de51882)) (q (w 0x26ac188409f9bba 0xf646d38ab70d96 0x27c5b3872b152a 0xc03b88370732) (w 0x310401e8997000a 0x35c46ee87e71bca 0x115c309409f8b0a 0x1403b839f1466))) (q (q (w 0x3794620803d132e 0x27e04f85850fce 0x75c01d86270305 0x7b2060c633013e) (w 0x161c5cb81d50766 0x60e04788ba824f 0x1cac3108da705fa 0x14646b8812716ce)) (q (w 0xc0648077106e 0x310401e8997000a 0x377401d87e71bca 0x2bdc319809f03ae) (w 0x17dc67541278182 0x80445d82fd0c3e 0xf844cc86f91b4e 0x20dc0938aa11192))))) (q (q (q (q (w 0xf44cb80c900ee 0xec3f38de51882 0x18cc04f81d71bba 0x20da060c0c115ee) (w 0x27c0eb8127877a 0x2cc400f8af70c66 0x1f9c01e89970182 0xec6f280771882)) (q (w 0x2c34341403b8c4e 0x27e03b8126807b 0x11fa060c13f0bd5 0x24046ef81c301e2) (w 0xe3c16f849b1052 0x1e6445286b50bee 0x80c28788b10502 0x8943f38683007a))) (q (q (w 0x1f1c199830716e2 0xec0608de5013e 0x185440e403d9bba 0x18c0fe84d71836) (w 0x2dc4183803d0016 0x189c04f87c70666 0xec06080771bca 0x357441b403d9bba)) (q (w 0x1745f8409f8192 0x16146b8809f09ae 0x379434681ff14c2 0xec06080771882) (w 0x3774319803d03ae 0xb840858900813f 0x11442e782d10f32 0x2ef44258ddf08be)))) (q (q (q (w 0x35c183833b15be 0x30404f868309aa 0x3066ee8de50076 0x304597872b0c35) (w 0x377442580771bca 0xee01d809f0d06 0x20dc2c28b8b1ae1 0xf40eb80c900ee)) (q (w 0xee01d84dd0c66 0xccc5b88247060d 0xe542e38cb6807b 0x187c26e884c80ef) (w 0x2bda04fcde50c4e 0xcf438583330336 0x377401d86031bca 0xe5422b841c8183))) (q (q (w 0x18cc0608a368193 0x37941998af7061e 0x2ac2060c8331bba 0x2bdc18786330c4e) (w 0x377419e870b0666 0x42e01d86031bca 0xb8401d86030181 0x379419b833b17aa)) (q (w 0x180c08586eb1bba 0x28b448040c18076 0x377c6d381250c66 0x21ac59482c50217) (w 0x50409f86a70366 0x180c6ee80c1060e 0xb4c58341278076 0x66e18282cf19ba))))))))) (q (q (q (q (q (q (q (q (w 0x27646ef83db0049 0x2c1c0eb84eb0996 0x2f5466e81f90c42 0xc1c6d383050c66) (w 0x180c060819b1202 0x37946208ddd0076 0x21ac68a810a804b 0x1f7c01281ad039a)) (q (w 0x50409f86a7060a 0x304093819b060e 0x31046ee803b0c06 0x4946d38ba51bca) (w 0x37740608633060e 0x40c0858184804b 0x3772093c0c11bba 0x1a7a0cdc0c1030a))) (q (q (w 0x42c675854b1512 0x31046f28b070336 0x3774012827d0182 0x13ac697410b824e) (w 0xe7c5ca8b7e839b 0x1dc0e689eb03db 0x1dc5168dde80ef 0x4946d382d117aa)) (q (w 0x2404093810b030a 0x1f7c6208de50c66 0x9f4060803b0c06 0x27a085cddd004a) (w 0x189c41985ef0b66 0x30401d86030c5e 0x27e6ef810b05a6 0x27c25382d31065)))) (q (q (q (w 0x377c085803b0c06 0x2f5403b854a813f 0x27c0e682cf0c3e 0x379408580fb0336) (w 0xec30187df1882 0x3774012827d0182 0x1a9c0a0818480ef 0x3774012828500ee)) (q (w 0x96060803b0c06 0x369a03bc6270c9d 0x180c03b802514a2 0x1c046ef40258076) (w 0x59c09280250f2a 0x37746d3813d0e16 0x75a03bc03b0c06 0x2d3c04fc57f195e))) (q (q (w 0xe7c01287950c66 0xec30187df08ae 0x15f46b885411882 0x59c09f81410d4e) (w 0x3043108da70e16 0x180c6ee813d1bca 0x9405e80770076 0x37746f280c10c42)) (q (w 0x2dc01c819280ef 0x18cc52240b98172 0x25411780b88217 0x16146b8810b0d8e) (w 0x15cc1ff830510d6 0x187c57d852b00ee 0x940608de50c42 0x504353812506ce))))) (q (q (q (q (w 0x4f43858167027e 0x37746d3803b0c06 0x1ec1d6849880ef 0x39c07680f50dd6) (w 0x132c56987950fbe 0x1dc275810b932e 0x369c38586a702ce 0x49409f813d0282)) (q (w 0x37746208de50c66 0x9401d86030fbe 0xeb41d48b6680ef 0x265c24e80050006) (w 0x49c42d809e824f 0x1e54319842d105e 0x1f7c62084eb004a 0x3794277870b02fe))) (q (q (w 0x2d9c6b8803b0c06 0x2be40018077000a 0x1c2c0bf84dd0c4e 0x379401d860309de) (w 0x1e54319809e824f 0x199c01d8603004a 0x35c45b3812701fa 0x1c2c0bf84dd00ee)) (q (w 0xec3018de509de 0x1a2204fc0050006 0x13ac2be8307017a 0x1dc0128ddd000a) (w 0x27e04f8de50182 0x13bc385817f109d 0x18cc01d86031bca 0x90c2be882e824f)))) (q (q (q (w 0x75c01d8603024e 0x1a9a093c5850c66 0x1ec43468307180e 0x9403b809f024e) (w 0x377401d86030182 0x30403b8306813f 0xa7414841279bba 0x27e012809f024e)) (q (w 0x135418380d70b81 0x37746f28077013e 0x135203bc0250182 0x1dca04fc307095e) (w 0x50410182dd0afe 0x103410a8cdd013e 0x37944e082a915de 0x1f0c01280c11882))) (q (q (w 0x377401d860300ee 0x13ac3ef810a813f 0x9409f81410d4e 0x5a409286331882) (w 0x13bc3858ddd1b4e 0xec3018de5013e 0x49e6ee89650217 0xf4414898703ad)) (q (w 0x2eec1f3857d0b02 0xc1c13782910016 0x13ac3ca862f0c66 0x31040128de5013e) (w 0x1dc3e180c1024e 0x42c6ee803b0c06 0xb1c16282e8804b 0x334466981af0586)))))) (q (q (q (q (q (w 0x2bb4397403b804a 0xee152803a807b 0xb3c0128461020d 0xbfc51c821117aa) (w 0xec0058003004a 0x136203bc2ff137e 0x1dc69282d104ea 0xbfc4df8063004a)) (q (w 0x1de01d821117aa 0x29f43e1833318ad 0xc3c09e870b0e5e 0x1de01280771412) (w 0x2fc411a821717a9 0x4fc353802b03a2 0xec01282ff0282 0x342c375409f80ee))) (q (q (w 0xb24167872f0f86 0x27c50481f917aa 0x18cc313830f00ee 0x201203bc03b004a) (w 0x1f0c68a86eb007a 0x2f5416481c9059e 0xec3ef863303f2 0x2ea40928cd119a6)) (q (w 0x1f0a01ec02500ee 0x1bac092863315da 0x40c07d88050c9e 0x2ea43138a9b0e5e) (w 0x164204fc02519a6 0x18cc36082ab011e 0x23c2be87f48183 0x18cc44b822d105e)))) (q (q (q (w 0x49440a80c10f86 0x28140dd81f11752 0xf40eb8cd1013e 0x9401d80770c66) (w 0x334c54d403b8e5e 0xccc6848742807b 0x504461867d0d2e 0xbac3198627117e)) (q (w 0x5dc2fa4077861e 0x1bca04fc30f0666 0x3814389880d15d6 0x17fc3198627013e) (w 0x40c07d813d0076 0x28243b0812500ee 0xec2ff802519a2 0xb444a2407781ce))) (q (q (w 0x27e00182030ec6 0x1bcc09e8d971459 0x17fc3198e05101a 0x49407d81030076) (w 0x6cc6938b548183 0x1dba085c0250006 0x18cc51e41278c66 0xffc05c812710ae)) (q (w 0x18840bb8afb0af2 0x7c265813d057e 0x8bc3548a2f0afe 0xc31986270406) (w 0x49407d80250056 0x1dc08182ff0182 0x49c32789e6824f 0x3372093c0fb0c4e))))) (q (q (q (q (w 0xb4460981858a4e 0xbfc060810b024e 0x2412060c077004a 0xcc0bb82bf1896) (w 0xccc19e890b0afe 0x26fc108809f0d52 0x3ec0608ba912ca 0x17fc01280030206)) (q (w 0x2a2a04fc0770076 0x9404f81ff0576 0x2ebc0cb40c180ee 0x1dc17f80c1137e) (w 0x306012809f007a 0x302085c8f918a9 0xa94108810b059e 0x9403b809f007a))) (q (q (w 0xb4c497853e807b 0x75c3558be10c6a 0x1f2c0e881d502ce 0x193c389819d1c0a) (w 0x1fb409e8141027e 0xec2ff86330c4e 0x9401e8a39140a 0x1de64387308077)) (q (w 0x188204fc4a71971 0x1c19d8cd119ba 0xe142658529033a 0x36ac51785ab1a0a) (w 0x79451c8141027e 0xec012803d140a 0xf625382788077 0x18d423084210d55)))) (q (q (q (w 0x42e31784888183 0x17bc6f7412781de 0x59e2d685b30b7a 0x18bc313812708a2) (w 0xec6f88dfd004a 0x9e42308166824f 0x943178627024e 0x49e01d87e91bfa)) (q (w 0xebc1d589970dc9 0x1c6429186ab0346 0x11844398cdf1086 0xec6fe80250c6a) (w 0x2e3c2a7899682cf 0x243468e83870d56 0x271448585bd1552 0x193c09384a102ce))) (q (q (w 0xec6fe80250c4e 0x66e1a08e12824f 0x16b20cec2d3024d 0x46a0d7c5c308ba) (w 0x181c36341bb9246 0x15cc57a41cd8d72 0x148c1c38997073e 0x12840b3803c83ab)) (q (w 0x49c0ce8def0596 0x132403641678076 0x16b459782018996 0x15ec0b386270b66) (w 0x2dac0ea83930d56 0xb3c1628ddb1be2 0x6bc09382cb0ef6 0xec6fe819d1bde))))))) (q (q (q (q (q (q (w 0x189c2f78633004a 0x59c0ce8def0c5e 0x189c2f741278076 0xf42d981678c5e) (w 0x49c31a8def0b56 0x189c0ce801f004a 0x6bc012403b8076 0x30342bc41279bfa)) (q (w 0x16f45088b8f07fe 0x6766fe80251216 0x6be0e681731be1 0x37f446a8b2f0c86) (w 0x1ec25389f907fe 0x189c1ff839f19fa 0x23546f780250c5e 0xb6c3f441cd9bfa))) (q (q (w 0x37f45b5816f17f6 0x37f40e686211be2 0x49e01d819d024e 0x67637e86070e15) (w 0x49a0e6c1691be1 0x7340ce84ef11a6 0x4640ab41279bfa 0x376c12e822111be)) (q (w 0x188430f85c505b6 0x37f42778025068e 0x7340ce81611682 0x5bc6f84119835e) (w 0x46609381190fd2 0x46a093c33d16f1 0xa6c43541af8666 0x6bc20f811b1a3e)))) (q (q (q (w 0x6be08c8161024e 0x1bfc38f81650d75 0x347c672416582f6 0x83c09e82d510d6) (w 0xddc18383050556 0x17fc5ea417b82c2 0x756112865904a6 0xb6c37581631c09)) (q (w 0x1bca0b1c70b17aa 0x83619888e91b2e 0x6bc10685ff02c5 0x464198832f065a) (w 0x6dc0ea886a82c7 0xddc182817b041e 0x4640d7816102c6 0x1f2c0ba8e048233))) (q (q (w 0x38120b1c119035e 0x58c2ff81af14a2 0x17fc46141198232 0x5d43e541638d4e) (w 0x6be52885ff02f7 0x9920eacc3b1849 0x16f42d4420d8a0a 0x22e2bf808a8443)) (q (w 0x24b2117ca0704c9 0x143184247800a 0xb0e32686d08577 0x3502174c2cd13d9) (w 0x2954132431186a6 0x3de32380f6871f 0x1f921dec91d0dc9 0x15fc2cf43db8016))))) (q (q (q (q (w 0x11e0d680468843 0x2a02064c39d0191 0x1c6462d439d8e32 0x10c64778c2c8847) (w 0x8a222fca691481 0x124245422986ca 0x122e1c08c0088ff 0x32221b1c36315a5)) (q (w 0x177c4ab4499872a 0x14162f2836089b3 0x2a4a288c5e318d5 0x85c2cd452b8366) (w 0x2f605e85748a7f 0x19422a0c6450be1 0x19346f6454b8c8a 0x7ee1be81fa8aaf))) (q (q (w 0x14521bec049158d 0xd5c1b745159a3a 0x15d63248d1886af 0x16461b3826506d9) (w 0x1fe207bc5e901ed 0x99423f459b872e 0xe461c8849888ff 0x18d424f83b30d55)) (q (w 0x2b4c03d80e708c2 0xec01286330e02 0x12fc66f44998232 0xec24c87948b3f) (w 0x50409f8163024a 0x12643ce45a19bfa 0x49401d85a10bfe 0x37f40a0813f02c6)))) (q (q (q (w 0xb6c16a80068b43 0x58c09284988b83 0x1e5224cc141027e 0x1de42d645c79a8a) (w 0x2b0a2e4cdfd004a 0x17242288481196a 0xec2e385a11082 0x173e07a810a8b93)) (q (w 0x1f2c24082df1c89 0x18cc313836b0912 0x17fc2e480f50c5e 0xc1c18784510232) (w 0x37f401d85c70b42 0x17ae2c189be8ba3 0x26c4a745f19bfa 0xc3418385f100c6))) (q (q (w 0x1145d8409b9bfa 0xc342f880630136 0xb74312409b9bfa 0x84441187630136) (w 0x26e6fe830d060e 0x17d604785810ff9 0x26c19687cb1176 0x7fc0eb857b1b5a)) (q (w 0x172408c86330be2 0x37f42d0830d060e 0x18cc2c18d928137 0x17c64708dac8b93) (w 0x46404d85c90d9d 0x26e01d85c701ea 0x189c196836d0f95 0x8dc1878dfd0c66)))))) (q (q (q (q (q (w 0x1f2c2f886ce86db 0x95e129825504ae 0x18cc0eb85f51221 0xec2e380f50232) (w 0xdb412b87628b93 0x26c2e48211061e 0x168418683070232 0x17442d8409b9bfa)) (q (w 0x9441a809b0d56 0x189c3d383068137 0x95e2d08dfd0232 0x4642be8cbd0fe9) (w 0x17fc01d85c701ea 0x95c1218dad0136 0x95e04d85ff0f86 0x2dc21280450771))) (q (q (w 0x136c2c0845d10e2 0x98c578808f0fea 0x16c02a8063001a 0x26fc197832d0006) (w 0x18cc12b8307061a 0x12046fe8119004a 0x205401d85c70b42 0x89404d85ff0fbe)) (q (w 0x1146c486c6808b 0x171c07a809b0bfe 0x11608c86330076 0x1fd202ac6331c12) (w 0x114431785851af6 0x1aac41280250b62 0x26c2ff80f500aa 0x1140eb803b0b8e)))) (q (q (q (w 0x1aa431a40458c66 0x18c4df4055804a 0x37f401289d1061a 0x171c6fe849900aa) (w 0x11601d804500f6 0x15641985ff1081 0x42a022c0451c09 0x181c3d0409b894e)) (q (w 0x2e3c533410b8fba 0x114012890b0b7a 0x37bc31b85ac84af 0x114425480250c5e) (w 0x16cc462861c86db 0xb5465c8bfb1bb6 0x70c4f1449985b6 0x38041b68ac28b43))) (q (q (w 0xdb62f48df10076 0x18bc1b684990fd1 0x141c1bb436d808a 0x9405682dd17f6) (w 0x37bc253836c8933 0x187a1b6c0450932 0x9431385ad0402 0x80625380450232)) (q (w 0x21ac2e2825b1bed 0x23bc1bb820f0556 0x941b683331772 0x157c183420f808a) (w 0xf5c4cb436d8666 0x63c08f811d006e 0x160429a853d1296 0x83c01d858310d6))))) (q (q (q (q (w 0x303435583870b7a 0xccc477802506da 0x2b045774037808a 0xc1c02f86ab006e) (w 0xde0228bb90666 0x7ac1da80a10069 0x72c2bc83930b82 0x21ac2bf85850466)) (q (w 0x67c10a81851582 0xacc06a838515de 0x23bc01d80370b62 0x2ee4199830700be) (w 0x114240836d0b8a 0x27c28e4037804a 0x27c2d9820080bf 0xdcc01b862f1bde))) (q (q (w 0x13241e0411d841e 0xb7c2d687e90996 0x94313811d0b7a 0x47601b80450232) (w 0x129c08fcb990b9d 0x37c401d8e010232 0xdc08e82571bde 0x47608c8b32806f)) (q (w 0x37c407a84510135 0xf2100c03b1c02 0x16cc2f78481006e 0x18bc31382010b5a) (w 0x87c6ed403d804a 0x153c65b8aa7054a 0x173c250890d1446 0x23ec2d686ab08a2)))) (q (q (q (w 0x37bc48585bd1282 0x947008df1007a 0x331201ec0450076 0xc2a100c33b066e) (w 0x304c2658403191e 0x1aac2a682010c3e 0x242c2de890d1446 0x83e01e8045004a)) (q (w 0x95e30f84cb060d 0x11442c18d7b1055 0x20e2185cb0901ea 0xc2c0eb857d1b62) (w 0xec3cd80370f92 0x83c319862f0e6a 0x292c3cd436d8942 0x1fea1e0c63303ae))) (q (q (w 0x1e6c18583c106da 0x18bc250820f0e6a 0x1e6a107c1190076 0x114401d87351586) (w 0x60c3c5430b841e 0x1e121b6cac30f2e 0x304a1b6c36d1586 0x8041cf861f0806)) (q (w 0xf062de85510a9e 0x11401e85bd04ad 0xb846794257804a 0xc2c48582570402) (w 0x943178451041e 0xf424080450076 0x1e6c08e8734841f 0x20843f589970076)))))))) (q (q (q (q (q (q (w 0x94022820f1156 0x28cc26e8a86823b 0xdc3e487351072 0x9410780451156) (w 0x3034205811d0726 0x476012820f0b62 0x1fec01289910b61 0x11410788ab023a)) (q (w 0x16cc04f411d804a 0x9431785ad041f 0x3d404d4257823a 0x26e12b8451023a) (w 0xc2e2f488e3090d 0x15ec2c1836d03ad 0x1204472840b0c66 0xc2c1d187930bd2))) (q (q (w 0x46401d862f0136 0x114408e803d006e 0x2414398403d84ae 0x806100861e8137) (w 0x269404dc57b0135 0x1144205862f090e 0x47408c803d094e 0x15ec3cb403d84ae)) (q (w 0x47408c877484af 0xdb61258d668617 0x1e2a1ebc4a70239 0xf408c803b023e) (w 0x16044d6411f87ae 0xf5c0b34499804a 0x47c08e84990b66 0x1dc0eb411d8616)))) (q (q (q (w 0x1c7c39285850afa 0x464319803d023a 0x11844fd4037806e 0xdc03d862f0c4e) (w 0x68a01ec0250076 0x10744cc83e3019a 0x126c35583ab113a 0x18d466f88430e32)) (q (w 0x23ec022852d08c2 0x9401d803700f6 0xf601e84a1023b 0x55c12a80df1ba5) (w 0xaaa08fc1890166 0x252a0abc2d50316 0x21ac155849f022e 0x32442c18bb90a7a))) (q (q (w 0x1aac08e88fb0a5a 0x11842d685c50c6a 0x9401d803700f6 0x60c41c411d808a) (w 0x15ec0eb87350ff6 0x4743e485830b02 0x18d445586ab1bde 0x11408c863308c2)) (q (w 0x9401d803700f6 0x15bc174403b807a 0xba201eca470afe 0xb2c61840458afe) (w 0x7c1c783450c42 0xf6022803d148e 0x1cd4388808f0621 0x1b043d9803d031a))))) (q (q (q (q (w 0x291c00f838f02c2 0x296201ec57f0efe 0x11619989bb0d56 0xb240228a791955) (w 0x291c2bd857f007a 0x191c00f403d8d7e 0x39c488401f807a 0x1161a08b0e807b)) (q (w 0x46610e821f03dd 0x47619988ef1a1d 0x1cda00fc2cd003d 0x2e144bc41839372) (w 0x1c9a0f7c50d1c8a 0x16b210ec72d0bc6 0x16fc29b42c98eb2 0x2f2c4e082088597))) (q (q (w 0x542166c293003e 0x62c46e42e98eba 0xe3e2ed8d188617 0x16c21ebc0ed1221) (w 0x32f220ec4650516 0x87c084446581da 0x1266485899f1422 0x14760b081530235)) (q (w 0x8221f7c3ef0f91 0x2f2a296c293003e 0x14de1498535803e 0x15363c185e50f55) (w 0x15464cf821f1421 0x10522afc85b1725 0x23c3fb45c9885a 0x3e406c45cf8e62)))) (q (q (q (w 0x1bf419187b481b3 0x171461e4323923e 0x135c4d184da8b8b 0x17be16a8e4a8ba3) (w 0x1cb2258c3e50961 0x2fca2f8c79301ea 0x22465e45f582de 0x1fa453a83188c07)) (q (w 0x243426184bb0ef6 0x154c26e8025015a 0x7c03d43199bfa 0x148c5da427984f2) (w 0x232c4cb4613932e 0x16f40568d4909de 0xc6601283191bfa 0x31b447782df0699))) (q (q (w 0x265c30981b7036a 0x942de8d4909de 0x9e423089d88c27 0xe5c26e87591442) (w 0x73430983930076 0x6763f48025033a 0x153c23386ab0441 0x130c169890d051a)) (q (w 0xc6401d8249033a 0x67627780250c26 0xb740e6c4ef0699 0x186446780251756) (w 0x12ec51082788633 0x5840ac8ce48c47 0x188c1b586dc8c4b 0xc641a583450c4a)))))) (q (q (w 0x189c26183cb07a6 0x184c1cb84dd0c66 0x1dea18cc19d061e 0xf4e319862706d6) (w 0xf4c0b0815902c9 0x24341ea83cd061e 0x288c5d583450696 0x186446785bd0632)) (w 0x6740128613072e 0x33b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241320050),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,58337017233056073467043871),(12,1188999232510689289),(15,1581239),(16,515043509127709532471063355532),(18,1982587),(21,1094477526070321287),(22,118761685377159),(23,70126220951342823417389230),(25,133603213631566),(27,11946385495),(29,1458299),(30,680069384403935246),(34,1139544311153041589),(35,53199119357152700186869899),(36,12885426239),(39,1012659133566734209357168435218),(42,138555109105784),(47,74960115962438372651434010),(53,9187505472239016763564),(54,909811795714834464),(55,119305602203680),(59,1080899647851200542),(60,4787153802823830210221431613161610),(61,14362787926),(67,4169446089253156413457),(68,117659959230487),(69,133606837543093),(77,1040379897736069150),(78,8523422700980447428758),(79,66528373276759),(80,117659959230615),(81,1089941486756053054),(85,9150666050926625734784),(86,139104932995265),(87,66498631664601462463430801),(88,576527278596030496),(92,515041091276016251770177159303),(94,8929305125891811532982),(96,1094492918897762454),(99,148112384208340102012529485600803426861523084094229770030329487432),(100,1139528917520498842),(101,954879131560116373),(106,133605830647955),(108,64987511238522682488291475),(110,64383048328715367900954771),(113,1012654900665982928595003195398),(114,534854175943384603354314457224),(123,126456119214201),(132,1026919683100868776),(133,12483256387),(135,15369502753),(140,596749970051835241733584781457),(141,12886179873),(142,9334921798841533825192),(143,310374076215306300052738174765237382774920),(144,4501487493026295537711),(147,139100771729565),(148,8596646656944328073263),(150,117570471193471488694116358),(153,83572547919905),(161,914332989407846546),(164,100066296062006),(165,508954591950536729),(171,8412584595705207955609),(172,7674696810111240904840),(173,864771402066083873),(174,279240771163602958),(175,279240771163570190),(177,1134987379708313723),(178,105563586428961),(179,67628086231128),(187,105563586494497),(189,1135012667535400991),(193,1134986279256711183),(194,130304208887976),(195,864793943195303969),(203,117657945956491),(205,1139544312495218869),(206,1139547609754976379),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,122105197422654854925770786),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(215,1135012667468292127),(220,1026919682631073959),(221,1139526167331815457),(222,15052993573043837698114),(223,2089335797133173826439968242941962),(224,1089998668676251814),(226,4169256927623446388768),(227,10847144912192706764806),(230,76472712416300919709663404),(233,66526628208720),(234,12214730815),(235,11677450286),(236,126456052433063),(237,8117513191789357686798),(238,6715407572583371096198),(239,139104530301141),(240,8855504605810728960144),(243,126455515504777),(246,616563056268892237742038507655),(247,76170222544830299038679072),(253,2028471242300489109506482273075206),(256,9335151504415446753448),(257,95669055742090),(258,102266125508746),(259,102266259726474),(260,16912924735),(261,100067303014454),(262,16241401970),(263,134698295541847),(270,126458199466014),(272,1139547611231699154),(275,968389930576674995),(276,216198623455862798),(279,132504976629838),(280,1139543208419590174),(285,14362001441),(287,4362567711),(291,8486470650642897944723),(292,1139547611030061237),(299,127005807738934),(306,1572993),(307,1139547609687875765),(308,67078128672830),(310,1080981568514555993),(312,69517699032671230961770526),(314,136355885326525),(315,1139531665762771132),(316,14362820694),(317,355818457503318033),(326,837769598330101906),(327,1089973376620331187),(328,1089971177462849682),(329,1572927),(330,133605830877331),(331,68727664984126),(332,105565331505198),(333,1139516820207960209),(336,116560246309013),(341,8412584595705812050080),(343,355820107844632593),(344,869297543829495962),(345,8966135554847280685234),(349,1035946125621125267),(351,1080966727188471920),(353,508942496047685664),(356,1099011913835561111),(357,75264598429080764441837767),(358,16376365119),(370,136352328237229),(372,5111711971772808855189187672096916),(374,310374242490502703344517289643383903584392),(375,304567404733485990960005644319),(377,133056342974570),(378,549472143847866394),(379,549472143847800858),(380,950361788171845811),(385,62871780292669494613074056),(389,869290946961055897),(392,265729972281516046),(395,62871263855890825760325768),(398,549504033309073455),(399,355825057190502431),(400,123617277192009961460531234),(401,1135009371148263485),(403,4612194984015327404061),(404,1012654900665982928595003260938),(405,136355684073591),(425,516155),(427,576496489652936736),(428,62870636635067122243977356),(429,1139547611097038878),(430,4612167936026263920666),(431,9335147001364232749195),(432,4353895502396998934550),(433,247715573772009494),(438,508942496181780497),(440,516126),(442,76473745659151227903459503),(446,7600923345158597246998),(453,14794739153262386675778),(455,576527830633398327),(456,1035949424760234190),(462,8486475169637500305608),(466,8966144558747664728211),(474,1035945575865450695),(475,1035941177416278150),(476,1035945575462789254),(478,14765670539),(480,42041886288398561291628534474988863675),(483,133606300901577),(491,2029353534884803715086),(493,113262248255635),(494,846779546028187787),(495,1486230763086635018),(499,113263389532298),(501,1135033558257033331),(503,136352327729185),(504,51132592922694),(505,1135012669683376192),(514,66800826302568819349110920),(516,7933036814230610911367),(518,8929070911221921120426),(520,130305953980587),(521,43985767317518),(522,43985767284750),(523,463918595677175822),(524,9298023808193931911324),(526,1094498968694907027),(527,10470162465),(528,1116993324646973568),(529,8597218685024632193230),(536,1139540461520175292),(538,14315123807346273828881),(539,990907379225952402),(541,1908963),(542,63225878470678),(544,74962293209714411527602344),(545,14497112150),(547,508955141706620960),(548,616567892931419408538531381442),(549,106115557187614),(550,65289410557456870878118033),(551,131955691233424),(553,531472589483401241),(554,1522279351851835410),(559,463919145969770518),(562,2914833287466285522969),(564,1089988771796639890),(566,508932599234945041),(575,133056343572544),(579,531473140380483654),(580,531473140380483606),(581,76472970774313388866068634),(582,531472590289027094),(588,626472924476817994562544238760),(599,1089987120515678387),(600,1026934527917006987),(601,15052993573043099418649),(608,9187505488733100589209),(614,8154397743114857177230),(620,517962341498273814),(632,9335079443521531822237),(635,74962255829773725093593105),(636,66525755678752),(637,702619819945746454),(638,463918595744325646),(639,3210012709596625575950),(640,2914864812663677116438),(642,463901001544753174),(643,9335174031211018813617),(644,70374918914080),(645,8855364967278741553182),(646,70374650413088),(647,873796744135131270),(648,463919145969901590),(650,623997044361407791259945992392),(651,16242229475),(652,1982691),(654,8117432186925086769185),(655,8412557571358597644445),(656,297140974714950986839901093940),(661,12550840494),(662,2064447),(663,12886147105),(665,515041091275998237371667669128),(666,12953534527),(667,1523775),(668,1026935627563204762),(671,9335174000420800831661),(672,545000433682022488),(675,12885901430),(677,549505682576826430),(678,1035930181091385402),(680,1139547611231649965),(682,56826413405845959263641622),(683,8522904704549994856480),(684,576529479699882046),(685,138550948356126),(686,74961887160654662267519095),(687,4624921765511848427887129443590280),(690,68725382578205),(692,8966135548799832473746),(693,30238650343438),(696,121501940981792),(698,549505682912059454),(699,9298240007363049431182),(700,131957301805228),(708,9297978716663931207709),(709,680086977596620831),(710,9187564022332639903798),(711,1094498968694874259),(712,292768064666468384),(713,8855473062466562695215),(716,8154384215269987958920),(717,118210990121095),(718,131957301854380),(719,1121529912307687559),(720,36573806464468972835561497),(721,626471413208700860254316232860),(730,576496490391003165),(731,74961886894906546500542494),(732,76473745663681218561597640),(733,70376663965755),(736,1026926829456531591),(738,1139544311152943261),(739,138550679920694),(740,62127709143054),(741,76473598022154291630325941),(742,1135043461982863540),(743,1080977167783157775),(744,1089988771125084306),(745,1135043461982617780),(757,1040434330206421130),(758,8855405529915917942896),(759,106115019964449),(760,1035927976699158551),(762,391856601444900889),(764,497712046973484638866670493838),(769,64684246648816068347559967),(773,62128581246993),(789,8486470663288824971398),(794,133605831139506),(796,133605092352135),(797,1089988771125354635),(798,9150449837458353037343),(799,9335133469124001595504),(801,8892357580805304238225),(808,576527830633734206),(809,6604465837232600956950),(810,14499438098204019736582),(811,9298086840439994327101),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(817,2203913),(818,1116992773615968284),(820,3318043),(821,133605831139509),(822,139101778436253),(823,131948912058401),(824,14942425704639981224002),(825,113262583201825),(826,3350823),(827,963869287847886934),(828,9335151513211942437019),(829,8929070908473007734847),(830,80273610948638),(831,869297542688546940),(832,1035908187906162790),(834,1080944184179867760),(835,15052993570294320398402),(837,8966135551548611543186),(838,8929066404873044705419),(841,12507189738243388162054),(843,702641815480746012),(844,131956832059439),(846,9039467613147485446204),(848,1116972981198831736),(849,806203161198420015),(850,1499199),(851,80273610948714),(852,1859759),(853,1884387),(854,9335142475223409205418),(857,136355885244595),(862,70376462540859),(865,544997683157917728),(874,684627416971264024),(875,133053390217246),(879,12483256435),(891,1139516821147582617),(892,972895730905047175),(896,391843406298734618),(898,9335169527061635629228),(906,58033051536459823407415313),(908,14497276099),(916,9298276008122253246514),(924,8966090515553747280019),(926,819735405792378934),(927,837749804301860922),(929,864771402066083904),(931,927821796849270862),(932,1035946125956661367),(933,2398355969803246813198),(936,47833453879321),(938,74962256217134969624412192),(940,12483715223),(941,576511335677034521),(943,117657945587801),(945,1135006073687965820),(947,1094493471136932041),(950,139102583742621),(952,1117027411856695450),(955,1080966173405634672),(957,105565599522880),(960,995414279334748358),(984,113262248444051),(1000,576527830230720567),(1003,391843406298734606),(1023,16241320039),(1037,4169428061659701960721),(1039,120960037904523),(1048,133605428486346),(1055,1089974476467519658),(1057,133605160050886),(1058,1080969473349263407),(1059,62127709175878),(1060,1026942225639678146),(1061,120960708993171),(1062,576527278931632160),(1064,4353895526037841174575),(1065,963884132261257331),(1066,1139513521673158810),(1068,1117012018828288152),(1069,8412692696941886718105),(1070,851282596369686674),(1071,4353823459647710224415),(1072,48383880863775),(1073,292751570045681678),(1074,1080990364070625361),(1075,131951059673118),(1076,569510451012153471174535954496),(1077,846779546229653676),(1078,516151),(1079,1026940026280878283),(1080,8412670175645416308881),(1083,8855301932278463569979),(1084,576527280676700247),(1085,7564079388915934544008),(1086,1080989809012760608),(1087,64684246648837511509065798),(1089,126458199482487),(1090,136354878636151),(1091,819738705199775883),(1092,136353804632183),(1093,136354878374007),(1094,810742502202245148),(1095,4501487472134567878682),(1097,8965991420966902775942),(1098,3947959048583220944927),(1100,118211527385238),(1101,133605428469966),(1102,73450766964290252902662348),(1103,1135019269840666778),(1104,869297543963680892),(1105,102266796662930),(1106,139104596893867),(1107,824242854582894678),(1108,76472675527300427052957836),(1109,1139547611231568050),(1111,851266649557827642),(1113,8412584595705744941216),(1114,125906967773336),(1115,963850593868234838),(1116,56826413324833400558870668),(1119,86322065752122),(1120,6241738779),(1121,1134987379708313724),(1123,1139531664957218976),(1124,139102114128026),(1128,13087752348),(1129,1802435),(1130,16980418780),(1131,1117005969500332110),(1132,963875885588340800),(1133,117659958960158),(1134,869290946961080477),(1136,508942496047554577),(1138,1117010367546597430),(1139,9298028294199628144764),(1141,62128312811537),(1142,563016481593065532),(1143,16980418748),(1144,136353804115998),(1145,136347428249630),(1146,136351656632350),(1147,1117024663345430617),(1149,16309330098),(1150,1139516821147631770),(1151,4612194960923368480800),(1153,14430003350),(1154,62128313196576),(1155,1117025761380720704),(1156,1116998272918937664),(1157,1139547611231699122),(1158,1139547611231748312),(1159,16644055070),(1161,136351656714294),(1162,1085473624679514269),(1163,1139543209829310624),(1164,12483674158),(1165,968374535332282392),(1168,1080990368768385136),(1169,139102315061402),(1171,16107184158),(1172,4722659249284238778385),(1173,968391031765778567),(1176,56221765929553351871422490),(1177,599232499111764944048062873734),(1178,136354877939814),(1179,972895731106586825),(1181,133056343752823),(1182,1035930179346415643),(1183,16644964481),(1184,133603750527158),(1185,864777450520887329),(1187,46548366953119233251475478),(1188,1121529913046376658),(1189,136351657074840),(1192,1135040157205880856),(1194,16241320023),(1195,531473140380385302),(1196,1089941486755831870),(1198,16912400414),(1199,7969930299079226892424),(1200,481918149437308975),(1201,8744666513181148037259),(1203,563014832191160350),(1205,3947882487389488463886),(1207,599232499111764944048062873743),(1208,508942495175229454),(1209,563012082002788382),(1210,563012083009683516),(1211,102266461053066),(1213,6530723898583773839392),(1214,806209208646557718),(1216,47832447205407),(1217,1116994973847191595),(1218,69520835551190734189494319),(1219,4353895506245625200687),(1221,136351656632426),(1222,1135039055412051998),(1223,517970585956311087),(1224,1859791),(1225,8486322008206566809616),(1226,950326047667380249),(1227,1139536064882999490),(1228,9335079437474352136386),(1229,1117027414004408500),(1230,531454995955179545),(1231,1139547611231649980),(1232,74960263297668294092652576),(1234,1035941169831927838),(1235,515036255499018370953050669192),(1236,486447590205251631),(1239,752166013118111794),(1240,616563056342643179739413627014),(1242,98412129607711),(1243,105561304514607),(1247,842270998531358858),(1248,1139544860908855483),(1249,1080959577744744497),(1250,9150548933144977825881),(1251,1080969475564880044),(1254,9150553451042148909206),(1255,972895730905194646),(1256,133605092835482),(1257,7084252354570109820987),(1259,118211594215559),(1260,8412710711340798935190),(1261,50583440990240),(1263,1103501219409182857),(1264,968389382498336903),(1265,4464503913093844484121),(1266,8929174493463661822102),(1267,136352328163480),(1268,14094540954),(1269,1139531665762648237),(1271,1049465171377447046),(1272,936862535705477262),(1273,9187577558973267247304),(1274,623991297203883063285142380576),(1275,8486326530506415587462),(1278,1117019165250478158),(1279,58337054090517623562469515),(1280,74960522106096258303393944),(1281,1035947225669755014),(1282,1094477526070509718),(1284,1094477526070542490),(1285,869297544030929050),(1286,139104060407869),(1287,16912490526),(1288,1139547611231781084),(1290,576509136184401952),(1291,133605160050838),(1292,133605831188693),(1293,133605831123098),(1294,9335174031210079281335),(1295,67624327675936),(1297,136905573990569),(1298,118211594494102),(1299,6715398548333900587023),(1300,126456722931745),(1303,1094498968359362743),(1304,68727597850686),(1305,120960373604556),(1306,139102986346675),(1307,544971293200973856),(1308,1094477526070411414),(1311,1035933479626268736),(1312,639039),(1313,1139547611030102197),(1316,265729972281516054),(1318,1040449725517127830),(1319,1099011914909311159),(1321,43435675607057),(1323,1040450275608019079),(1325,139100771664029),(1326,544992735355478071),(1327,102816552321087),(1328,76472970648196653763477643),(1329,12885770273),(1330,73450656103665879947215002),(1331,136904432951468),(1333,70376932425806),(1334,105561304514638),(1335,68727396507707),(1336,12215238719),(1339,531454995955179542),(1341,102816284008587),(1343,118761685926023),(1346,119305602301984),(1348,15906521293),(1350,76471679376098848704438396),(1351,1117019164310954048),(1352,68725382848541),(1355,1121529913046130869),(1356,133605428011155),(1359,1040450275608486038),(1361,1040449725315375251),(1362,247715023881977881),(1365,1121529911972389045),(1366,869297544030929053),(1367,9298276039463033012434),(1369,544999334170386520),(1372,1035941176207663182),(1373,1139544311555875029),(1374,106114483200145),(1375,115462278439051),(1377,396364601467789343),(1380,869297544366366874),(1381,1040450275608510671),(1382,563014832191529022),(1384,9150512881256066572303),(1385,279240771163602966),(1386,76473745663674070997852354),(1387,576527828351696951),(1388,133605831123122),(1389,644062579161038879),(1390,126456051982442),(1392,1117019163908300858),(1393,73449401720558119835222150),(1395,76473302770657523882410158),(1396,76472675581359017757655214),(1399,1139540462862344379),(1401,1080990366620901488),(1404,70374918848544),(1406,1040449725516931207),(1408,123615100291544634567647238),(1409,4612230989720588820512),(1411,9335169527061367193780),(1413,626472924513747514806054297794),(1417,26297051306314062910111761),(1418,131955220938833),(1419,1117024664419229808),(1420,102816485294234),(1421,220377507796802436481744510990),(1422,819754099772031030),(1423,53199119357155448965939336),(1424,106115422830749),(1426,1085473625619144864),(1427,66526359715872),(1428,968374537145409671),(1429,133605831155925),(1430,1139544861982433421),(1431,1139544862251253964),(1432,626472924366137526820678467778),(1435,76473745632148872733720770),(1436,698105774689484831),(1437,14765211723),(1439,1094478076094881962),(1442,50583440990237),(1443,9335169527061367455961),(1444,100059920646177),(1445,12483272827),(1446,131953878589552),(1448,1094478076094660755),(1449,7637771781922016583734),(1451,73450582312183234219262006),(1452,1040449725516685447),(1454,1139514620849135674),(1455,118761685434439),(1456,74962256181087484129280032),(1457,1121529913046163637),(1458,73450582442805770187129014),(1460,1103448436743397464),(1462,1139544862318100653),(1463,12886081569),(1464,1139516821147566234),(1465,8892393620597372199057),(1467,1135043461982617789),(1468,103366643826845),(1469,1089975025887764626),(1474,68724845707293),(1475,1026942224498704541),(1477,62128581632032),(1478,8929061901822569136274),(1479,139104597278893),(1480,1121523315238314134),(1482,9187505488733838868674),(1485,927843788289327131),(1486,9298280542513911234761),(1487,544755278406032920444406988938),(1488,106114416058422),(1489,576496490458120222),(1491,1080966175620202523),(1493,76473745663674068514472104),(1494,508942495712141344),(1495,133605092581515),(1496,1026931779137937562),(1497,76473708738656327737770163),(1498,134156727894231),(1499,927847080649941007),(1500,1139516821147631786),(1504,564559297937638673671957897362),(1505,98967590600734),(1506,837768498281513018),(1507,819754099772031039),(1508,819743103312715800),(1511,990907380434223279),(1512,810742502202212376),(1514,98967590600810),(1515,131955220422686),(1516,864790096045736000),(1519,824256600088977543),(1520,1135043461848514738),(1522,12550840490),(1528,96218677321870),(1531,119304595562528),(1534,9187573047676051800214),(1535,1080966725309087856),(1537,73450730012249808406995078),(1538,115462546604170),(1540,4612235521361185693788),(1542,1974499),(1543,1080963977804906559),(1545,1139547611231781052),(1546,7600878270131204579382),(1547,8486321992267675230262),(1548,6494042137350181625991),(1549,1139544862250991788),(1550,1139543762806513837),(1551,1139513522210095274),(1552,7969961829223346929810),(1555,1022384192871030826),(1556,788223404620783751),(1557,788210208870621214),(1559,120959836332171),(1561,70376663900219),(1562,120960373448861),(1563,1116994973847265323),(1564,846779546028318867),(1565,1974335),(1567,16913465473),(1569,9150404799260976144438),(1570,9335137996364538454189),(1571,74959009283906837427200087),(1572,136349643120727),(1573,136353804386393),(1574,136349643120670),(1575,134704335896755),(1576,963883580156223566),(1578,1026919682631098536),(1580,927847086824210465),(1582,103366643605651),(1584,783720353943920781),(1585,138552290582606),(1586,1121502421631434782),(1587,136902151077918),(1588,698092029250625550),(1589,4353895520541424082966),(1592,927840490828922958),(1593,9664208929),(1594,1080977172481056822),(1595,4722659249834464370713),(1596,1135009369000632363),(1597,927841582420713487),(1598,76472122120488911333630093),(1599,119311374590104),(1601,292760367212609550),(1602,7158178969948368552070),(1603,62126769430560),(1605,576523981403512894),(1606,576523981403381822),(1609,138548935098401),(1610,9298276039463032750258),(1611,73146875099735434166681735),(1612,8486430115490425069607),(1613,1117024656970113136),(1614,4612231017210392829981),(1615,6641625096038660710431),(1617,9298194954321929101383),(1618,8855473083357954695207),(1621,1116991675178483832),(1622,2914864812663677116442),(1624,1139547611030003891),(1628,66528373276760),(1630,355810211233259542),(1631,76171477310752275358351477),(1632,626472622282310604104041676952),(1634,124806650757288),(1635,8412557571359201657000),(1637,1139543211641249949),(1638,463918595676708878),(1640,1094478076094898346),(1643,100067302817846),(1645,102266795712559),(1647,133605160050823),(1648,563012081130143773),(1651,6457018031068129869854),(1652,837769589873303595),(1654,1139544311555612853),(1658,136355683680375),(1659,1035926881885814886),(1660,9150620988537844391975),(1661,1094500068206264470),(1662,133605092892873),(1663,355825057190371342),(1666,1139544311555645621),(1667,35667112099758000954531865),(1673,516143),(1675,9150548929847785488503),(1676,70376932425790),(1677,4501275802401721540637),(1678,16711983320),(1679,869298093920878737),(1680,138555110088899),(1681,265742616665235481),(1684,869298093786661009),(1685,97318457401482),(1690,15053106169082238533698),(1691,70377133752379),(1693,111608014168078),(1695,1085497266528452713),(1697,68723839295520),(1700,16376553667),(1701,70376932425787),(1702,698125016478736434),(1706,792729753094307879),(1708,126456051982423),(1709,355814609212612625),(1710,121503618818080),(1711,8855256858896579870752),(1712,7600923311625103474720),(1713,79173226815504),(1715,508942496181911584),(1716,138548129783824),(1717,626470506071704371203474423965),(1718,8892357563211104788625),(1719,15369650290),(1723,1139543211641364653),(1724,950324398400258070),(1726,963883582169399346),(1728,1035945574254034994),(1729,819738700904022040),(1731,111605799575566),(1732,2287607951916737413137),(1733,576496489652813855),(1734,35737349390367),(1735,846779545893945483),(1736,76472675437228434505547921),(1740,580990743364321294),(1741,8707655931444491026493),(1742,1135039059975954544),(1743,7859033637662647066764),(1744,927827845304074318),(1745,9150454359204419666040),(1746,62870046285209169762017416),(1748,76473745659151227903459498),(1750,138554572234864),(1753,1094478076094881946),(1755,851283145185796126),(1756,1080977168656080974),(1757,126458199982199),(1758,66496823744058005491163275),(1760,4722659249833994739744),(1761,136354877857822),(1762,139104060145821),(1763,1080962878159519856),(1765,515043810768819082324989821067),(1766,2914878323462559227926),(1768,65425304322080),(1770,133053121749022),(1771,126456051982451),(1772,837755296490463263),(1776,9297996744808886403130),(1779,869262905857409130),(1780,113262180917326),(1781,4464643547224429158422),(1783,136351925100664),(1784,12483256350),(1785,927843781712404495),(1786,7158178974346951868550),(1787,1139544862251032757),(1788,869298093987930257),(1789,15503065118),(1790,16912957563),(1791,16913399937),(1792,102266796204086),(1793,1080966172666880043),(1794,16912441374),(1795,126451824091242),(1796,15502655534),(1800,9335147007960497430700),(1802,869297544030847121),(1803,105563317084191),(1804,10201079841),(1805,1117024661198004336),(1806,1035927980054863896),(1808,85772107784223),(1809,10470228001),(1815,360331405596942367),(1816,16173744174),(1817,126456320450662),(1823,1117012018358452376),(1825,1135020366264770638),(1829,10201727009),(1830,1135033564296872055),(1831,1035911484024758359),(1832,1135039061318017102),(1834,1117024663345487984),(1836,9298276039463033053394),(1842,1080990362393010288),(1844,1089997567486255182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6637986010db5 0xe5e3e2842d0f71 0x1b3a0cec19d1bf9 0xd321e9c6b90c02) (w 0xb7416888a31532 0x154401d8a350212 0x67446a8025133e 0xa945d5419d9bfa)) (q (w 0x2b0c60a85f0854b 0x121c4d28489090e 0x121e2a4854087ab 0x1424286842b1a69) (w 0x129c66f82788c27 0x9545e146198942 0xcf40bb4623849e 0x347c29741778666))) (q (q (w 0x16da0bbc16102ee 0x1c6c2d982e10bca 0xb3c3988c1b0e5a 0x46c19e857f0b06) (w 0x1bdc0d6817704ca 0x259a0bbc1ad02ee 0x23d42bf873106e2 0x16de39b82e1059e)) (q (w 0x16da312c2330611 0x7c500417782ee 0x14bc1988e228b6f 0x22425585108c63) (w 0xddc29744ab8e4e 0x14ba318c63102c2 0x3462318c63104b2 0xcbc5e14633804a)))) (q (q (q (w 0x96416d8377065a 0x18de0b086310236 0x2b320bbc1770c61 0xdc413e82831baa) (w 0x1cbc39b873116f2 0x15fc31b81771b6e 0x15fc673857684fb 0x7e403882231872)) (q (w 0xf7413e86231786 0x18dc0bb8db702c2 0x9f606d88b88447 0x6cc60d82a3024d) (w 0x2c7a2bbcdb70afe 0x30e433e80950072 0xf742bb86231786 0x5dc31b8db70446))) (q (q (w 0x1b4a0bbc1610c62 0xf7639a82238956 0xbce13282f31a31 0x48a255c5010e59) (w 0x88c39642a7854e 0x15de2de8a228a03 0x188e38183130f71 0x18c600f83471401)) (q (w 0x221231bc5771755 0x300a322c32b1806 0x165c5ce4649800a 0xc2414182aa8c9b) (w 0xa0c01d4307860e 0x51c053464f804a 0xa9232cc4390c16 0xa964cf85771a3a))))) (q (q (q (q (w 0x199e22c84b90935 0xd32306c6410c19 0x33b42a8899f143a 0x1a0e60b8794869b) (w 0x217a344c3110dfd 0x1544152469f88a2 0x1ad61968db2854b 0x1f22196c32d167d)) (q (w 0x1f0235fc2650162 0x1b2e2f186c18b02 0x1b4600f87bb003e 0x18ca371c01f0a5d) (w 0x1b44132840b1482 0x1dec68c46e5803e 0x9942058a410066 0x1b4636886e5003e))) (q (q (w 0x29aa372c4a7164d 0x7c53646ef8816 0x362a387c0250dfb 0x34ac4d347138482) (w 0x160449d870e8e2f 0x2dba387c40b0066 0x20c398472b803e 0x27d43d547338d92)) (q (w 0x9e449085e30e8b 0x67420586fc8ebb 0x1464b46fd8e1e 0x9e41698e4e8ec3) (w 0x14342c084a10df2 0x15f4432801f04ca 0x1bc37c476f8b02 0x994432876f0e1e)))) (q (q (q (w 0x1be2c0857d003e 0x27823b7c40b0065 0x1dbc13c810308c2 0x1be03785e30ffe) (w 0x34640ce80330049 0x9942058a4100de 0x21c44f8406f803e 0x1bbc3ff8811172a)) (q (w 0x40c1d8892b004a 0x7c13280090df2 0x1bbe03780970b02 0x1604377893b0df9) (w 0x1bf464389208ddf 0x366a37ec5810afa 0xfe41b7836b046e 0x2e5443880750812))) (q (q (w 0xcc103887d000e 0x1bf437c81031256 0x290416382d10dde 0x99400480030816) (w 0x1bc112857d003e 0x16142058a4103ae 0x10e420486ba80df 0x99428683e1084e)) (q (w 0x2e54250857d0f8a 0x2400f87bf0df2 0x1b8a037c06f0da2 0x2ba037c06f05a6) (w 0x21c4070812308f2 0x2c7c0388217016a 0x1d4167800680eb 0xe408d810f058a)))))) (q (q (q (q (q (w 0x240b0872b012e 0x2d3203ac0fb003e 0x1be44e24097990e 0xec143806f0942) (w 0x15243178541004a 0xa1c5a6806f1bde 0x2be2be80250076 0xa1c05785811c65)) (q (w 0x25a057c0250076 0x75c00f877b00ea 0x9401d82870b0a 0x15f4057840b1482) (w 0x25e08189e080eb 0x3da057c76f0049 0x67403a8def0b02 0x19046f34075815e))) (q (q (w 0x29fa057c2650c8e 0x1c5439842c59cb2 0x2ed413a830887f3 0x102623084d50ad2) (w 0x11e62f281690e59 0x150623086ab16c9 0x15a42d880cf0c91 0x179c03d84610d56)) (q (w 0xab417585e10002 0x1b8e2be857b0da3 0xe5425b84590739 0x1bf649b839c8ddf) (w 0x2e1c38484790ac9 0x2b541f0882d1062 0x150425084bb172a 0x204444582eb0da2)))) (q (q (q (w 0xab42f3807b0fb6 0x62f285e10002 0x230c34288ff0e85 0x15062c1800088f3) (w 0x2e541cf82cb092d 0x1b4666d89188597 0x57c56980810259 0x1644e8408186a6)) (q (w 0x1aac2c786a100ba 0x1c5641e8639107a 0x93c36681711acd 0x8d45f882370212) (w 0xa4c39a87c91042 0x5c41b6472b853a 0xdb614987350f92 0x1664310811f0e51))) (q (q (w 0xe7c1b686cd0072 0x84c4f3859b0cce 0x25dc1028211042a 0x9bc2bf88390e56) (w 0x7440818b29140a 0x7c41087eb0006 0x7c1328420823f 0x81438a811e840b)) (q (w 0x21b43cc411f8b2e 0x28e0518293003e 0x55e19881570561 0x2b22102c4a70ac9) (w 0x19543304211827a 0x31a46c384da86db 0x9410680a28843 0xfec1fa80b68147))))) (q (q (q (q (w 0x120c20a420d87ce 0x12ca20ac905085a 0x99463b40e381c6 0x160c3b4459986ce) (w 0x5ac6c44655803e 0x1d0a0b5c0490d76 0x198600f81030202 0x225235dc01f1981)) (q (w 0x274405147158486 0x1cae18c8d188e53 0x1caa3b4c4ef1151 0x2272395c6f30c82) (w 0x1dbe27684e9172a 0x1bb231ac6350145 0x191c32586f1015a 0xaa41318c9e8c8f))) (q (q (w 0xd1c1bb861f0ee7 0xdda3bac16109de 0x1b4c3b9c1610ee6 0x30823bcce190dba) (w 0x173422c847b1532 0xcfc5e882dd16ee 0x1dd400f87790686 0x116670c86dd0da6)) (q (w 0x9d419f82dd17a1 0x1b4c22c87730686 0x228a13ace190dba 0x27642d680cf0506) (w 0x116600f86e708c2 0x254436c838f0de1 0x1bcc3208bc908b2 0xa5a1c7c4ed003e)))) (q (q (q (w 0x176c0b086f31792 0x1dd44a8801f0db2 0x1caa14bce190dba 0xe3c14b8461186a) (w 0x2f2436c86f10bb6 0x9d43698775003e 0xb5c70c86dd02c2 0xdda13ace190dba)) (q (w 0x28040b082dd193e 0x584369801f04ea 0x346213ace190dba 0x1bc42ed81611792) (w 0xcfc1a18bd105ba 0xcc418c801f0db2 0x1dd4379864104ea 0x392c70c86dd0da6))) (q (q (w 0x191c37942759c46 0x2c4c35b42978c82 0x35f404a83dd133a 0x224c0448d831b02) (w 0xc14092805904de 0x58403d82330c4a 0x2562c18dbb0b0a 0xd42bc83930769)) (q (w 0x35415981a715de 0x341408e83330602 0x310c22f84fe8467 0x1ec6c18d81133a) (w 0x1e2a159c0891b76 0xacc4c086b7010a 0xace00f816100f6 0xacc39a85010e49))))))) (q (q (q (q (q (q (w 0x224c01a83b50bf2 0x28411988fd04de 0x1824450801f06ee 0x7ac0f28c1b0b7a) (w 0x7fc1998d05023a 0x16f40f28095046a 0x18244508c1b023a 0x15fc2c2833306ee)) (q (w 0x7c2c186a91a0a 0x267c2658220812b 0x132c2d389c083cb 0x2bbc2b98a3283d7) (w 0x185427580788467 0x7ac2d481410466 0x7944a5867f0316 0x2540fc8a0b060a))) (q (q (w 0x182400f85850d52 0x1c8a03cc33306ee 0x6b453281250e02 0x25600f878902c2) (w 0x35243ed8b690fc5 0x228462385830afe 0x4c11087eb012a 0xe1c0048385001e)) (q (w 0x7c03d837700f2 0x1e619988ef0c12 0x94c1268e110239 0x1e6199807904b6) (w 0x7c1ba857f0e09 0x1ab204ac0790666 0x7c03c809503f2 0x256325879680f3)))) (q (q (q (w 0x1ec4aa8d19056a 0x29c447e826f004a 0x307400f808900f2 0x6cc10a8b0705be) (w 0x79600f83330d5a 0x8ce04a8701124d 0x2b4c2854253803e 0x1ec538808904a6)) (q (w 0xaac0b08079183a 0xb7c57784dd11de 0xccc0d98215160e 0x7c35681e5024a) (w 0x2b4c3ad86d284a7 0x7c03d80890466 0x494129840b1482 0xaac0b08c1d03ca))) (q (q (w 0xb7c57784dd11de 0x1ab40d98215160e 0x252a0f2c333003e 0x85600f88a50b7a) (w 0x7c1bb853f1401 0x1b32129c1b30666 0x21e412dc73502e6 0x24fc30e85b300be)) (q (w 0xb7c10d81251112 0xddc59283071c2a 0x79419988ef00f6 0x27c03d405f803e) (w 0x27e00f82df1112 0x2db426e893f1099 0x1ec04f85b31382 0x17c0b0801f0666))))) (q (q (q (q (w 0x3d46c4409f85be 0x27c3cd87350d9a 0x29c40eb807b05be 0x63c0b08079003e) (w 0x2a142fd405f80be 0x137447784e70782 0x16f435582331a92 0x2b44cf81eb0442)) (q (w 0x4940d681b305ce 0xc1412981611416 0xccc0f2805f042a 0x47202fc01f00f6) (w 0x27e02f82d705ba 0x1c6c39a85a10e59 0x14ac50041e58da6 0x27c03c8333003e))) (q (q (w 0x13742ce8aee83d7 0xccc60d86b30a12 0x24fc0f581611896 0x7942aa809f00be) (w 0x7ac0b083330112 0x1ec04f807903ae 0x3c43cb41e5803e 0x241460742158dda)) (q (w 0x1e400f81e51482 0x7ac0b0809f1896 0x86e00f808883cb 0x1fea119c57d03c9) (w 0x75c1198c9913c6 0x1ec04f81e51876 0x75a119c079003e 0x22241198c6b0956)))) (q (q (q (w 0x7ac0f28c3b02c2 0x7c03d809f1896 0x1b820f5c21b00f2 0x86c4448c6b0afa) (w 0x312c0f281eb0dd2 0x7ae00f807b013e 0x1e4c635857d0f15 0x312c0f2821b03d6)) (q (w 0x7c04f888900f6 0x79600f878b0b02 0x22438d8e211979 0x7c3b281e50eda) (w 0x25f443541e580f2 0x22400f8a710666 0x1e404f888903ca 0x17c37b805f003e))) (q (q (w 0x2b43258e0280bf 0x2ba03cc919186e 0x190463c409f8c96 0x1e6112826500f2) (w 0x1d8a057c97d0609 0x2b416e82d70c82 0x4720f2c265164a 0xccc1bb8be503d2)) (q (w 0x99459281e5187e 0xddc283840c83cb 0x37fc49f83330492 0x99400f807903ca) (w 0x10ec48641e583e2 0x35242018b950cf2 0x10342de8c13133e 0x17c5b8824911de)))))) (q (q (q (q (q (w 0x7c6ff893f0666 0x1e40f881eb84ca 0x8ce320882c8437 0x18b43148373015d) (w 0x7940f8807904ca 0x244c320858c815f 0x1bca0f2c265003e 0x190461f826505be)) (q (w 0x15ec4c3893484a7 0x2ee4056826f0557 0x3b4316862904a6 0x7c410d81e5015e) (w 0x243c03cc07904ca 0x2bc0568a0e815f 0x1e613280790436 0x1e72057c29704c9))) (q (q (w 0x796132801f0c82 0xaaa0f8c2371b31 0x7c489862d0c52 0x99413780ad04ca) (w 0x35c61382208437 0x158c0c281eb1146 0x27c14e86271826 0x99449f82dd003e)) (q (w 0x22942fb849a813f 0x17c6d4811d18ba 0x27c1478291095e 0x7c10d893f05ba) (w 0x27e132829d00f2 0x283c0f286291339 0x99461f82df015e 0x8ba04fc26f013e)))) (q (q (q (w 0x15f463141858afa 0x94a117ca0f011e 0x15ec119850501da 0x86c50781e504de) (w 0x35c53382208437 0xccc1a2885d051e 0x99400f893f1bfe 0x27e04f821b053e)) (q (w 0x8cc0e1822f0459 0x1e431681e50af6 0x86e5f080a283cb 0x21aa117c5b10145) (w 0x23c48742338666 0x24d40e1862d045a 0x61400f89130af6 0x9940f280ad00f2))) (q (q (w 0x1e603c81f0830b 0x249a0f2c12511f9 0x61404a816107ae 0xddc0578265003e) (w 0x9940c2893f05be 0x94e32587ae83e3 0x7c2147c64b0e19 0x6146ff407980f2)) (q (w 0xa5e3258dc683e3 0xd041a2818505ba 0x1e6132807903e2 0x24fa0f8c185127d) (w 0x1cca03cc18500f2 0x98c14b429d8c96 0x371a131c26504ba 0x37fc132834505ba))))) (q (q (q (q (w 0x1ebc0f283628557 0x63c057898f01da 0x28c155837702c2 0x160435588271216) (w 0xa74131864b0fee 0x1e404f8927011e 0x37fc521801f012a 0x1e6132818503e2)) (q (w 0x24fa04fc8ab0145 0x18b403c81d70afe 0x2bc6918252830b 0x614056809505be) (w 0x7aa0f2c265003e 0x18b403c81d703f2 0x154421e80a283d7 0x94c0f2828f09de))) (q (q (w 0xb7c05780ed03d6 0x7c04a8a43052e 0x9940c280ad05ba 0x9940c280ad124e) (w 0x18b403c8e30812b 0x346403cc0951bfe 0x1a840808644812b 0xcac44282871652)) (q (w 0x16140a085831116 0x160c2ae888a815f 0x89c3b840af815e 0x2aba0c2c6a9176a) (w 0x2445f841e59af2 0x1f2465588e10d9a 0x286c0f28b710676 0x61440580f50746)))) (q (q (q (w 0x161441580af0ff6 0x28243cd8b19061a 0x20e43548309061e 0x152048c7350afe) (w 0x6160e58cab0676 0x218c07a8cfb1015 0x61411a807f0052 0x28243cd8b191042)) (q (w 0x2bc04a897b0612 0x1e6c4368735061e 0x61603c8a090612 0xce43668c291955) (w 0x1f240c2863d02e2 0x5c639a83091632 0x30a458a825b1709 0x368c38888410afe))) (q (q (w 0x16140b883310666 0xc3404888930612 0x2bc31940918fd6 0x2dec03c801f0526) (w 0x5c618480050122 0x9403c80af1a31 0xa143cd886d0122 0x1a320b8c1710d42)) (q (w 0x18cc04881710d4a 0xc3403c8091015e 0xec44980248123 0x28a057c00b000a) (w 0x17fc37941718c92 0x17fc3fa41858dd6 0x79665e81cb8ffa 0x328c0f5c5ff1049)))))))) (q (q (q (q (q (q (q (w 0x388a0f8c1cb0746 0x94e0b08e1711ba 0xfe2131c0151785 0x1cdc358871d0302) (w 0x2e120c0c6d30e3e 0xd74412426582d2 0x26644168abf0f56 0xf941ca881108ae)) (q (w 0x2cc441542858fb6 0x5a441680b1132e 0x1094213872d04ca 0xe6414288030772) (w 0xc40887db072a 0x75c2be83e50126 0x2b4a058c0790b0a 0x1cb440180ab0be2))) (q (q (w 0x24344ac426580f2 0x5a4401860704ca 0x992142c0790e5a 0xa143d5863b121a) (w 0x5a43f983e50006 0x5043d542658e5a 0x1c24416889f06ba 0x16140eb857d04ca)) (q (w 0xe4c50189ef104a 0x21c421280030772 0x1f6c40887090162 0x2c63f9809307ca) (w 0x1b3a132c0790fa1 0x1e42dd4285959a 0x1c8c04787ce851f 0xa7623080a2852f)))) (q (q (q (w 0x28a13fc27f0145 0x16ac05142838506 0xace2d680a28557 0x28a173c5af0145) (w 0x165c28c43199126 0xd762d280a28683 0xda21b7c07906dd 0x165c148436980f2)) (q (w 0xdce03c850c8523 0x28a1bac0790a11 0x170c051438f8b7a 0xf0622e80a2876b) (w 0x28a1ebc59708d1 0x169c05143dd88ce 0x100e03c860e87f3 0x1842206c07915f1))) (q (q (w 0xa1c051443b80f2 0x10f62df80a2850f 0x28a145c28b0145 0x1e41b542898512) (w 0x11662cb890686d7 0x266a22ec5970a2d 0x28bc051445f8b2e 0x119e50d80a288c3)) (q (w 0x2852234caaf0145 0x284405144ab80f2 0x140650280a2895f 0x28a282c07915ad) (w 0x2aec05145079556 0x142e03c8d4a8a13 0x28a286ca190145 0x77c051451795b2))))) (q (q (q (q (w 0x146642180a283bf 0x28a295cad50145 0x165c5a3453f8b72 0x157603c86bc8aab) (w 0x28a2bccb2b0145 0x1d9c051458d8e72 0x168654c80a28b3b 0x24ca2d2c68b0145)) (q (w 0x19ac05145a78b2e 0x16ae2cb8b8c8b53 0x28a2d6ca1d0145 0x1e449445af96c6) (w 0x16e62cb896e8b63 0x28a2ddcb570145 0x1e464545bd97fa 0x170e5a880a28b7f))) (q (q (w 0x28a2e6c90b0145 0x1e464645f1992a 0x183e03c8c328bf3 0x28a308ccdf0145) (w 0xd7c0514615976a 0x18962cb867a86bf 0x28a313c597197d 0x33440514629949e)) (q (w 0x18ce60980a28c5b 0x28a31dcd210145 0x2ebc05145698ad2 0x190667e80a28c7b) (w 0x28a322ccfb0145 0xf1c05146479a0a 0x19264cf80a2878f 0x34da325ca970145)))) (q (q (q (w 0x1e45d1466b80f2 0x13de03c84f68cf3 0x370233dc07916c1 0x165c49d467f80f2) (w 0x194603c86508d17 0x39a2195c5970655 0x165c60e468d8b2e 0x11fe2cb847e8d43)) (q (w 0x28a055c0790155 0xa54051458f8b1e 0x1b603c806c852b 0x1b5a352c59713c9) (w 0xe9405146ad8b2e 0x35606a80a2874b 0x28a35ec59719e9 0x20c405146d79136))) (q (q (w 0x1bc644e80a28dcf 0x145237bc9410145 0x2b8c05145158b2e 0x7062cb81c08e57) (w 0x20fa39cca090145 0x1e41ab475b8b2e 0x88611080a286af 0x28a3b3cd490145)) (q (w 0x1e42da476d921a 0x22e04580a28b6b 0x21322acc0790ab1 0x1e44a3477180f2) (w 0x2f62cb80bc8ee7 0x7ba019c0330145 0x28e405141ef80f2 0x30606080a28eeb)))))) (q (q (q (q (q (w 0x28a012c5970049 0xac051459f8b3e 0x1de647d80a28057 0x17423bec9490145) (w 0x154405145d18b2e 0x18de31b80a28aa3 0x28a022c0450145 0x126405145c58b8a)) (q (w 0xc1e18380a28933 0x28a179c59705e5 0x1e430945778aee 0x186630c80a28c27) (w 0x1c4a20ec41d0145 0x1ad4051407980f2 0xcb619680a28d6b 0x28a165c2cb0145))) (q (q (w 0x165c3b0411f823e 0xb2616480a28e27 0x28a152c2a50145 0x199c0514761942e) (w 0xb1616280a28ccf 0x28a1a6c34d0145 0x102405146ef8dde 0x18e631c80a28813)) (q (w 0x1c123b7c76f0145 0x66c05145978b2e 0x66e43b87ae8147 0x252382c5e30129) (w 0xd54024478d8bba 0xc221aac0950093 0x2522e1c5c3190a 0x16cc21d4799804a)))) (q (q (q (w 0x1efe2f080948f4f 0x323e3c29d1809 0x2523e8c255049e 0x15b42e547e58d7a) (w 0x172e0db86210c3e 0x1a343f3ca410129 0x1fb626e83748fd3 0x1cba3f7c9050f15)) (q (w 0xdd23fcc70b02d2 0x28c43ce47ff82f2 0x12fc3ff86d89007 0x202625083748fff) (w 0x1bec25084dd0ffd 0x202e25087ec8fff 0x1b643c28a8d0d6d 0x5840bc817f02fa))) (q (q (w 0x1e6c40186091016 0x202a3ffc6fb0ffe 0x1ffc52f880b82c2 0x202e4058148903b) (w 0x1892413c05f0525 0x1896149833305ba 0xd4c3c1880b04ce 0x209c104480b8a5a)) (q (w 0x209e1a987830413 0xb342d98ab30415 0x209c40e8a7103aa 0xd4c3c1880b0f36) (w 0x1e3410541d58942 0x200c4e0845f0c9e 0x82e3cd81d50ffe 0x1284166c90519ad))))) (q (q (q (q (w 0x1e14012857488bf 0x7543cd86bd0416 0x12fc711845e8417 0x15fc3cb420b8416) (w 0x2b9c577420b8416 0xa44574445f8666 0x1e245ca82671096 0x16046eb48038f22)) (q (w 0x111c18e878b1017 0x702223c56d0f2e 0x2520e7c3b3039e 0x17cc0e7856d9bae) (w 0xcec58e84470c36 0x1cf422f87851006 0x1284425881f0522 0x2e54012826703ae))) (q (q (w 0x1ffc0e7c7910f12 0x1b640bc81d50416 0x5e42c486fb097e 0x1bec25084bf0db2) (w 0x7560ea87988417 0xa3a105c20b0d7a 0xe4c71f42678d7a 0x82c14787828523)) (q (w 0x12842c087ee888f 0x111c37d81791bae 0x111c6eb857b0f2e 0x111e2718c9c82f3) (w 0x5e436c84bf04cd 0x7520bcc20b0f06 0x5e60bc807b0bbe 0x7560928ad30e35)))) (q (q (q (w 0x1e6a104c2090a6d 0x5243f2420b9462 0xfd45194149804a 0x2e82133c6e7053a) (w 0x1b6435b83f5957a 0x5bc0b987850df6 0x117e38d8b4902d2 0x14de37d81690e35)) (q (w 0x17ce35b81730e35 0x1e121a7c217069d 0x17cc29b8b4907ea 0x14de4ca807a87eb) (w 0x634183c331060d 0xe3c2bd888a831b 0x179c03d85e10c2a 0x1cd22f9cc0d055a))) (q (q (w 0x1dc436687c900f2 0x97c12881650532 0x13bc26e82ad04c2 0x1b345688ccc84a3) (w 0x4a42ca425f8ff6 0x20ac3fd825f088a 0x15f4156807b0efe 0x4a62b7857b0afe)) (q (w 0x15bc1a2820f0c39 0x97e156807b0be6 0x74c2138d3f0a61 0x70c26e85f30746) (w 0x15bc2bf82ad0532 0x129c62c837483a7 0x1c245a287c08a63 0x97c253853103a6))))))) (q (q (q (q (q (q (w 0x9442be857b0252 0x13bc26e82ad00f6 0x2612094c1b5132e 0x8dc130816506de) (w 0x15f42bf80490532 0x19042bd8c450b2a 0xab44cb8129078e 0x126277856f036a)) (q (w 0x245c391811b06c5 0x39c2638117024a 0x6d44ec87190e52 0x13ac277856f03be) (w 0x1241c18385071a 0xb9c19d885c822f 0x4c1c2838716da 0x1fac08b807b041e))) (q (q (w 0x1262f982ad0092 0x45e2b480d509a9 0x17cc03d803706a9 0x45c359829d055a) (w 0x35dc5c78345181a 0x15bc0248621055a 0x154c58585948093 0x13ac3b38217166e)) (q (w 0x1242a8838f0c66 0xd52024c56f036a 0x45e2f980490d42 0x45a094c44516e5) (w 0x252024c049004a 0x10c2204117833a 0x85c0d6811902b2 0x5662a981288233)))) (q (q (q (w 0x6d40ac84f11995 0x12841b941658ade 0x74e2f78b6e835b 0x77e004800f02b5) (w 0x32107c0130abd 0x1a5a128c2d505b6 0xb6c5e1425f82d2 0x4c12f872284c3)) (q (w 0x99214cc009001e 0x117c3f642e78c0a 0x354067864486ab 0x32e206ac5a50c6a) (w 0x12845ca879b1116 0x1e4430a85b30f12 0xd8e14e89e90d56 0x1e5c35b8d6d016d))) (q (q (w 0xe363c8842d085e 0x17402b845f081a 0x167439e83c90f16 0x19041b186110a32) (w 0x1ca44f4839f09ba 0xa743c4846709aa 0x35431a828b0b52 0x2b4a1b1c7910d56)) (q (w 0x8841488bcf14e2 0x1e2428c80e708be 0x16ec07e871b024a 0x1e4406a84d50282) (w 0x1bec2c4829d093e 0x128414e845f186a 0xf1e3c880d50a32 0x27a45ca86f106c5))))) (q (q (q (q (w 0xd8e3c8829d0f12 0x5042dd88090c21 0x13743c880d508be 0xd5625083548883) (w 0x18f420444458c22 0xa2c1b184450e7a 0x14343c880d50c6a 0xe3425543638882)) (q (w 0x21bc1cf878b07f6 0xec401384a10af2 0x16ec31c8611075a 0x1b9c26a83c70282) (w 0x18d42d480d506c6 0xa743c8878908be 0xe3622f8ad286c7 0x39c1c6858314e1))) (q (q (w 0xd8c35583b3093e 0xa7438d84d5024a 0xf8429e83b6871b 0xacc1e2847b073e) (w 0x334069849f0ec2 0x1354030838d0e7a 0xa743c887890dce 0x10ea066c35506c6)) (q (w 0x14f4355435589ba 0x3361b180cd0a32 0x17f43c685810f25 0x15f43cb43638f3a) (w 0x1af45ca807a871b 0x2543c887890bbe 0x13bc05e8554876f 0x1e443c48b950a5a)))) (q (q (q (w 0xd4c3c181791876 0x941db8209076e 0x177c6898094817b 0xd4e3b2802500f6) (w 0xede368880b0f31 0x1e2c22f857b1abd 0x12843cc8dd7076e 0x6240a443b78da2)) (q (w 0x52605e829102f2 0x73a1e2c45f1209 0x13cc1db835308be 0x290405e879d02f2) (w 0x35ac3cb84a1078a 0x1e741db8399067a 0x2f41c9878902f2 0x52435b41cf8f22))) (q (q (w 0x1e5c0e783730872 0x1e741db833d1ad6 0x1e443c4845f0942 0x2f41cc839302f2) (w 0x1d94689820a8293 0xd8c3f741798292 0x117c0e7c1490c12 0x95c341420b8942)) (q (w 0x31c3c943538416 0x5e42f4879504ae 0x1a44338869b06a6 0xe343c5842b0716) (w 0x137c3c783730416 0x9422f84a106ea 0x1e1c05e83e90292 0x2f412b8dd6817b)))))) (q (q (q (q (q (w 0x29c422f84a1039e 0x15fc1668796817b 0x2f605e84a108be 0x31e3c5842d04ad) (w 0x239422f8d5f0f15 0xc8c4e987ca8293 0x73e00f8bc682f3 0x1c1a105c5831021)) (q (w 0x2d7425084dd168a 0x1494319876d095e 0x6d40d88bd90a4e 0x208c30381b7004a) (w 0x28da12bc8150bfe 0xc3c5ae870702fe 0x17fc41186070526 0x95c5ec8821102a))) (q (q (w 0x23bc0d881b5036e 0x5fe40a85ff1046 0x95e3b185ff1029 0x15ec0eb898719ed) (w 0x1e4433b85e70afe 0x1de4314861504de 0x14a40d88523036e 0x2052166c293036a)) (q (w 0x15ec67b82930b7e 0x6dc0da81b1059a 0xd4e0bf8546859b 0x6dc3bc82f91add) (w 0xc54351877886c7 0x6d40db81b117b2 0xa4c1b48bd88717 0xc540db81b1036a)))) (q (q (q (w 0x6d40db81b117b2 0xe2c3d443698f52 0x25ac04681308717 0x6fc334865b028a) (w 0xf6402881a5113e 0x15840618273024a 0xe2c2898961111e 0x1fc40fa83690472)) (q (w 0x15ec2be881519ee 0x1ea418a857f03ae 0x146c1cd8763059a 0x6c45ec87d50e9a) (w 0x5fc14981b5036e 0x23bc0e688d480a3 0x144061c1b5036e 0xb343d4405185d6))) (q (q (w 0x40c389405180a2 0x347425f88b48263 0x5fe2ee820a828b 0x178c0d2c6151001) (w 0x6c4294852319ee 0xd4c0bf81b5036e 0x20040a28820837f 0x5163c885e70bb6)) (q (w 0x23fa0dfc583037d 0x1d8c0df81d7021e 0x6c45ec87a90186 0x206414981b5036e) (w 0x321c5ec40c380a2 0x20640da81b70362 0xa4c0eb810f00a2 0x5fc314814480a3))))) (q (q (q (q (w 0x30c294852300a2 0xa3c1b1405186a6 0x14400f811d0f52 0x30e0d881b7036a) (w 0x47406185e106c5 0x1e440da81b1036e 0x6c412b8051003e 0x30e04a81b7036a)) (q (w 0x6d40d881cf00a1 0x179c0d2410f836e 0x1e4429485230bc2 0x30a028c051003e) (w 0xdda028c051021e 0x24c0ad40c38662 0x102c3f3410f96de 0x51610e811d80ea))) (q (q (w 0x5fe20588530065 0x115c0a2c5810289 0x1aac15e85cc834b 0xf9433e41b18156) (w 0x51406884910df2 0xcc0d88180836b 0x17742a34181803e 0x1d42c0872d0302)) (q (w 0x1be400f857d01fe 0x60620581450922 0x6c604988710849 0x19f40d281b50302) (w 0x51424886f9092a 0x51602880d1070a 0x10fc23b89f30155 0x15f4212858110e2)))) (q (q (q (w 0x60602886f9070a 0x24c3a1874b0da9 0x102c520818100fe 0x1be400f80d101ce) (w 0xdba0c0c0ff0922 0x3fc2058a410266 0x1b72099c01f108a 0x16140eb813302d6)) (q (w 0x102c52081810afa 0x3fc0a2801f01ce 0x75c64385ec8267 0x1b540b685850afa) (w 0x3442058a410e86 0x124437c8145003e 0x4ce09983e501fe 0x3ec45387050d01))) (q (q (w 0x312c24440fb81a2 0x1bc387888504f2 0x102c52080fb020e 0x34403a845101ce) (w 0x53a07dc5810266 0x6c202bc05700c2 0x1604055414580a2 0x65c2be82d30006)) (q (w 0x123207dc0fb0266 0x11442c082d3110a 0x39c0bf82790742 0x12540688031020e) (w 0x6246de413381f6 0x5b64e1859082d7 0x22dc0d38d170919 0xe1416981ab0352))))))))) (q (q (q (q (q (q (q (q (w 0x41c09983a108a2 0x34407d84950062 0xa1439940fb81ce 0x252083c15f0106) (w 0x206c41741339c0a 0x41c3ca86c7104a 0x41e5b781d70266 0x4ce0bc83230f3d)) (q (w 0x5e61cc8475173d 0x5fe26b83e1173d 0x86a0c0c051060d 0x13bc0c082df1146) (w 0x5e60bc83d702fe 0xb7c2e088c70ba5 0x228c22783d70556 0x132c267813d084a))) (q (q (w 0x107c0e9811302f2 0x15f400180a116de 0x43401480310d56 0x58407d858101a2) (w 0x129c67c403180a2 0x11dc4f98489056e 0x2904438843f08e6 0x14422883850816)) (q (w 0x1442e089c682f3 0x34408680a102ff 0x5e405a80bb0432 0x39c0b083f50062) (w 0xa401180a100f6 0x75c2be80d1021a 0x36ec2058a410b0a 0x5fa018c0fb0b02)))) (q (q (q (w 0x5fe05a80bb0432 0x10fc0bc81d50a71 0x75c2be85810836 0x1442058a410b0a) (w 0x28403d80e702fe 0x34408680290046 0x16046dd857d0b0a 0x28408a803101f6)) (q (w 0x264c15b402981f6 0x57c041ca270106 0x102c520858503ae 0xea050c5811b76) (w 0x1cb40e180950ca6 0xc401480a10e36 0x16142c081d71b76 0x3ec073840b1482))) (q (q (w 0x1c740b786da8053 0x29042c0856c8063 0xa7401280fb0816 0x15c08d40298052) (w 0x20c0eb405782c2 0x20e2058a410b0a 0x1f2a000c0010a99 0x36ea050c6ff170a)) (q (w 0x28d414640d18e92 0x1c7a086c03b1bfa 0x1440ab41158cf2 0x62c4ff825082af) (w 0x14400f8003020a 0x7c00181050226 0x37f20bcc13b0227 0x1441cf417f8c9e))))) (q (q (q (q (w 0x65e028886e8303 0x265a0d2c05110b5 0x14400841a780a2 0x36028800c8023) (w 0x2e52003c051000d 0x14459841b180a2 0x6de028852a836b 0x14fa0dfc0511091)) (q (w 0x1445c341cd80a2 0x74e02884c0839f 0x14e20eac05109e1 0x144084420b80a2) (w 0x86e02889988213 0x2f0204ec0510139 0x144663425180a2 0x9ce028835e84af))) (q (q (w 0x1912142c05113b1 0x14462a42ab80a2 0xb360288bb0857b 0xe92183c05114c1) (w 0x144245432380a2 0xd7e0288d6c86a7 0x190a1b1c0510de1 0x144176436980a2)) (q (w 0xdbe028851e85db 0x1aa1c5c05110e1 0x1440dc406b80a2 0xe6e02889b08373) (w 0x18da0f6c05103d9 0x14424c439f80a2 0xede02884b0874b 0x22ca165c0510595)))) (q (q (q (w 0x1443b743c580a2 0xf5e02887d0878f 0x83a0c6c0510319 0x14406a420f80a2) (w 0x356371850a80a3 0x11ac062869308a9 0x2341d18511091a 0x1360af8ad3009a)) (q (w 0xa92062c6ab0c69 0x9821f4c4a109ba 0xfd6185826185aa 0x9bc11a85e5135d) (w 0x160c1828c2b0e5a 0x96463381f91872 0x112c00f871b06e2 0x6440fc8aac86e3))) (q (q (w 0xdc4225837718ce 0xdc41268c6486e3 0xdc638e82df05ba 0x19a204c48f1405) (w 0x19e053815d028e 0x7405f836d0031 0x57c0ae80a90332 0x9144758b1b0456)) (q (w 0x9140fb8228803b 0x643318066814f 0x57c475840d0222 0x8ac23681f30152) (w 0x9141b2801d0712 0x246200cc07f014e 0x42c1bf837b0242 0xa454f401d8f42)))))) (q (q (q (q (q (w 0xc7c39040679596 0xc7a053c37b06f2 0x2a63e6837b06f2 0x214205fc8510ed5) (w 0x1f642f2837f06f2 0x17942bf80be8217 0xdfc1bc857b0fb2 0x1f342c0810a817f)) (q (w 0x211a053c76b014e 0x2085c37b06f2 0x29a088c2ad0b02 0x42c3f040a78b0a) (w 0x29e05387cd017e 0x29c3c3810b0065 0x1f742c2801c817f 0x7605f810b0f9a))) (q (q (w 0x1f8205fc4e70369 0x42e2be801d803a 0x33fc047857f0ed5 0x1c8400e837b06f2) (w 0x346a00ec10b0f9a 0x7c2a3410b8626 0x742ee80a70f0e 0x7600e80250fb2)) (q (w 0x29e39080a90b02 0x7405385830ed5 0x29e27a8a32803b 0x2a600e80e90651) (w 0x86010821704d5 0x3062074c2d1000d 0x8f432f4121849e 0x115c0c041478472)))) (q (q (q (w 0x37622d80dc8333 0xea0f9c01303bd 0x8a62ed82b504de 0x504030821b1bf9) (w 0x127c06983b30342 0xec14e82ab144a 0xd9c4db40619206 0x8e600f8a708457)) (q (w 0x306c2cb82a90c49 0x30ec00f875b03f2 0x14d411c852d0666 0x21b406682088473) (w 0x1ea104c239003e 0x824149414b8296 0x3a616380e88413 0x25211cc2090e09))) (q (q (w 0x24f40ae40958412 0xa5445b42458412 0x9ae18c85bb0c6a 0x33431a858f0341) (w 0x17742f2826b04f2 0x82415a426b8bc6 0x1c12b8c1e8527 0xec1438b4c8553)) (q (w 0x1c0440342b5804a 0x20bc01d888e8627 0x66c3d780d3024a 0x8240eb8137027e) (w 0x7c2da87c48653 0x1c3409f87af0e62 0x1ddc1324365826e 0xd943cb813f0f5e))))) (q (q (q (q (w 0xc4c06980c486cf 0xd943cb8731024a 0x5a439840c586ce 0x4dc06283138e1a) (w 0x2a8c2e78e08818b 0x2b4c07a8311100e 0x4fc3d78731024a 0x1e5c09b83130e1a)) (q (w 0xd9610480c5003e 0x3141b285830651 0x160c70181d6818b 0xe3c41d831505ee) (w 0xa2419182b31caa 0x1ebc31780c507ba 0xca6104801f0f8a 0x201c23185ed0139))) (q (q (w 0x1e5c19485df013b 0xf9a194c0c50016 0xf7439489e90b02 0xca42f385e1100e) (w 0xc8a194c0c50016 0x3144908af31cca 0x18bc1aa85a086cb 0xe3c41d83150b66)) (q (w 0x39541ee82890566 0x7c3e280c50646 0x8241b543678f5e 0x201c1e385a086d7) (w 0xd9c3cb8e1b0bce 0x1e5a1b3c3650026 0x2762f085df013a 0x2c1948ba706ce)))) (q (q (q (w 0x272194c365018a 0x2761b280c50016 0x1f1a1b3c2bf137d 0x1e5c2f388070b02) (w 0x1404e831906ce 0xd94062800b0026 0x32e441c409d8652 0x1cc2194c4a10976)) (q (w 0x1634602436582de 0x16cc23e81810652 0x4c15580cf0566 0x13544f4809d0016) (w 0x1dca067c3dd018a 0x31404e821504da 0x10d210ac0cf100e 0x371a040c01d0102))) (q (q (w 0x2d416c81e90432 0x1b240c480430176 0x1fc5d381cf0102 0x57c56984270946) (w 0x205c3ab840d06ea 0x1cc400987af09ba 0x85439880f50412 0x201c1ee80c509aa)) (q (w 0x1f12040c797019e 0xd94376817505be 0x371a040c0810e62 0x85616a82db157a) (w 0x1cc407a83650ee5 0x1b240b984f68433 0x27410c86ed042a 0xf7406284d509ba))))))) (q (q (q (q (q (q (w 0x33c47b88070e62 0x1c341898a48842b 0x1cc407a87af042a 0x20ea067c0cf100e) (w 0x28dc0cd83151246 0x1cc406787c502ea 0x20e43d783dd018a 0x13743b840cf8412)) (q (w 0xc543d3419b89aa 0x7c14487c50566 0x33a10ac83b07ba 0x852040c7970102) (w 0xdd2067c7af1b3a 0x1374067809f11ee 0xa24062832309aa 0x1f1433783dd0102))) (q (q (w 0x1aaa040c081003e 0x1418c822f0bd6 0x3141ee80810026 0x103c1b940058016) (w 0x57c136808189b2 0x5d440386ed01de 0x27404a409f8412 0x28da002c005004a)) (q (w 0x8242df409d8412 0x33e188870c818b 0x141210ac0f90509 0x2042b542198412) (w 0x5bc3e2801f0f2e 0x1bb404f826d01de 0x20640387310fee 0x166204fc2091a0d)))) (q (q (q (w 0x75a077c7af062a 0x2b4a136c20900f2 0x3e424d42858412 0x8b6104822c8513) (w 0x57a159c2090b21 0x8240ae415f8412 0xade10482b682bb 0x9ea15cc2090571)) (q (w 0x7432e427b8412 0xc8e00e868685b3 0x1482027c01d009d 0x8240eb4329803a) (w 0xd9e1048b0283af 0x13fa1b6c01d1601 0x82456643798412 0xdfe10485f886f7))) (q (q (w 0x34d21c4c20913c5 0x7409643e7803a 0x103e1048650825b 0x15d220dc2090a95) (w 0x8242ab44358412 0x10fe00e84b28877 0x6f2134c20904d1 0x8242ac41bd803a)) (q (w 0xbce10482f28883 0x1082222c01d0c25 0x82465644218412 0x2c610480b08897) (w 0x2632071c01d01c5 0x8243c6444f8412 0x116e104879888ab 0x41a0b6c20902d9))))) (q (q (q (q (w 0x82402641078412 0x8243df401d803a 0x45e1048116809b 0xa12104c2090451) (w 0xc4c65e4229824a 0x1cc43fb858303ae 0x2ffc155811301ce 0x1f8c14583b30342)) (q (w 0xf8c55f4113875e 0xebe3f181a50922 0x2ffc31e81130619 0x4141d7829d092e) (w 0x1a12089c01f0016 0x44e08983af800a 0xebc5ff863d0619 0xf941c884f488cf))) (q (q (w 0x2afc26a89e916e2 0x5e414e8bff0c7a 0x44c23383af0516 0xe465ff82aa8227) (w 0xff420241138226 0x1b240c7887b0dce 0x18e43f181a504f6 0x9c4f087f70c22)) (q (w 0x1bb2013c29d093e 0x7c3cb8027154a 0x39c14240278226 0x4943868313004e) (w 0xa4a013c731027a 0xd941ba43fd84de 0x128407e84dd0dda 0xa7430882ab09aa)))) (q (q (q (w 0x1352013c113004e 0x1844250829d0fda 0x40c160411382ea 0x16a46e342c1850e) (w 0x1aac0eb824f04aa 0x76c1fd85cf0172 0x13ac133821b0d92 0xe841d9883b04f6)) (q (w 0x278424f8a910fee 0x1bb42cd80fd034a 0x49409e870d154a 0x9c3e287e30226) (w 0x1e5c30884a10c72 0x1cc414e89d70582 0x2c641eb81dc8173 0x294c3648cbd03ae))) (q (q (w 0x1ce43fb87310cde 0x18f41ec805d07ca 0xe4434284db01ce 0x9c3e280b917fe) (w 0x1f12013c005053a 0xab400040b98cde 0x44e00581788003 0xae20bcc01f1145)) (q (w 0x175c6f541db8bce 0x95600f834c83bb 0x252a04fc5d7013d 0x35641ea4267803e) (w 0x5f60be865884f7 0x1b12160c5df0129 0x1c2405885930b62 0x7c20587ab0f82)))))) (q (q (q (q (q (w 0x16140eb813b024a 0xcc13c85e30b02 0x1d404a829d0816 0x1a243cf40b18afa) (w 0x1e4357434d8e3e 0xc4403c86b886cb 0x87404a407986ca 0x46c1a6807906cb)) (q (w 0x1b2c04a407983ae 0xf94394827900ea 0xd3600f840b0066 0x14bc087838b1b95) (w 0x58408d83b718e6 0xe46005800f0006 0x16140eb875d0129 0x15f439480750b02))) (q (q (w 0x13bc00f834d0722 0xf9426d83c109ae 0x1e21eac40b0066 0x7c03f80990b02) (w 0x1e6205803300ea 0x22944b18b2d00c9 0x27dc627827f0b46 0x7c00185810b0a)) (q (w 0x136c07d840b0066 0x1e2032c57d07ca 0xf5427a80650126 0x136c1e087290726) (w 0x5b2032c3e509ae 0x16041dc40798126 0x16140998079084a 0x194139820b076e)))) (q (q (q (w 0x1ca420580330006 0xf041a683910afa 0x19600f83e509b6 0x1aac27a82210155) (w 0xe4c1ca857d0b02 0x2c09d84370006 0x102c01980650162 0xbd46f087ae80f3)) (q (w 0x1aac2be822f04de 0x10dc26e812500ea 0x1e410d81330016 0x7c00780b107ca) (w 0x19409d840b0066 0x1d1473240658b02 0x1d404a85dd0b02 0x16140eb857d00ca))) (q (q (w 0x29bc2ee86c080f3 0x1e43e2879f0f96 0x46c00f857d00ca 0xa42d34079803e) (w 0x2c00184db0133 0x1604058c06507ca 0x160409d80b081f7 0xfaa03cc0790b0a)) (q (w 0x1cc2058c09512ea 0x2c43e286c904da 0x2aa058cb6f05e6 0xc3c18481fd00d6) (w 0x1ae00f80030162 0xe9c20485150155 0x137403a806b028a 0x1604014800313ee))))) (q (q (q (q (w 0x2afc22b857d001e 0x214c0a083e509ae 0x1ae2c2806500f2 0x15f424e81b10155) (w 0x32401483530b02 0x214c0a08abf1192 0x1941f2800f0006 0x2c607d807980d6)) (q (w 0xe9c26683cb092d 0x1342064c4cb034e 0xc2c080c90132 0x1941f2800b001e) (w 0x2c402c807900d6 0x266160827880d7 0x1e4032807500d6 0x1ae195809480cb))) (q (q (w 0x41a032c58500c9 0x1e62c280650b02 0x179c03c80f512b9 0x1e1413686b680f3) (w 0x161403280790e36 0x1e5c30586b680f3 0x3ee6eb845a8163 0x1ec2c081078e52)) (q (w 0x2dbc03283e500f2 0xd4c44c842480f3 0x135c26d84750052 0x5b6624806c8267) (w 0xf240fec76d01ca 0x136c23a8a0313de 0x174403d84d709de 0xf3c1e681fc8417)))) (q (q (q (w 0x174410584250796 0x69c0ca813300f6 0x1604014847509de 0xc03c84db09ae) (w 0x1941f2800b001e 0x116a03cc57d16de 0xf9426d858101a2 0x6fc212413380ca)) (q (w 0x20c3eb41fd9406 0x2c4206886701ea 0x15f4099829d00f6 0x160406884d709ba) (w 0x20e1f284db00ca 0x55c058cdfd0129 0x20c725841f09de 0x160406884d700f2))) (q (q (w 0x1e61f284db00ca 0xe4c1c58303113d 0x1ca400183b90792 0x136c1e081450b02) (w 0x3c1f280790266 0x35640c4887e8107 0x114404184f500f6 0xe4c1d084d700ca)) (q (w 0x160439480030772 0x4cc26d83c1028a 0x20e00783e500f2 0x3d43c288e513b5) (w 0x306c1878115091a 0x356422883f905ca 0x25208ac3a100f6 0x1ec6ac8115006e)))))))) (q (q (q (q (q (q (q (w 0xdc0c7816c806f 0x1ec26e84db0416 0xde26b87290772 0xdc0b080e51c45) (w 0xf2404184ef0eda 0x7f40a283b913de 0x135c2c080290782 0x15f4099872909b6)) (q (w 0x2c007800300f2 0x156a01bc06507ca 0xac404a83d302e6 0x117c03d85e700b6) (w 0xc087876900ca 0x14c049841f0016 0x116a029c161006e 0x14c394805b8bc2))) (q (q (w 0x14e032845f07ca 0x160403283e5020d 0x1e5421c801880f3 0x1ac200cc6b70f2e) (w 0x62041c7310c16 0x75c2be808315b6 0x14c01b80930b0a 0x137403c806500f6)) (q (w 0x36ea00cc3e509ae 0x1e0a01bcdd700a2 0xa1407a87950c1e 0xdc092805100f6) (w 0x19400c81410d56 0x1a3c2b383de80a7 0x1e0c16c89a90ac2 0x1a0c3ca879719d2)))) (q (q (q (w 0x1b7c07a80f30e76 0xc3c064862080f3 0x26a417b879d0ac6 0x1e5467489310f06) (w 0x4ec092800f0d06 0x640a086df00b2 0x1662c281d700ca 0x1b7c13280c50f55)) (q (w 0x20c13287ac8107 0x1e403d80590107 0x1b7c142815d0036 0x494025840b00a6) (w 0x5042be858503ae 0x142a00dc0650032 0xdc025c71d1be2 0x51420f40538d56))) (q (q (w 0x145c228848d0742 0x1ec0bc80f50ad2 0x2c00780510236 0x1aac01b813b07ca) (w 0x504029801b08be 0x20a005c0650032 0x6c22f800b0dbe 0x640a0806500a6)) (q (w 0xa7426a400b8b02 0x6e20e80508033 0x1f2a029c03910f5 0x1bcc649817511ce) (w 0x1cdc0b986cf02de 0x196092815c80b3 0x1e6416840f1081 0x13f2041c08f03ad))))) (q (q (q (q (w 0x203421780a50306 0x29644280948127 0x252062c71503ad 0x1a2c04a40c991e2) (w 0xb5416d826281cb 0x41e7258161122a 0x43e3cf81750e39 0x81a08ac17b0e6d)) (q (w 0x10b421041338b06 0x97c0abc08f028b 0x19b43a381d70d0a 0x19f42c085830af6) (w 0x4cc0cf8383070a 0x234c27788d08267 0x5ee2ea809482db 0x6261a481d50b95))) (q (q (w 0x10a420983ed0819 0x7562c181d6833f 0x2dba0fec2431b19 0xfd2103c24f049a) (w 0x964103841f002a 0x560b082db06ee 0x81e07e8039054d 0x18c2105cdd90e39)) (q (w 0x388c0b084ef0b8a 0x117c0b788f308b6 0x4f40c6424d803e 0x93404a855b031b) (w 0x23cc22d8e231c96 0x93600f845f02de 0xada127cc0d0be1 0x2af463342638386)))) (q (q (q (w 0x9b67118e4b04cb 0x932139c5b30805 0x93613a816f04da 0x932136c8f30129) (w 0xd0c3b1427585b6 0x37e4126427f867e 0x32ac3138cb8854f 0x14428185e105be)) (q (w 0xd1c19f8343198a 0x93400f845f054e 0x23b465542a784ea 0x9fc662805105be) (w 0xc3c1a3833f0686 0xa9c13a801f049a 0x584061824d1bf2 0xb5408482108187))) (q (q (w 0x934061825d04ea 0x117c173805084ff 0xb546628bc5003e 0x97413a824d04fe) (w 0x5a45e140c38186 0xc6c4b9425d911a 0x69c21b427f89c6 0x14643b083ab01f2)) (q (w 0x58469442a7853a 0x30c12682db04ba 0x303413f87308563 0x111c37a820b00a2) (w 0xa6c70a8c930416 0xb6c16f825d0e6a 0x1bd4126801f02c2 0x9d412e427f8186)))))) (q (q (q (q (q (w 0x15fc0eb42758186 0x1784335820a8537 0x324c197801f08be 0xac413a83450186) (w 0x97616d825c84eb 0xdec00f82df0cc9 0x9341a28c930ff2 0x93412e81690e1a)) (q (w 0x5a613f82b10186 0x9fe0b08b2504b9 0xda43338759049d 0xa640b082df0232) (w 0x9340b4827f04ea 0x30c1588345043e 0xb54061824d04ba 0x41c20f40c3849a))) (q (q (w 0xeac0c041078186 0x1b3c0b987368233 0x87e16f824c82d3 0x1b1a127c3e30599) (w 0x18242ff8e0502e6 0x117c12d85db012a 0x87e061821f003e 0x371212dc58503ad)) (q (w 0x5841bb82db03c2 0x107c1a38015020e 0x934061821f02d2 0xa7454481a4802b) (w 0x68431a40c38ec2 0x17c20f0c1a3020f 0x25210fc1a30342 0x1004059424d8002)))) (q (q (q (w 0x1aac23440bb8176 0x2dbc02981a484bb 0x540b086e70a5e 0x14e31c86110012) (w 0x14c0e784bd0a5d 0x2400a811b0c22 0x12fc0bd83ee80a7 0x542978053004a)) (q (w 0x1c1d6895e80a7 0x2403980710302 0x5ec01680b482f7 0x14c103812301c2) (w 0x46c5b780fd0072 0x14e00a81610a5e 0x14ba0bdc01516dd 0xe600a817b0072))) (q (q (w 0x17941f782d308bd 0x14bc2ff837b0836 0x28a4310805914c6 0x1c10b83ff14ae) (w 0x60405d820703d2 0xda405c802d0b36 0xe407e812301c2 0x14c004811b0a5e)) (q (w 0x13b40b0801516de 0x48c070859b0302 0x14bc01c816101fa 0xb600480150236) (w 0x1b9c01cc5d508b5 0x12fc25c83ef032e 0x14c297802d037e 0x134a016c0150012))))) (q (q (q (q (w 0x56a029c463026e 0x46c0168053185e 0xa3c0874053802a 0x56c09d8729002a) (w 0x2e600a811b005a 0x28a422f80ff1721 0x17542ee85e107de 0x73c09d87290172)) (q (w 0x14bc01681df02b6 0x2e602980150236 0x36c0e781a50899 0x13b405c801301f2) (w 0x2dbc08d852f00a6 0x6ec02c4053802a 0x5408d8463026e 0x78c0e0858680b3))) (q (q (w 0xda41e683c307ae 0x3402180b50166 0x37c0708d910302 0x4ec02e83e30032) (w 0x13bc03480570016 0x58402c811502b6 0x2dbc08d852f005a 0x15e0298383002a)) (q (w 0x5ac0a980df069d 0x2cc1e1878100d2 0x6940c08043016a 0x1a402e83e31b3e) (w 0x2dbc08d852f02c2 0x1663048383002a 0x13b40e78043041d 0x54414f82e88167)))) (q (q (q (w 0x36c23180d90166 0xb40b0805902b6 0x545b7811b0a5e 0x15c4a186090706) (w 0xb400a811b00a6 0x240c512818080a7 0xd2c1a4800c80af 0x2ce11a81d680b3)) (q (w 0x125a05acdc30129 0x116404a40b98052 0x190402e8da48177 0x8540e7815b0086) (w 0xa7400c872913d2 0x14bc0168161027a 0x540f98b6f0236 0xcd40a6405d80a6))) (q (q (w 0xe9c0c040d981be 0x56c09c8d8e826f 0x584038833904fa 0x46c2978053005a) (w 0x117a038c01516de 0x17401282cf009a 0x46c09c80d9001a 0x58402980150a5e)) (q (w 0x7a4176405d80e2 0x3640a780110082 0x56c09a80f901b6 0x14c016816100ba) (w 0x7cc5b7811b0a5e 0x37202ec071002a 0x1040c080110502 0x4d407c80db089a))))))) (q (q (q (w 0x1cc0ad81a5041e 0x7cc038805d00d2 0x584297811b16de 0x46029802d002a) (w 0x2d7a00ac1ab043d 0xb6c5ea402d8942 0x1bac55e82d50083 0x1fe40b9816f0d8e)) (q (w 0x262a029ca630e5e 0x25402ec01f05be 0x1fd206cc02500e3 0x385402040dd920a) (w 0x108421786c7031e 0x75c2be87f5011e 0x15fc14e85a900a2 0x364397801f00a6))) (w 0x3f44f041358d56 0x4e614e800b0632 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126456320417847),(2,16107331696),(3,98967590600839),(5,1695883),(6,98967590600843),(8,1761313),(10,76171477094560799264915570),(12,120960708722802),(13,1017931725500735602),(14,2393606614692904121077043770417174),(15,1581239),(16,326705636228948679571119993354664251891852),(18,1007731),(19,1080982120619196528),(20,14161666199),(21,842273745229897842),(22,118207567044679),(23,70126220951342823417389230),(24,102264782405665),(25,102816619053134),(27,1035952171592892535),(28,991347),(29,1458299),(30,680069384403935246),(32,869293695672983658),(34,1139531664957284466),(35,53199119357152700186869899),(36,139104395567159),(37,12483215390),(38,8188223543),(39,123615616890470482393096210),(40,1017931725769457778),(41,868385),(42,138555109105784),(43,968390482211733654),(44,1139514620849135755),(45,942135),(46,106113140711530),(47,139102583791803),(48,1040449721489907826),(50,85214298890254),(51,127008090284239),(53,136354877882483),(54,111061009891360),(55,136903090692231),(56,106113140736106),(58,13893034107),(59,1080899647851200542),(60,1135043460975263866),(61,14362787926),(64,8855401038960741212272),(65,95662813470735),(67,4169446089253156413457),(68,117659959230487),(69,132503701987442),(72,74961887160650264221007992),(73,9298122851646505082897),(74,999542),(75,968389382498607239),(76,117660227420275),(77,1040379897736069150),(78,66524816048160),(79,4464575984431777832985),(80,9298023790045345349664),(81,1139542660073562226),(82,136354878636154),(83,9298113891733163573404),(84,15089589791725851959306),(85,1117024664419754118),(86,139104932995265),(87,106665178456187),(88,16912957558),(89,792727004046802990),(90,136354877882398),(92,972895730905170071),(93,1116998268892373056),(94,119309226369078),(95,76473745650155024905994434),(96,968371787627937906),(97,8744725071521108902002),(98,52592442599325622658883615),(99,1040444775834722358),(100,136353804140574),(101,954879131560116373),(102,118209714733110),(103,72541305065464343868727310),(104,126457998655607),(106,132499338911799),(108,106113140678762),(110,927803652759552032),(113,2028461336663004930983957629059078),(114,126458199490675),(116,136901479989383),(119,594267438519785069531676008473),(123,126456119214201),(125,15436529779),(131,68312241781956844798918770),(132,98968060395688),(133,4501298320399858393117),(134,990894184817901691),(135,105565598990369),(136,113811936698423),(137,106113409409163),(138,138551351017505),(139,16711630966),(140,8523364152535621886146),(141,12886179873),(142,13893034102),(143,74961887286755452169158770),(144,6457139642003507781767),(147,139100771729565),(148,8892393620596902437009),(150,14351832620417824284678),(152,7932937721842857205875),(153,9335092926828998901894),(154,8892366589652752343146),(155,7933054828629255053506),(156,64987400630133977955639410),(161,914332989407846546),(162,7748141461148761579534),(163,123616354697173141394153506),(164,9150666042132076609590),(165,7896026180807578353689),(171,7748141461149768220703),(172,9187564045973415370897),(174,17594266632206),(175,17594266599438),(177,1134987379708313723),(178,76473745654648177092173969),(179,67628086231128),(180,138548129792033),(182,16980140218),(184,8486470661086043594866),(187,842269347316768798),(188,106115355795602),(190,4169180349385203130382),(191,16912916603),(192,116561924391106),(193,1134986279256711183),(194,138548666654744),(195,864793943195303969),(196,9335137978771412787357),(198,869297542956982386),(204,968389932053233858),(205,945840592264028192),(206,16711630971),(207,43435876941838),(208,873796743799586950),(209,124804368777350),(210,977399330331181209),(211,139103053611202),(212,873793445264703622),(214,14563278880),(215,1135012667468292127),(216,1121515618656944322),(218,76473745650158873196691650),(219,9335174016915689980018),(220,98967590600871),(222,1837523629521952844),(223,121510599205058),(226,4169256927623446388768),(227,10847144912192706764806),(229,138552290533454),(230,9335174030109561127026),(231,121509458231453),(233,1121515617918664857),(234,1892398),(235,1425454),(236,126456052433063),(237,391843407506751510),(238,544992185599778838),(240,7932973730296428019826),(242,76169927248248601179316246),(243,126455515504777),(245,126452226809958),(246,75263565325837645441851527),(247,9298122869241979469856),(248,9298194954321861992519),(249,13087801377),(253,2028471242300489109506482273075206),(254,508942495175147551),(256,9335151504415446753448),(257,95669055742090),(258,563016479713525789),(260,67628085731350),(261,102265050841121),(262,62267169880960587116134536),(264,106115422896285),(268,8187994167),(269,1139526168003281090),(270,126458199466014),(271,623996740358795194363834056818),(272,1139547610090717298),(273,64684246648839161850224670),(275,968389930576674995),(276,85214298890262),(277,67078128672815),(278,25841342136334),(279,124258908258418),(280,1139543208419590174),(281,9334921798841399623852),(284,8188125271),(285,14362001441),(287,4362567711),(290,69520097519254216609357838),(291,8486470650642897944723),(292,1139547611030061237),(294,126456320442423),(295,923347885311082635),(296,58640023505268317957251218),(297,788225052746457119),(298,76473745587108477003858034),(299,842273747646120104),(301,1695790),(302,9298276032315267891314),(303,5756041752418271371295),(304,106114416058398),(305,531481384569921558),(306,1121502420624613406),(307,136352395272344),(308,8188248129),(309,8338802095519723085927),(310,136347629576222),(312,69517699032671230961770526),(313,1103450636370673724),(315,1139531665762771132),(316,14362820694),(317,8486430115491096485970),(321,102816485367922),(322,17594266632214),(323,102816619585650),(324,972895731106128019),(325,102816350888050),(326,837769598330101906),(328,136354006147224),(329,64874877435926),(330,124257096065138),(331,113262784274447),(333,1974318),(334,14430134386),(336,116560246309013),(338,1139547609688113266),(339,5132021623311949695887921273577586),(340,76471457997162163891142791),(341,118207835979890),(343,355820107844632593),(345,35738154827808),(346,131953677262960),(347,64874877337622),(348,531454995955236886),(349,1035946125621125267),(350,98967590625448),(351,1080966727188471920),(352,8188223575),(353,508942496047685664),(354,76171477238713925323776114),(356,1098993770282803314),(357,616563962963247941515067539570),(375,304567404733485990960005644319),(378,549472143847866394),(380,950361788171845811),(387,9334894775043940892811),(389,869290946961055897),(392,265729972281516046),(393,131951865233441),(395,62871263855890825760325768),(396,7158178972145177116786),(398,549504033309073455),(399,355825057190502431),(400,123617277192009961460531234),(401,1837523629186318408),(403,4612194984015327404061),(404,36272091640008665385730100),(406,869297544567799922),(416,1859699),(426,995364245313847356),(427,35737349513248),(428,62870636635067122243977356),(429,1139547611097038878),(430,134705409581170),(431,1085466478256726161),(432,4353895502396998934550),(433,8523368657785053610098),(434,126458199490590),(435,563016478237302816),(436,1085484072456175761),(437,4362567712),(438,15089702383366206349318),(439,842273747042107549),(440,1121502421831860254),(441,5906235424),(442,6174736416),(444,391830761847857166),(445,68727396507755),(446,7600923345158597246998),(447,7718395991),(452,544983387358937113),(454,113811668205622),(455,139104933027954),(459,1080977173152145472),(461,75263639076779642816970886),(462,8486475169637500305608),(463,9335174016363585175666),(466,76473745587108476802629746),(471,131950657454192),(474,139104664330354),(478,14765670539),(480,14295916658),(482,869298094189404320),(483,75264155662186448107577458),(491,810745251450986635),(493,113262248255635),(494,14161174642),(499,1837537374155546696),(500,1139547602573566041),(503,136352327729185),(504,51132592922694),(505,1135012669683376192),(508,134704335839346),(510,98414209982486),(518,6174670880),(519,8188272743),(520,130305953980587),(522,4169356017258796867598),(523,463918595677175822),(524,9298023808193931911324),(526,1017931725836279922),(527,10470162465),(528,7747992842361058353166),(529,8597218685024632193230),(536,1139540461520175292),(538,67078330433601),(541,1040393640692121632),(542,136905641074802),(543,1837523629521862681),(544,8389574763),(545,14497112150),(546,15053106169081903046688),(548,616567892931419408538531381442),(549,355810211233259546),(551,138554572193822),(553,531472589483401241),(554,8188223591),(557,966771),(558,15436898419),(559,12214255649),(560,1017928977057505394),(562,2914833287466285522969),(564,9298276030116244635762),(572,5111761489372904341708802294669344),(575,126456723038272),(579,545000433682014296),(636,66525755678752),(637,702619819945746454),(640,842273746773524594),(643,1121511768218574962),(644,1139534964968824946),(645,8188248123),(646,124259646742642),(647,873796744135131270),(652,118761685827698),(654,8117432186925086769185),(663,12886147105),(665,515041091275998237371667669128),(667,7896156823132741820441),(672,96215253868599),(678,1035930181091385402),(686,7718363195),(690,68725382578205),(693,30238650343438),(696,121501940981792),(699,1139547609419292786),(709,680086977596620831),(716,292766964819157017),(719,1121514514984001650),(720,120956816351346),(724,124259243827314),(725,6863013045421294633075),(726,9335174021861613166706),(727,1121520564580032626),(731,9150454358654194024600),(732,569508639874179046496250486899),(733,68311208710241123220471862),(734,9187496480434736513138),(737,58639839069350577686233202),(739,138550679920694),(740,62127709143054),(742,1139547610090455154),(745,1135043461982617780),(762,391856601444900889),(769,64684246648816068347559967),(774,563017031416119388),(776,118761685311602),(778,134155586953330),(780,837743755846893657),(785,7600923335263932358715),(789,8486470663288824971398),(790,846779546565165170),(794,124259243802738),(796,118207097659506),(797,138555109695602),(798,118208976740466),(799,9335133469124001595504),(803,1139534963089514610),(804,1139547609687883890),(805,1121520564311597170),(806,9298280541962477576307),(807,12550840443),(810,127005874454574),(811,9298086840439994327101),(816,968374535333167168),(821,8389574715),(822,139101778436253),(825,113262583201825),(826,3350823),(829,9150666037730405482528),(830,80273610948638),(831,292766964349526048),(832,1035908187906162790),(834,1080944184179867760),(837,126458199466099),(838,1035941171979771982),(844,131956832059439),(846,9039467613147485446204),(847,7785057471694914379807),(850,7785363769252576936051),(851,80273610948714),(852,1859759),(853,1884387),(854,102262836715550),(858,869297544567668850),(861,76473708774696118665044120),(863,9150449799522517778464),(865,544997683157917728),(875,120960574931058),(879,12483256435),(882,66526292607008),(883,120960709116018),(887,9187514494833447780466),(891,107214867447922),(894,8486475169637500330190),(896,391843406298734618),(907,62870562857093628412641416),(917,58639802117304089165480050),(926,819735405792378934),(927,837749804301860922),(929,864771402066083904),(930,623991299897157257984005759008),(936,47833453879321),(938,74962256217134969624412192),(940,12483715223),(943,117657945587801),(944,118761685434482),(950,1139547610493419634),(952,66526628208672),(953,5682128647842921971734),(954,842273745968218226),(957,105565599522880),(958,1121520566325100658),(984,113262248444051),(995,968387179918213234),(1003,391843406298734606),(1012,1035941172181098574),(1037,4169428061659701960721),(1039,120960037904523),(1059,62127709175878),(1066,1139513521673158810),(1068,1117012018828288152),(1072,48383880863775),(1076,569510451012153471174535954496),(1089,126458199482487),(1090,136354878636151),(1091,819738705199775883),(1092,136353804632183),(1093,136354878374007),(1095,4501487472134567878682),(1111,851266649557827642),(1119,86322065752122),(1120,6241738779),(1124,139102114128026),(1129,1802435),(1131,1117005969500332110),(1132,963875885588340800),(1133,117659958960158),(1138,1117010367546597430),(1144,136353804115998),(1145,136347428249630),(1151,4612194960923368480800),(1154,62128313196576),(1156,1116998272918937664),(1165,968374535332282392),(1168,1080990368768385136),(1169,139102315061402),(1182,1035930179346415643),(1195,531473140380385302),(1198,16912400414),(1208,508942495175229454),(1210,563012083009683516),(1217,1116994973847191595),(1221,136351656632426),(1224,1859791),(1232,74960263297668294092652576),(1242,98412129607711),(1254,9150553451042148909206),(1255,972895730905194646),(1259,118211594215559),(1263,1103501219409182857),(1264,968389382498336903),(1268,14094540954),(1269,1139531665762648237),(1278,1117019165250478158),(1286,139104060407869),(1295,67624327675936),(1297,136905573990569),(1298,118211594494102),(1300,126456722931745),(1311,1035933479626268736),(1318,1040449725517127830),(1323,1040450275608019079),(1325,139100771664029),(1326,544992735355478071),(1339,531454995955179542),(1341,102816284008587),(1351,1117019164310954048),(1369,544999334170386520),(1372,1035941176207663182),(1374,106114483200145),(1375,115462278439051),(1390,126456051982442),(1392,1117019163908300858),(1406,1040449725516931207),(1418,131955220938833),(1419,1117024664419229808),(1424,106115422830749),(1427,66526359715872),(1428,968374537145409671),(1431,1139544862251253964),(1436,698105774689484831),(1437,14765211723),(1445,12483272827),(1449,7637771781922016583734),(1452,1040449725516685447),(1463,12886081569),(1464,1139516821147566234),(1474,68724845707293),(1477,62128581632032),(1485,927843788289327131),(1491,1080966175620202523),(1494,508942495712141344),(1497,76473708738656327737770163),(1499,927847080649941007),(1500,1139516821147631786),(1506,837768498281513018),(1512,810742502202212376),(1514,98967590600810),(1515,131955220422686),(1519,824256600088977543),(1531,119304595562528),(1538,115462546604170),(1540,4612235521361185693788),(1542,1974499),(1549,1139544862250991788),(1552,7969961829223346929810),(1562,120960373448861),(1572,136349643120727),(1573,136353804386393),(1574,136349643120670),(1576,963883580156223566),(1584,783720353943920781),(1592,927840490828922958),(1594,1080977172481056822),(1597,927841582420713487),(1598,76472122120488911333630093),(1599,119311374590104),(1601,292760367212609550),(1603,62126769430560),(1609,138548935098401),(1613,1117024656970113136),(1618,8855473083357954695207),(1624,1139547611030003891),(1630,355810211233259542),(1648,563012081130143773),(1659,1035926881885814886),(1660,9150620988537844391975),(1679,869298093920878737),(1693,111608014168078),(1697,68723839295520),(1702,698125016478736434),(1706,792729753094307879),(1709,355814609212612625),(1710,121503618818080),(1712,7600923311625103474720),(1713,79173226815504),(1716,138548129783824),(1734,35737349390367),(1744,927827845304074318),(1750,138554572234864),(1756,1080977168656080974),(1757,126458199982199),(1763,1080962878159519856),(1766,2914878323462559227926),(1768,65425304322080),(1771,126456051982451),(1780,113262180917326),(1783,136351925100664),(1784,12483256350),(1785,927843781712404495),(1786,7158178974346951868550),(1787,1139544862251032757),(1789,15503065118),(1790,16912957563),(1792,102266796204086),(1794,16912441374),(1795,126451824091242),(1802,869297544030847121),(1806,1035927980054863896),(1809,10470228001),(1815,360331405596942367),(1817,126456320450662),(1825,1135020366264770638),(1829,10201727009),(1830,1135033564296872055),(1832,1135039061318017102),(1842,1080990362393010288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577354 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7409c81570fe9 0x25402987df0076 0x20bc06c805d0e5e 0x10c18b414d826a) (w 0x2141ce86fd0d8e 0x2c9c21084a100fe 0xa7409c87f5085a 0x25401d864f04a2)) (q (w 0x1f7c20e814d03ae 0x20cc02e872f00a6 0x4d441786ab01b2 0x7c355805105be) (w 0x12f4153404381b2 0x143c0868113034e 0x1846fe80fd01f2 0x7c3ef80710076))) (q (q (w 0x20d2038c04301b2 0x1c2c5b887f519c2 0x18f408981410016 0x14c07e80f90d4e) (w 0x364038857b105e 0x128406e40718086 0xa740388761149a 0x3642bd882f00a6)) (q (w 0x14c38040438086 0x1e543978043100a 0x14c1ba4071803e 0x54c109804081bb) (w 0xcc409e82830612 0x2f5207cc18b0422 0xa12086c2db0616 0x5c1dd83e706da)))) (q (q (q (w 0xf941f086a70302 0x75c65e84d70fea 0x37c07080db021a 0x1f7c409875302a2) (w 0x10c40280f500a6 0x62c397801f0f2a 0x138c38580f90f5a 0x10200bc0d909ba)) (q (w 0x1c2c00b8343067e 0x3d4029822909c6 0x7c3ca8043100a 0x4943b940178e5e) (w 0x17402980710083 0x1cbc00f879501ea 0xd1c3248833094e 0x137400b883501b2))) (q (q (w 0x1eb427d8043100a 0x3d400b883500be 0x7c3ca8043100a 0x20ca00bc0dd0e5e) (w 0x10c40284a705be 0x8c1064017802e 0xe8424e81050006 0x13541ec8463108e)) (q (w 0x1b1c092825909ae 0x15ac6ad828500fe 0x103426e872f01da 0x161441787f5085a) (w 0x7c3ca80530afe 0x5c375875f0942 0x24142bf882e8047 0x8e3fa802300a6))))) (q (q (q (q (w 0x8a021c3fd0075 0x2b7404a40238b0a 0x278202ec01f0b02 0x39c0788805044e) (w 0x2c18c82b90f2a 0x67432787df004a 0x20940e180170dd6 0x2b743ca802303ae)) (q (w 0xec137801f0b02 0x1194397405d80ba 0x1bac00f879500a6 0x1743fa802303ae) (w 0x3b41424023802e 0x5fc277804480bb 0x3b43974045804a 0x5c375801f0f2a))) (q (q (w 0x5c0218094802f 0x7c3ca80231316 0x3cc241804e802f 0x10e0fc81d68047) (w 0x69a027c141060d 0x1c6152876d0a9e 0x75a06cc9b50075 0xf043be40db88f2)) (q (w 0x37e18a843a81bb 0x252070c30f0875 0x36ec04a40f18d5a 0x3e611c8a2881e7) (w 0x6f2086c48506e5 0x86411d41138046 0x4e62ec850a826b 0x10320a6c44b03a9)))) (q (q (q (w 0x11120a7c42909c2 0x5f40ae4151887e 0x2520adc0850496 0x824134416b8bb2) (w 0x20e2c1808282f7 0x4ec26a824f0331 0x5fe24a86a482fb 0x62e4c1808f12e1)) (q (w 0x65e0eb87fb1072 0xe62bd85830072 0x13e419184ad0889 0xe405d4199829e) (w 0x65a01cc581004a 0x2ee2c0857b0b06 0xa1426e81250031 0x2934073819786ea))) (q (q (w 0x6ae033829d0942 0xa742108df303a9 0x1ebc21687550f4a 0x6ee01c87a50af6) (w 0x11a20e0c88f03ad 0x1b5c2d083bd0346 0x108421680ce83bf 0x7143fb40cf811e)) (q (w 0x782067c0cf0c46 0xa7427785a1077a 0xa7457e80cf038b 0xbbc15a41e182da) (w 0x78413c816b1bd2 0x19ea0f0c58303ae 0x13740e78a2501fe 0xa7457e80cf03be)))))) (q (q (q (q (q (w 0x160c0eb816b04f2 0xe40f08dfd0c76 0x33e2bd81bb0176 0x33a0b5c1fd03a9) (w 0x176c13440cf82ea 0x77e07382928377 0x6ec01d806104de 0x78607a817a8377)) (q (w 0x6ee06685db0375 0x9e444481e10291 0x33c05d80390376 0x10414240bb8af6) (w 0x2ee2c080ba8083 0x102067c16d0c75 0xa7413c4149894e 0x15ec1cb86bf0842))) (q (q (w 0x19545db87b90072 0x4e411d40398176 0x1dec3e480390022 0xe62c080bb0f3e) (w 0x242409cc77b0129 0x10201cc0bb0072 0x31205dc4a701ea 0x350c41d40c58b06)) (q (w 0x1aa0f0c7af0377 0x7e601c81e3804a 0x75a103cd5503ad 0x1c0413c420983fa) (w 0x24e04986ce841b 0x83e01c8ae10129 0x1c4427780190149 0x84e09581251082)))) (q (q (q (w 0xa7441689231279 0x25409288830bae 0x7e401c820f0426 0x85608180f68427) (w 0xaac10a86ab00a1 0xfe426a4215824a 0x1dc418784dd0c3e 0x9e43d9809d0076)) (q (w 0xe43d987b5042a 0x856109812503f2 0x85410982f106d5 0x85663a86e48427) (w 0x27f2125c88b0129 0x15fc0eb80950896 0xa7404b8106849f 0x93a04bc2950016))) (q (q (w 0x62c0eb41078afa 0x30c4e6411f823e 0x13bc0e286210206 0x42c17a8709061e) (w 0x18d41378509053a 0x27f408f85d70d56 0x22140838b17019e 0x25e3558096820f)) (q (w 0x41e0678885020e 0x42e11783bd0341 0x83c03c81070129 0x92c10981f90072) (w 0x186448240798072 0x5740478de8820f 0x1e403a857f03ae 0x41c055411f8426))))) (q (q (q (q (w 0x1d46f482b51bde 0x7e403c8039023e 0x3804028820c820f 0x84c03c81070d56) (w 0x83a03cc1f90072 0x972083c0791696 0x6404e871109d2 0x4ac0528125053a)) (q (w 0x18040fc86090072 0x27603c8107062a 0x18ac08fc6ab0589 0x1824205828501ce) (w 0x25c3fd418b853a 0x3da04bc0cf0316 0x25c304829d023e 0x41c300809d014a))) (q (q (w 0x25e03c81f90072 0x25c445866b020d 0x60203cc03900f2 0x4e204bc1a5139e) (w 0x1e601c8079151e 0xe403c80110149 0x1e60ba80788073 0xe603c877b0071)) (q (w 0x37c3fe4079822e 0x29618782c2813b 0x5c206fc5990dc1 0x5ac3d740f78202) (w 0x2fdc03841018af6 0x14ec01e85aa820f 0x75c047842d000a 0x162c2d5403d8b06)))) (q (q (q (w 0xf421084630a76 0x15ec2c181d7011e 0x47e5d3815c807b 0x64c010413989de) (w 0x31f42b986210696 0x12ec0174021836a 0x10b40108dc6805f 0x47a010c427162a)) (q (w 0x371c2b986210696 0x69c0da82c705a2 0xe40b68583005e 0x5ae2a1817e823f) (w 0x6e433f85731419 0x47c121816b0a8a 0x69c0da80210842 0xb4401e82c7005e))) (q (q (w 0x75c169808f0682 0x15ec01c816d0b06 0x75c0fe81ba8043 0x160c06d403d8b06) (w 0x404010803c81b7 0xe40ce80990af6 0x18842b98c708043 0x69c0da80e10492)) (q (w 0xf616887cf0fee 0x160c01e854f005d 0x2643fb809d0682 0xe40ce857b0042) (w 0x6dc03840218202 0x6ea04cc16d007b 0x38601c80991aba 0xe4c1ca84bb06c5))))))) (q (q (q (q (q (q (w 0xebc0418144823f 0x2bf42bd80e1077a 0xb4c2624083853a 0xe403881a70dae) (w 0x13745c5813881c3 0x23c0708393165e 0xe41c7858303ae 0x75c0fe81e081c3)) (q (w 0x20c2bd80e10b06 0x36a041c1010042 0x3c009857b02da 0x29432440db8012) (w 0x160c25081d70ae2 0x15ec3fb809d00e2 0x40401080db0106 0x11543d540218072))) (q (q (w 0x33da041c039033a 0x2760c4816505a2 0x1b1404e83110e11 0x7d42ee808f055e) (w 0x2762bf81d71c0e 0x15bc09482af0d89 0x154c16882c719ee 0x177470381f5013a)) (q (w 0x67404a857f03ae 0xe7204ec0390106 0x1932052c457096e 0x79c05b40db8976) (w 0x1a0408185b90b56 0x1cc1b481cf02fa 0x320c36282370302 0x381c0fa8245055e)))) (q (q (q (w 0x36c05282bb0bba 0x15fc04a81d7011e 0x2740418039033a 0xe40ce80e50042) (w 0x13bc12240738042 0x49469d84d6813b 0x1774732809d02ba 0x36e6a1882c814b)) (q (w 0x8d2052c5dd014a 0x55403180590392 0x64c09d806909ae 0xb4c02384570196) (w 0x35741eb800d077a 0x4c43408e65058e 0x1b1406d82d10bba 0xe4052807f010a))) (q (q (w 0x842ee82bb0106 0x1cc732820900e6 0xe40ce80950042 0x16620a815e808f) (w 0xe40ce804701c9 0x15743d240478042 0x11e01080470fe6 0x11c3ed85dd00f1)) (q (w 0xf2429940478042 0x60428c86fd07ae 0x40c07f839b0f8e 0x1bbc07b82ab13d2) (w 0x16f2031c29d0a0e 0x494355828501ce 0x21435c806300d3 0x9e414e814500fe))))) (q (q (q (q (w 0x15fc3d587af0bc6 0x1d6431a40638072 0x1a4039c2ab0d56 0x840238039053a) (w 0x20e086815e80d3 0xffc63f81e906b1 0xa9459783a5080e 0xb1c6ae861b0d56)) (q (w 0x3532052c57f071e 0x32e11784d504de 0x2341b681bd06e5 0xa142428904811b) (w 0x2365c584e1011a 0x21436280a51c9a 0x203c3a7808300fe 0x9e449085e3085a))) (q (q (w 0x15fc010806300d2 0x67404a8039008e 0x35743f140638072 0x18e2bf806311a6) (w 0x8bc03287590555 0x9e2034c29d0d56 0x1eac03480a58472 0x1122034c08f033a)) (q (w 0x36e14e838f036e 0x196032858b0555 0xb441d240e1811e 0x187c35582550692) (w 0x393204ec38f013a 0x23c2f1809d1a86 0x254070827900d2 0xe403181d7033a)))) (q (q (q (w 0x17ea031c0470042 0xa741c781b70846 0x32c2d9835480d3 0x1ff414e86ab0c2a) (w 0x1ff418a87cf00d2 0x1f3c01c819d00d2 0x18c3f980a50f4a 0xe40ce8021008e)) (q (w 0x11e0ce804c8043 0xdc04a40638f06 0x15ec04ec45d006f 0x29601c819d0042) (w 0x18e01c802100c5 0x1e2c3cb80c50f29 0xe40ce80950bc2 0x274052802100c6))) (q (q (w 0x18e0108039033a 0xd8c04ec22913d1 0x1d8407382c9087a 0x3b411440a5853a) (w 0x12fc0d886db13d2 0x33414e86f7014a 0xb2426e869c818b 0x1d8430881a3077a)) (q (w 0xc54002829d033a 0x1bb2002c0991076 0xc5400284bf0b32 0x292002c0991076) (w 0xb22002c00517ee 0xa740ce876104e6 0x12fc06f40cb862a 0x1ff418a8db90196)))))) (q (q (q (q (q (w 0x2642bd80c5000a 0x18c01080cd00a2 0x1e3c04640058072 0x1e5c083879d0e76) (w 0x9e404187830dee 0x67404a878b18ea 0x1413c857b0432 0xe40318021033a)) (q (w 0x3346dd8116800b 0x23610c82788107 0x2cea062c01f018d 0xe841d5831f034e) (w 0x127422b8118818f 0x32f40ea40cb8936 0xaac092814c81bf 0x39c07a827900b6))) (q (q (w 0x160c18781c081c3 0x30c26e8e430c42 0x1fd43708da106ea 0x12841d980e10f4a) (w 0xaac3b0849f024a 0x3b413c829d00c2 0x16c06780e701ea 0xd8a067c0df0187)) (q (w 0x644f484a109d2 0x52413c829d032e 0x235c14281251736 0x16c06180cf0ff6) (w 0x11e02380c3803e 0xe842bd85c90dd9 0xa743b0849f097e 0x39c07a80ed04f2)))) (q (q (q (w 0x30c2c181d7011e 0x75c047815f008e 0x12fc3b040cf8b06 0x3d407682790dc2) (w 0x27416540e181ce 0x7c37b829d023e 0x10416f8c50813b 0x38404e82790bce)) (q (w 0x11e0618047019e 0xe842c18e2f03ad 0x31400f878b093a 0x8c1f88322813b) (w 0xdcc25184a50906 0x39c04e8279081a 0x2f439d878f0f16 0x8e023801f018a))) (q (q (w 0x11c00f80df0f15 0x67c08940238046 0x75c63d8373197a 0x33413c80c50b06) (w 0x1e2c3c7873b0046 0x8e2c0801f008e 0x5a023c0110269 0x117c023809d8c0e)) (q (w 0x2f12061c01f0046 0x82c55e82d505b6 0x8c0b986b90062 0x1aac01b40238186) (w 0xc600f8023013a 0xb7416b825317a1 0x153404a403785be 0x2760188023003e))))) (q (q (q (q (w 0x9e41ee80d30335 0xec0518051051a 0x8c3558dfd004a 0x2740ce87b3003e) (w 0x2e404b40a38062 0x25e0c083a7034a 0x1e9205cc0f504c5 0x168414640c383ba)) (q (w 0x37f401d804509de 0x7c051820b004a 0x30c2be809d0062 0x3d40ce87b30f56) (w 0x274012805104f2 0xc43c180230d56 0x35c0bc4023803e 0x37c2018c5cd0442))) (q (q (w 0x44404a40458046 0x8c38d4045808a 0x11600f8045013b 0x28e2f0802301e1) (w 0xc2061c4630511 0x30c0a140318d56 0x9e400c86e7038a 0x1284626861909ba)) (q (w 0x1cd4482840d0dca 0xc404c808c818b 0x1c943988bd7018a 0x28c02280231be2) (w 0x37f4011826c8063 0x41bd408d8062 0x1ac404381d70b06 0x1cdc5c286f504ca)))) (q (q (q (w 0x1c74392873117ae 0x5c022808d0046 0x98411140018062 0x7c39287350e5a) (w 0x7c02880ad0046 0xc62bd86ab0092 0x37f401180d50e39 0x11405180010062)) (q (w 0x24141f4840c8003 0x7c000809c8063 0xdca000c0230e46 0x23cc02540459896) (w 0x173417c8220810f 0x2660ce824c811b 0xca2051cdfd0499 0x7440eb40c5864a))) (q (q (w 0x34e1128202819f 0x76206ac1ff03ad 0x1aa40eb40d7844a 0x3865ef81d681bf) (w 0xdf2072cb2903ad 0x89412340f1844a 0x40668f81d681ef 0x3182081c2250e55)) (q (w 0xafc0eb4107844a 0x44611287b0821b 0x75a089ca7b03ad 0x15040eb411982ee) (w 0x4a61128716823f 0x8ca048c09103ad 0x170c0eb4131844a 0x4e61b881d6826b)))))))) (q (q (q (q (q (q (q (w 0xba090c12103ad 0xdc0eb402f844a 0x50e008823a806f 0x50c2f380230095) (w 0x600f809d0002 0x1ea011ca5d00f5 0x4087409d8ec2 0x5366b087c4821f)) (q (w 0x43cf80630e39 0x4002879e82ab 0x2fe1ca80be82cb 0x6c405f8137092d) (w 0xe4c1f0821a826f 0x1b7c0264137826e 0x30e25f80c2809b 0x5ae3e2837b0f85))) (q (q (w 0x5c60d388c90369 0x2362e68cb10119 0x8a0b9c04d055a 0x38cc355854900a2) (w 0x37bc3d7879f009a 0x754000819d055a 0x7542a64023812a 0x2682011c2ad0046)) (q (w 0x1e7c3d780230486 0x16040b240238002 0x19220b2c71d00a3 0x5d6161830f1aba) (w 0x8c0b981650d55 0x37f4028824c8047 0x8e087871d0046 0x1460008039010d)))) (q (q (q (w 0x21e3dc83970061 0x1202ec05d0db9 0x12fc033410f8002 0x14406f817282cb) (w 0x43c04387c482ef 0x5cc35580010b02 0x5ca0bcc04d00a2 0x1c920b9c0511322)) (q (w 0x5cc38f873102ea 0x144026800102f2 0x1440ce804702ee 0x172051c0a302e7) (w 0x29400c84bf024a 0x28400087b7078e 0x236404a405d872e 0x160402e40a58022))) (q (q (w 0x144051809511b2 0xab402681731bfa 0x294000871f0002 0x5cc6fe82ad0002) (w 0x1760b980b0809b 0x3742011c023023e 0x174011804d0486 0x1bb407787308047)) (q (w 0x20ec026805102ca 0x43c398405d82e6 0x2542f3807b00ba 0x37f415680a30046) (w 0x11a011c04d02e6 0x8e01181731bfa 0x8c2bd809900a1 0x1cd403a840e8047))))) (q (q (q (q (w 0xe4011871b0e5a 0xe6405f40478002 0x401c80b4809b 0x11e2c0804680a3) (w 0xc7202ec4410f95 0x674355808d1bae 0x1e5c0008785008e 0x1604011879d04b6)) (q (w 0x117c3c1878511fe 0x96c01187970002 0x11543e0408d8afa 0x266023819d0002) (w 0x11c0ce831d04b5 0x2962ae87c08147 0x177409b84630d01 0xc74005806f0d16))) (q (q (w 0x1bc1d7825b033a 0x264005808d008e 0x28c2ee87448163 0xebc12d80990162) (w 0x2c046804700de 0x1e8c0b684788133 0x400580990026 0x11c046806f04b6)) (q (w 0x28e22a872c8133 0x9aa058c117008d 0x1cfc340847902da 0x96c000800b052a) (w 0x1aac023808d00de 0x2362c080b10132 0x160404cc0f90285 0x234023819d0002)))) (q (q (q (w 0x18c38d40478afa 0x11c01180010f0a 0xe40028082811b 0x8c00087850e36) (w 0x127413c4005808e 0x16407384a10742 0x1c7c07889051c5e 0x11c0008bb70f72)) (q (w 0x512058c7c5072e 0x195405240b5853a 0x153c01740a58002 0x55405880a4805f) (w 0x296000808d008e 0x1cb205fc6df0129 0x8405f85dd03aa 0x2340008047014a))) (q (q (w 0x2940108731190e 0x2360238001011a 0x43e28047010d 0x1e60008078810f) (w 0x1cc09d86610b79 0x8432a8039053a 0x178c13c80470002 0x1aac04380a100f2)) (q (w 0x841cb86550f82 0x1402380010072 0x246c3b04073811a 0x1cd448284a1096a) (w 0x10b439a86e504f2 0x23400287250e62 0x113a03cc073008e 0xc6398842d0062)))))) (q (q (q (q (q (w 0x75406f86150439 0x350c39b4087871e 0x1e401880870143 0x1cc38e871f0e4a) (w 0xc604680470002 0x11c00080210161 0x16018808d000a 0xc400280770e3d)) (q (w 0x239448240058002 0x23c402540318f16 0x401c80050022 0x117c169852e8097) (w 0x14000804b0046 0xe46f88050800b 0xe6002857b0002 0x12025c29b0009))) (q (q (w 0x18c04140518af6 0x11c01180010042 0x18c169878480c7 0xe2039c0230002) (w 0x1cc01c4077822e 0x7ec238886880e7 0xdd422284e50856 0x38c155869506e6)) (q (w 0x4bc095812d06da 0x67c07380eb024a 0x1d043cf80f10896 0x11c5db87b90f7a) (w 0x1ee203cc0010dba 0x1e42ee8bb700ca 0x43e0819d00e6 0xe4023804b00c6)))) (q (q (q (w 0x1941bc827880cb 0x40318bb70dba 0x11c02580730072 0x177406d80a08097) (w 0x438f871d00ee 0xe4025872d008e 0x6740258365000a 0x53c0a8404b8072)) (q (w 0x12e028804a80c7 0x12c0a1857b01f1 0x140008039033a 0x1c0c2b287fc800b) (w 0x12e049882c8073 0x11c0f980210e45 0x43db80230f12 0x161758001800a))) (q (q (w 0x13bc49184111765 0x4f419e866d024e 0x2c8400040218002 0xde0b780368047) (w 0x2023c3370001 0x50400040518632 0x1ce09f800080cb 0x203bc13d0001)) (q (w 0xbf400040798602 0x21e19880008107 0x2046c3050001 0xcf400040938612) (w 0x29618680008143 0x2058c2870001 0x35400040438086 0x3561998000817f))))) (q (q (q (q (w 0x206fc28b0001 0xcec00040e385f6 0x3c619c800081df 0x22fa07cc2ff0001) (w 0x14457410f800a 0x47e2308000822f 0x2093c5010001 0x2afc000412b8b5a)) (q (w 0x4be2d78000825b 0x209bcb710001 0x30d4000413b8b76 0x4fe52d8000827b) (w 0x20a0c2570001 0x191c00041518c5a 0x5b65dc800082ab 0x20b7ce150001))) (q (q (w 0x207c00040f781ee 0x5de35d800082e7 0x2081c1030001 0xdbc000417987b6) (w 0x436086800082fb 0x2088c1110001 0xcc000408b8116 0x44e08980008067)) (q (w 0x20bfc7750001 0x464000402b8056 0x60632780008233 0x20c4c2010001) (w 0x1ad4000418b883a 0x65e19680008327 0x20cdc2110001 0x2bc000405f80be)))) (q (q (q (w 0x2460488000815f 0x20c3c1870001 0x4d400041318262 0x160028138826b) (w 0x209ccdf50001 0x2154000419d8cda 0x6861548000833f 0x20d2c63f0001)) (q (w 0x13c0004027804e 0x60c68000809f 0x1e6c3ce82050df5 0x18d403c87c6831b) (w 0x30141fc8c1a836b 0x92c01d807901c6 0x3ec05f825b0086 0x72c3618054836f))) (q (q (w 0x6dc12580559b5a 0x2fc12d81b500f6 0x306a0dbc6ab01f6 0x38e1c785cd01c6) (w 0x1aac05f81b501e5 0x12841fc8a228373 0x3d403c8957180a 0x171c702803b03e2)) (q (w 0x4bc15e80e30372 0x6d403d81b71b76 0x1aac02180bf04b6 0xb1410f407981f6) (w 0x6d614e801b0b52 0x67a0dbc0690495 0x1284152839f0996 0x4bc110845104f6))))))) (q (q (q (q (q (q (w 0x1aac0db807b0496 0x6de03c825b01f6 0x15c0d382770435 0x20c0ef8057944a) (w 0xa74066826f0f8e 0x4d20dcc6ab0a12 0xc03283bd0c2e 0x1aac14e86150372)) (q (w 0xec317825b01f6 0xc43cb4135836e 0x1cd425384868063 0x5320dcc7310e5a) (w 0x24c253830f143e 0x6e438081250122 0xc603d862f0062 0x3bc1cf84a104f5))) (q (q (w 0x1aac11084510126 0x20c26586488123 0x6e603f8206829b 0xc4110814d0121) (w 0xec09a807b00be 0x3ec35581b70302 0xef2018c25b00f2 0xa740da85d30a1a)) (q (w 0x422048c5a90c2a 0x29c078c0f105c2 0xaac4f48003020a 0xe14e80930f8e) (w 0x184425089050071 0xc03b806500a2 0x18d42d4809101ba 0x3ec35580270036)))) (q (q (q (w 0x6e018825b00f2 0xe603d805501e5 0x3d43eb81b90571 0xacc0b5811680ab) (w 0x29e18782370832 0x152084c01b01e5 0x2ce4049826f014e 0x7c4229818505be)) (q (w 0x4242e38e050076 0x6c03d8dbb0072 0x6e03c825b0062 0xaf413d82db1891) (w 0x10c602819308a2 0x40420f4031817e 0x58401880f900ee 0x3ec00d825b0286))) (q (q (w 0xe8c34f8c048063 0x28a433980770232 0x2fc018811b16de 0x446dd845f0286) (w 0x324a018c25b0036 0x4402f80230882 0x110408a403980a6 0xe408d813f00ab)) (q (w 0x446dd80530062 0xb7402a40318036 0x14c02182bd01c6 0xdc0024039825e) (w 0x24c07880a4800b 0x1408d852f00ee 0x36ec018812f0072 0x1aac07d801b0022))))) (q (q (q (q (w 0x10b40708044800b 0x94058803a8037 0xde07781a08063 0x2aa01cc03100d5) (w 0x2c431a810d0036 0x1435580390066 0x10c16382bc8037 0xe6002801b05a2)) (q (w 0x7c33e823f0e85 0x48458a81ee8087 0x33c07280e1006e 0xc3c168804301d2) (w 0x234052811300e6 0xe412d82d102fa 0x25201bc0050036 0x11600280438062))) (q (q (w 0x14e0cf8ce11059 0x33c090815b0d89 0x1c2402980650272 0x177434687c10e5a) (w 0x7c01b8141008a 0x96c168817d021a 0xde002801b0072 0x85c067802b0165)) (q (w 0x192c08983510352 0x2c4095829502a2 0xb4401c817d006e 0x1400f86ab0036) (w 0x14018801f0132 0x12c3fe40058536 0x1cb42f280948037 0x358c0c1402b8e36)))) (q (q (q (w 0x72c2e387d7010a 0x53411040379c0a 0x75400240398b9a 0x1160738a76800b) (w 0x6cc09882a31bed 0x14e643871e8097 0x15600280c70939 0x17a03cc57b01f5)) (q (w 0x39c3c2812500aa 0x140af81fd0896 0x160405e87970f16 0x16c38d80fb00f2) (w 0x19c1bf807a80ab 0x2f43ca805518f6 0x15607d800500b6 0x1203cc2c100f5))) (q (q (w 0x13740b94085997a 0x295c065873d081a 0x2542ef807b08c6 0x31d40a28cbd01ce) (w 0x143c585fd017a 0x31ec2bd879d0f2e 0x16c38d80fb000a 0x19c03c409980aa)) (q (w 0x1543ce85fd017a 0x15602d80fb0132 0xb2010c021027d 0x32f44828e2f01ce) (w 0x321c002402d885a 0xd9c0a3819880b7 0x1eea033c8391b1a 0x1f143dc8bb700b2)))))) (q (q (q (q (q (w 0x15400f805280f3 0x1ee4016807880a7 0x27ac0f64079803e 0x15402d80788133) (w 0x2641d74079800a 0x371c027804d034e 0xb4401781a50492 0xbe1a080050d32)) (q (w 0x15401782d30101 0x326c04a402f80f2 0xbe0128079005e 0x111421f82d30dd9) (w 0xdac190814f102e 0x20ec3fb8757102e 0x1400f87c5047a 0x19c00f87c51b1a))) (q (q (w 0x1d5c3fb883b0f8a 0x7c0178079102e 0x1c7a017c00500aa 0x14c398404d80b6) (w 0x922017c005005e 0x15ec0174047808e 0x14e00f847e809f 0x3bc2b781590861)) (q (w 0x1b1416882c719ee 0x14c22d85dd0482 0x1402a804f005e 0x154027805306ae) (w 0x7dc116402f800a 0x3ac33a80a9038e 0x23c65e823d00c6 0x20b416986e906ae)))) (q (q (q (w 0x381c2ee874f101e 0x14c3f482ad08b6 0x14027802f004a 0x13c0f1402f80aa) (w 0x13c051402f805e 0x474012c02f004a 0x1604012402f80aa 0x3dc0058680809f)) (q (w 0xbc2ee804f0d16 0x154012806f000a 0x1d4027806a805f 0x960178055004a) (w 0x940a185df08b5 0x8c04383c4804b 0x138c19340238336 0x1e1423287b8805f))) (q (q (w 0x5fa027c6dd0e3e 0x32f40ae80e7024a 0x23c0128033000a 0x14e0128033000a) (w 0x1e2c02ac2630fe5 0x14bc027800480c7 0x36c0ba8026809f 0x332033c005004a)) (q (w 0xec030826f008a 0xe92022c025012a 0x15ec3fb40618312 0x224042878b175a) (w 0x13c2978005008a 0x9402d8026808b 0xf6012803c80d7 0x57a037c57b00d5))))) (q (q (q (q (w 0x1ec04485e718f6 0x14bc002804500de 0x72c04a4045809e 0x1f1c0bc888680f3) (w 0x14bc03740818556 0xa744e64099809e 0x1aac284808501ce 0x13c0338025008a)) (q (w 0x3b413140a38a5e 0x1b843c587f3014b 0x28e02280050146 0x28c44580671571) (w 0x19e022804f0a5e 0x373407681850129 0x28e01280cd000a 0x387406680ed1b99))) (q (q (w 0x28e01280050146 0x19c0518ab900f1 0x19e022804f0a5e 0x36ec03180890109) (w 0x1402280670112 0x1a44e640458a5e 0x554284803b044e 0x39c04a80250d56)) (q (w 0x26439681c3056e 0x11438d800512ba 0x1794037872c80c7 0x13c38d852f00c6) (w 0x5ec1184063808a 0x2eb44ae87310092 0x1c6c031808911b6 0x14297804f008a)))) (q (q (q (w 0x112021c043008b 0x37ea027c52f00a6 0x303431a4063990e 0x19e012806b0162) (w 0x1c9c10e84a90135 0x13c369871f00ce 0x114019852f0086 0x7c43a84043804a)) (q (w 0x13e2e38094808b 0x1f0407685e504c5 0x19e38f86dd0f0a 0x1a63c280a50f81) (w 0x1bb441c8ca50711 0x27c3e4406f8f2e 0x321c36e87850f82 0x1604021407980f6))) (q (q (w 0xcc03380048133 0x19e01280430816 0x264355838f0c29 0x1a436e409b804a) (w 0xcc44580050e3e 0x321c01280430816 0x9c04c809b000a 0x1a6021857d004a)) (q (w 0xb8c2bb84a100d9 0xe44648b2f0992 0x1aac023838f0442 0x10c20580330132) (w 0x1e4037406d804a 0x1ec002809900da 0x10c205803300d2 0x15f40214069804a))))))))) (q (q (q (q (q (q (q (w 0x8aa034c52f00d2 0x179c0028bad1b5a 0x10940df86e680db 0x6c41d8863907c2) (w 0x62c31a8c2100a2 0x942058033053a 0x1b4027406f8016 0x1bc03d8dbb00ce)) (q (w 0x10c20580330d56 0x15f404c8069004a 0x264033406d8086 0x1a4355809080cf) (w 0x102c019806d0132 0x8aa03cc0250086 0x222c002809b81b2 0x13c012840b0066))) (q (q (w 0x19c034807900f6 0xcc03680991116 0x257401280430816 0xcc03680991116) (w 0x1a401280430816 0xd740b640338a5e 0x18e44eb81290a8a 0x124c4ef83d1020a)) (q (w 0x273414884c710b2 0xa740328c210322 0x7c04081110042 0xed4002804b0b6e) (w 0x17c06a803d02ee 0xf601280330af6 0x277c03e8639016d 0xd7c02883690522)))) (q (q (q (w 0x1940c88c210092 0xa7406686150c6a 0x62c00f80810042 0x2b42db805f0a12) (w 0x94019808b01aa 0x1401e86990d56 0x1465e80548043 0x212021c0ed007b)) (q (w 0x8a4040404b81da 0x156019801f004a 0x1ec62885e70081 0x3b4019801f00aa) (w 0x9405a404b8096 0x1ea02ac005011e 0xcc00f805500b2 0x1b843768005011e))) (q (q (w 0x3082025c57b0096 0x7c088829d17ee 0x1c9401280050066 0x1b4c019801f0296) (w 0x1562bd87310e4a 0x142fa80cd00f5 0x12c3c586d9004a 0x12e019801f00aa)) (q (w 0xa7430a85f71841 0x9402ac18b003e 0x180c019804b0d56 0x1660028033003e) (w 0x1aac01280550065 0x19e0f5882c80ab 0x1643708ab90085 0x1660258033003e))))) (q (q (q (q (w 0x1ec0448dbb0039 0x1cec3c5879300aa 0xcc025801f00b2 0x7c015401d804a) (w 0x12c00e8e050066 0x334301401d8042 0x244022880c8057 0x1aac01281850bfe)) (q (w 0x2540198017003e 0xac019801f1116 0x12c0028021004a 0xae019801f003a) (w 0xac37080430f15 0x7c00e804b1116 0x12c445895d0066 0xcc00f8021003a))) (q (q (w 0x1ba010c581003b 0xae019805f0d56 0x222c0028cf90571 0x39c1378167003e) (w 0x142406a829d00ae 0x94019805f0d56 0xa7461084a10076 0x7c02f86ab0316)) (q (w 0x8401581770b66 0xcc00e80250afa 0x1413381308087 0x10c04a40458066) (w 0x84015801f1116 0x1e6a021c01d0066 0x128402187931566 0x16cc02283f91842)))) (q (q (q (w 0x1aac0c5802b02ee 0x9402f857d004e 0x8400e8033003e 0x10e1378a768057) (w 0x3b4137836100cd 0x18bc702803b030a 0x1160158021000a 0x1bc6dd404b812a)) (q (w 0x1aac00f804b00ab 0x13c0108033003a 0x154019802b003e 0x74019801f0d56) (w 0x84125801d8042 0x860228033003e 0x12022c197000d 0x33429b404b84c6))) (q (q (w 0x159426e86fb027a 0x1e6c3ce84b506ea 0x74010871b0db2 0xcc00f80250056) (w 0x392c0128000803b 0x6019801d1c46 0x763dc83f31715 0xf2010c2d30001)) (q (w 0x2e403d402b81ea 0xb8427580608067 0x11c038838f03a6 0x1f1201ec001004a) (w 0x10cc194401d803a 0x103425284a3064a 0x3d40208c0912ea 0x740b2807b11b2)))))) (q (q (q (q (q (w 0xf43e583f30bfe 0x17a400080250f8a 0x762bd86ff0f86 0x1dc01283c70031) (w 0x1f0c01e805c8083 0x7402088d90af6 0x1ec07a81da803b 0xe3c2e6861504de)) (q (w 0x1f040e186ab004a 0x11bc0624047800a 0x30244ba83bf0866 0xfcc2ff8565170a) (w 0x943e280470f96 0x11e37f87c30bd2 0x8841cf84c30399 0x9409780010092))) (q (q (w 0x39c07a809c80ab 0x1f2c2b2804b0942 0x9437f804700aa 0x11e3e08a3f0d56) (w 0x39c07a82ab00f5 0x11c03b804b00b3 0x9400e8a3f0f82 0x11e0ab8004803b)) (q (w 0x195c72189750ff9 0xa7401380470fea 0xf4000802502ca 0x160407a81e4804f) (w 0x179c04a803d000a 0x9e2bd802700f6 0x1465e85810395 0x142f3822b007a)))) (q (q (q (w 0x1ec012807700b2 0x9e2bd80270082 0xe406880590085 0x1aac01285cd0442) (w 0x4b41fb84f48087 0xa740b180478216 0x9406e80010b3e 0x18bc0338033015e)) (q (w 0x9c02180050d56 0x18d402380508067 0x42cf829d0186 0x3cc023c02501ba) (w 0x9c02186ab0066 0x72c30687fc8067 0x137404b8cbd1ca2 0x185400c89e90b66))) (q (q (w 0x3740028001053a 0x19a00cc0250d56 0x36ec04a800504c6 0xcc03b80590032) (w 0x6601380250086 0x144005863d0005 0x30c31a8047021e 0x37409780010b3e)) (q (w 0xaa001c0250d56 0xc03d8dbb0afa 0x9c355801900aa 0x16043c54003803a) (w 0x31d200cc005197a 0x6424288610b02 0x1ec01e85c7012a 0x1e142bd8025019a))))) (q (q (q (q (w 0xd45a981948033 0xea401f80d70246 0x5c4014813b0986 0x37c150878b0016) (w 0x1734110803902ea 0x1437d802f0f3a 0x3743ca87850002 0x763cb80250d56)) (q (w 0x9e05084ef0c91 0x74013837b0f39 0x3346dd87950f2e 0x154c3b6401d804a) (w 0x9411081cd0986 0x36ec00e804f0002 0xc06680190d56 0x10437a4003804a))) (q (q (w 0x1cdc1bd802f11b6 0x1cbc38f8731007a 0x1cc200cc57b0006 0x1241ad401d809a) (w 0x1cb42f2801d12ba 0xe001871b0032 0x140d5802d0f71 0x2ec03d4019804a)) (q (w 0x24243e487c50032 0x321c04287f68033 0x1ec2c080f5000a 0x66001801900d6) (w 0x33403d85810429 0x64001879b004a 0x5243e440198af6 0x1640418056803b)))) (q (q (q (w 0x222c53b402781ce 0x1aac012863504de 0x18d4284829d004e 0x6400186ab004a) (w 0x524025882a804f 0x9c03d80f51116 0x112a013c0030032 0x1e2c1ba84171182)) (q (w 0x643c9800518f6 0x9406688e500f6 0xe32014c003004e 0xa4013878500b6) (w 0x3d404d801c804f 0x24403d804f000a 0x222c3558025004e 0x1200cc0030032))) (q (q (w 0xec137827100c6 0x1c7c21a871b000a 0x6439a871b11e6 0x30409340038006) (w 0x94058800101fe 0x7602980028033 0x8401880190191 0x4fa001c003003a)) (q (w 0x66277851d020e 0x140d780a100ee 0x760018b6f0236 0x2dbc00280a10031) (w 0x66001811b00ee 0x117c2f3801d0129 0x257200ec0030286 0x117c2f3801d0032))))))) (q (q (q (q (q (w 0xfba00cc0030286 0x50c00085d905a6 0xc404a80190006 0x14404640038032) (w 0x4da00cc0250266 0x17c01280650c7a 0x2d6400c401d8006 0x14088829d003a)) (q (w 0x17c01280d50002 0x3f402840198006 0xa7400e863500ae 0x9428480d50002) (w 0x76355800300be 0x160400e40198032 0xb7c00040198032 0x64c006401d8006))) (q (q (w 0x36001802500ca 0x3400a80d30089 0x9400282db02de 0x740008003031e) (w 0x3600281110032 0x68c1de84dd0819 0x4414e809116b2 0x44400c801f0002)) (q (w 0x15ec0068b15000a 0x4600e80250006 0x1ec00c80370129 0x56001801f1112) (w 0x222400a844102d1 0x5c006801d0022 0x4600c8003003e 0x5c00684410035)))) (q (q (q (w 0x1aac00e80911116 0x7c00c80250022 0x41c0a9400d8006 0x40c780050126) (w 0x2008c003010e 0x6d200ac00305aa 0x7c012801d1322 0x6e00580190006)) (q (w 0x1c0433e4021801a 0x14081812500e6 0x540034025804a 0xc0c782db02de) (w 0x3400580250002 0x84001801f00f6 0x1dc26e8010800f 0x1c3cd818d0ee2))) (q (q (w 0x7c00e807b0032 0x8a003c0210006 0x60008003031e 0x4189837b1925) (w 0x744448017000e 0xc00c801f0042 0x36b440d85c68003 0x146b48e0500ce)) (q (w 0x36ec04a8003003e 0x6c00080190b02 0x15f4001801f001a 0xe1c38001801a) (w 0x2002c0090001 0xe040004007870a 0x2e00780008013 0x2006c0130001))))) (q (q (q (q (w 0x97c0a2400f8706 0x1400384db00ee 0xa5c007800b001a 0x3439186850f9e) (w 0x754000800b000a 0x179408f87888023 0x400180070bba 0x3d424f87d28007)) (q (w 0x49412f828501ce 0xc426d819d0f12 0x4004800702c6 0x3c005800d000a) (w 0x443ed8003012a 0x112a008c0010e46 0x136c092807704be 0x2c00680050f9e))) (q (q (w 0x1c8c0008007001e 0xa6c00840138002 0x1dc12f815c8023 0x3400284db024a) (w 0x56003800f0016 0x1c02008c0130021 0x136c02f8125030e 0x120403a878902c6)) (q (w 0x3c00380050002 0x16008800d0016 0x1e00080150e45 0x40a181ad0885) (w 0xc00280948017 0x109c2c087db0016 0x1c8c003807f084a 0x3c00480110002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h48 h79 h92 h95 h109 h111 h112 h117 h123 h125 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4117,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1071 u117 117),(R u98 Z1944 98),(R u63 Z3128 63)⟩,⟨Z305,Z1267,Z2170,Z3633⟩,⟨Z554,Z1490,(R u63 Z2402 63),Z3948⟩,⟨Z794,(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2849 119) 127),Z4033⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),(R u119 Z1996 119),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z351 u79 79),(R u82 Z1322 82),Z2223,Z3823⟩,⟨(R u92 Z611 92),Z1515,(R u34 (R u18 Z2561 18) 34),(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R Z2938 u185 185),Z4051⟩⟩,⟨⟨⟨Z184,Z4167,Z184,Z184⟩,Z1190,Z2047,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),Z2265,Z3907⟩,⟨(R u109 Z664 109),Z1539,Z2636,Z3987⟩,⟨Z934,(R u34 Z1814 34),Z2995,Z4073⟩⟩,⟨⟨(R u65 Z238 65),Z1224,(R u109 Z2102 109),Z3352⟩,⟨Z498,(R u92 Z1440 92),(R u48 Z2343 48),Z3928⟩,⟨Z777,(R u63 Z1571 63),(R (R Z2726 u55 55) u181 181),Z4014⟩,⟨(R u18 Z974 18),(R u109 Z1880 109),(R u63 Z3031 63),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4121,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,Z1955,Z3177⟩,⟨Z314,Z1277,(R Z2193 u171 171),Z3644⟩,⟨(R Z561 u79 79),(R (R Z1497 u95 95) u125 125),(R (R u48 Z2458 48) u176 176),Z3955⟩,⟨Z814,(R u34 Z1715 34),Z2859,Z4037⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1153 u55 55) u151 151),(R u48 Z2013 48),(R u63 Z3233 63)⟩,⟨(R Z378 u136 136),(R u92 (R u82 Z1329 82) 92),(R u48 Z2230 48),Z3866⟩,⟨Z620,Z1521,(R u98 (R u82 Z2587 82) 98),(R Z3973 u79 79)⟩,⟨(R u82 Z902 82),Z1779,(R (R Z2959 u123 123) u125 125),Z4058⟩⟩,⟨⟨(R Z193 u66 66),Z1200,(R Z2059 u112 112),(R u63 Z3271 63)⟩,⟨(R u65 Z440 65),(R u92 Z1425 92),(R u109 Z2307 109),Z3914⟩,⟨Z701,Z1545,Z2652,Z3995⟩,⟨Z948,(R u98 Z1829 98),Z3004,Z4077⟩⟩,⟨⟨Z275,Z1229,Z2114,Z3447⟩,⟨Z513,(R u92 Z1446 92),(R u109 Z2362 109),Z3934⟩,⟨(R u48 Z781 48),(R (R Z1628 u28 28) u160 160),Z2757,Z4019⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1905,Z3071,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),(R (R Z1979 u55 55) u167 167),(R Z3200 u190 190)⟩,⟨Z329,Z1285,Z2200,Z3703⟩,⟨Z574,Z1501,Z2488,Z3959⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1732 98),(R u119 Z2889 119),Z4043⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4159 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1168 119),Z2021,(R u63 Z3239 63)⟩,⟨Z399,(R (R Z1362 u28 28) u155 155),(R u48 Z2240 48),(R Z3897 u79 79)⟩,⟨(R Z640 u45 45),Z1529,(R (R Z2619 u55 55) u179 179),(R Z3977 u79 79)⟩,⟨(R u82 Z909 82),Z1790,(R (R Z2964 u123 123) u125 125),Z4062⟩⟩,⟨⟨(R u1 Z212 1),Z1212,Z2064,Z3317⟩,⟨(R u65 Z447 65),(R u92 Z1429 92),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3918⟩,⟨Z720,Z1552,Z2682,Z4006⟩,⟨Z960,(R u98 Z1839 98),Z3016,Z4081⟩⟩,⟨⟨Z287,Z1236,(R u34 Z2134 34),Z3495⟩,⟨Z522,Z1457,Z2374,Z3938⟩,⟨Z785,(R (R Z1632 u28 28) u160 160),Z2795,Z4023⟩,⟨Z1023,(R u34 Z1916 34),(R (R Z3096 u28 28) u188 188),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1114 82),Z1985,Z3223⟩,⟨Z342,(R u18 Z1297 18),(R Z2218 u111 111),Z3794⟩,⟨(R u92 Z605 92),Z1509,(R Z2539 u117 117),(R Z3963 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2919,Z4047⟩⟩,⟨⟨⟨Z172,Z4163,Z172,Z172⟩,Z1184,(R u48 Z2031 48),(R u63 Z3246 63)⟩,⟨Z403,(R Z1367 u155 155),Z2253,Z3902⟩,⟨Z652,Z1534,(R u119 Z2626 119),Z3982⟩,⟨(R u82 (R Z916 u66 66) 82),Z1796,Z2989,Z4067⟩⟩,⟨⟨(R u65 Z231 65),Z1216,Z2093,Z3324⟩,⟨Z455,(R u92 Z1436 92),(R (R u109 Z2327 109) u125 125),Z3923⟩,⟨(R Z746 u143 143),(R u63 Z1563 63),Z2697,Z4010⟩,⟨Z965,Z1852,(R u63 Z3024 63),Z4091⟩⟩,⟨⟨(R Z295 u66 66),Z1254,(R u98 Z2154 98),Z3602⟩,⟨Z542,(R Z1473 u157 157),(R u63 (R u48 Z2390 48) 63),Z3943⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1663 1) 34),(R Z2802 u117 117),(R Z4029 u117 117)⟩,⟨Z1051,(R u98 Z1937 98),(R u92 Z3117 92),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u117 117),(R u98 Z1948 98),(R u63 Z3135 63)⟩,⟨Z308,Z1268,Z2179,Z3637⟩,⟨Z558,(R Z1494 u95 95),(R u48 Z2448 48),Z3949⟩,⟨(R u48 Z795 48),(R u98 (R u65 Z1692 65) 98),(R u127 (R u119 Z2850 119) 127),Z4034⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1126,(R u119 Z2000 119),(R Z3228 u125 125)⟩,⟨(R Z352 u79 79),(R u82 Z1323 82),(R u48 Z2224 48),Z3847⟩,⟨Z613,Z1516,(R u98 (R u82 Z2577 82) 98),(R Z3968 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2946,Z4052⟩⟩,⟨⟨Z185,Z1191,Z2053,(R u63 Z3268 63)⟩,⟨(R u1 Z423 1),(R u92 Z1421 92),Z2269,Z3911⟩,⟨(R Z665 u79 79),Z1540,(R u119 Z2639 119),Z3988⟩,⟨Z935,(R u98 Z1826 98),Z2997,(R Z4074 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1225,(R u109 Z2103 109),Z3353⟩,⟨(R Z509 u66 66),(R u92 Z1441 92),(R u48 Z2345 48),Z3929⟩,⟨Z778,(R u63 Z1572 63),Z2753,Z4016⟩,⟨(R u82 Z997 82),(R u109 Z1887 109),(R u63 Z3035 63),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),Z1958,Z3194⟩,⟨Z317,Z1280,(R Z2195 u171 171),Z3651⟩,⟨(R Z563 u79 79),(R Z1498 u125 125),(R (R u48 Z2459 48) u176 176),(R Z3956 u117 117)⟩,⟨Z815,(R u34 (R Z1729 u2 2) 34),Z2871,Z4038⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u55 55) u151 151),(R u48 Z2016 48),(R u63 Z3235 63)⟩,⟨Z381,(R u82 Z1332 82),Z2233,Z3868⟩,⟨Z621,Z1525,Z2594,(R Z3974 u79 79)⟩,⟨(R u82 Z903 82),Z1780,(R (R Z2960 u123 123) u125 125),Z4059⟩⟩,⟨⟨Z194,Z1202,(R Z2061 u112 112),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u65 Z441 65),(R u92 Z1426 92),(R u109 Z2309 109),Z3915⟩,⟨Z713,Z1546,Z2673,Z3996⟩,⟨Z949,(R u98 Z1836 98),Z3010,Z4078⟩⟩,⟨⟨Z276,Z1230,(R u34 Z2119 34),Z3488⟩,⟨Z517,Z1447,(R u109 Z2363 109),(R Z3935 u117 117)⟩,⟨Z782,(R (R Z1629 u28 28) u160 160),Z2779,Z4020⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u34 Z1906 34),(R Z3092 u188 188),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4143 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1108 82),(R (R Z1982 u55 55) u167 167),(R Z3201 u190 190)⟩,⟨Z330,Z1286,Z2205,Z3706⟩,⟨(R u92 Z594 92),Z1503,Z2499,Z3960⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1735 98),Z2897,Z4044⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4160 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 Z1171 119),(R u48 Z2025 48),(R u63 Z3240 63)⟩,⟨Z400,(R (R Z1363 u28 28) u155 155),(R u48 Z2241 48),Z3899⟩,⟨(R Z643 u45 45),Z1530,(R (R Z2620 u55 55) u179 179),(R Z3978 u79 79)⟩,⟨(R u82 Z910 82),Z1792,Z2965,Z4063⟩⟩,⟨⟨(R u65 Z221 65),Z1213,(R Z2086 u45 45),Z3318⟩,⟨(R u65 Z449 65),(R u92 Z1430 92),(R (R u109 Z2324 109) u111 111),(R Z3919 u79 79)⟩,⟨Z721,(R u63 Z1557 63),Z2690,(R Z4007 u117 117)⟩,⟨Z961,(R u98 Z1840 98),Z3017,Z4082⟩⟩,⟨⟨Z288,Z1242,(R u98 Z2145 98),Z3496⟩,⟨Z525,(R Z1469 u157 157),Z2375,Z3939⟩,⟨(R u48 Z786 48),(R u92 Z1644 92),Z2799,Z4026⟩,⟨Z1027,(R u34 Z1922 34),Z3111,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4147,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),(R u119 Z1987 119),(R (R Z3224 u125 125) u128 128)⟩,⟨Z345,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3799⟩,⟨(R u92 Z607 92),Z1510,Z2541,(R Z3964 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R Z2933 u185 185),Z4048⟩⟩,⟨⟨⟨Z173,Z4164,Z173,Z173⟩,Z1186,Z2041,(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z404,(R u92 Z1369 92),Z2257,Z3903⟩,⟨(R u109 Z653 109),Z1535,(R u119 Z2627 119),Z3983⟩,⟨Z917,Z1799,Z2991,Z4068⟩⟩,⟨⟨(R u65 Z232 65),Z1217,Z2094,Z3325⟩,⟨Z486,(R u92 Z1437 92),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3924⟩,⟨(R Z747 u143 143),(R u63 Z1566 63),Z2699,Z4011⟩,⟨Z966,Z1855,(R u63 Z3025 63),Z4092⟩⟩,⟨⟨(R Z296 u66 66),Z1260,(R u98 Z2157 98),Z3603⟩,⟨Z546,Z1478,(R u63 (R u48 Z2392 48) 63),Z3944⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2837 119) 127),Z4030⟩,⟨Z1052,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4119 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u117 117),(R u98 Z1949 98),(R u63 Z3137 63)⟩,⟨Z309,Z1273,Z2180,Z3639⟩,⟨(R Z559 u79 79),(R (R Z1495 u95 95) u125 125),(R (R u48 Z2456 48) u176 176),Z3950⟩,⟨(R u48 Z796 48),(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2852 119) 127),Z4035⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4153 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R Z2006 u111 111),(R Z3229 u128 128)⟩,⟨Z353,(R u92 (R u82 Z1325 82) 92),(R u48 Z2228 48),Z3848⟩,⟨Z618,Z1519,(R u98 (R u82 Z2583 82) 98),(R Z3969 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1768,Z2947,Z4053⟩⟩,⟨⟨Z186,Z1192,Z2056,(R u63 Z3269 63)⟩,⟨(R u1 Z424 1),(R u92 Z1423 92),(R Z2271 u112 112),Z3912⟩,⟨Z671,Z1541,(R Z2644 u123 123),Z3992⟩,⟨Z936,(R u98 Z1827 98),Z2998,Z4075⟩⟩,⟨⟨Z244,Z1227,Z2106,Z3375⟩,⟨(R Z510 u66 66),(R u92 Z1442 92),(R Z2354 u45 45),Z3932⟩,⟨Z779,(R u63 Z1573 63),Z2755,Z4017⟩,⟨(R u92 (R u82 Z998 82) 92),(R u109 Z1893 109),(R u63 Z3036 63),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4123,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1093 18),Z1959,(R Z3198 u190 190)⟩,⟨Z318,Z1282,(R Z2196 u171 171),Z3665⟩,⟨(R Z564 u79 79),(R (R Z1499 u95 95) u125 125),(R (R u48 Z2460 48) u176 176),Z3957⟩,⟨Z817,(R u98 Z1730 98),(R u119 Z2886 119),Z4039⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1155 u55 55) u151 151),(R u48 Z2019 48),(R u63 Z3236 63)⟩,⟨Z394,Z1341,(R u48 Z2235 48),Z3895⟩,⟨Z630,Z1527,(R (R Z2615 u55 55) u179 179),(R Z3975 u79 79)⟩,⟨(R u82 Z906 82),Z1781,(R (R Z2961 u123 123) u125 125),(R Z4060 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1210,(R Z2062 u112 112),(R u63 Z3273 63)⟩,⟨(R u65 Z443 65),(R u92 Z1427 92),(R u109 Z2311 109),Z3916⟩,⟨Z718,Z1547,Z2678,Z4002⟩,⟨Z951,(R u98 Z1837 98),Z3013,Z4079⟩⟩,⟨⟨Z277,Z1231,(R u34 Z2122 34),Z3491⟩,⟨Z518,Z1455,(R u109 Z2364 109),Z3936⟩,⟨Z783,(R Z1630 u160 160),Z2793,Z4021⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u34 Z1910 34),(R (R Z3093 u28 28) u188 188),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4144 u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1109 82),(R (R Z1983 u55 55) u167 167),Z3220⟩,⟨Z332,Z1287,Z2211,Z3742⟩,⟨(R u92 Z597 92),Z1504,(R Z2537 u117 117),(R Z3961 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1736 98),(R Z2911 u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z139,(R Z4161 u117 117),Z139,Z139⟩,(R Z1176 u95 95),(R u48 Z2026 48),(R u63 Z3242 63)⟩,⟨Z401,(R (R Z1364 u28 28) u155 155),(R u48 Z2242 48),Z3900⟩,⟨Z650,Z1532,(R u119 Z2621 119),(R Z3979 u79 79)⟩,⟨(R u82 Z912 82),Z1793,Z2966,Z4064⟩⟩,⟨⟨(R u65 Z226 65),Z1214,(R Z2089 u45 45),Z3319⟩,⟨(R u65 Z450 65),(R u92 Z1432 92),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3921⟩,⟨Z722,(R u63 Z1560 63),Z2691,(R Z4008 u117 117)⟩,⟨Z963,(R u98 Z1841 98),(R u63 Z3019 63),Z4088⟩⟩,⟨⟨Z289,Z1247,(R u98 Z2148 98),Z3506⟩,⟨Z531,(R Z1470 u157 157),(R Z2381 u112 112),(R Z3940 u79 79)⟩,⟨(R u48 Z787 48),(R u92 Z1649 92),(R Z2800 u117 117),Z4027⟩,⟨Z1038,(R u98 Z1932 98),(R u92 Z3112 92),(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4148,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),(R u119 Z1990 119),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z347 u79 79),(R u92 (R u82 Z1316 82) 92),(R (R Z2221 u111 111) u123 123),Z3800⟩,⟨(R u92 Z608 92),Z1512,(R u34 (R u18 Z2557 18) 34),(R Z3965 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),(R Z2934 u185 185),Z4049⟩⟩,⟨⟨⟨Z174,Z4165,Z174,Z174⟩,Z1187,Z2043,(R u63 Z3265 63)⟩,⟨Z405,(R u92 Z1370 92),Z2258,Z3905⟩,⟨(R u109 Z654 109),Z1536,(R u119 Z2632 119),Z3984⟩,⟨Z922,(R u34 Z1802 34),Z2992,Z4071⟩⟩,⟨⟨(R u65 Z233 65),Z1222,(R u109 Z2096 109),Z3327⟩,⟨Z489,(R u92 Z1438 92),Z2329,Z3925⟩,⟨(R Z748 u143 143),(R u63 Z1568 63),(R (R Z2721 u55 55) u181 181),Z4012⟩,⟨Z967,Z1868,(R u63 Z3029 63),(R Z4093 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1262,(R u98 Z2160 98),Z3613⟩,⟨Z547,Z1479,(R u63 Z2399 63),Z3945⟩,⟨(R u48 Z792 48),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2840 119) 127),Z4031⟩,⟨Z1057,(R u98 Z1942 98),(R u63 Z3125 63),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1075 u117 117),(R u98 Z1950 98),(R u63 Z3139 63)⟩,⟨Z310,Z1274,(R Z2191 u171 171),Z3641⟩,⟨(R Z560 u79 79),(R (R Z1496 u95 95) u125 125),(R (R u48 Z2457 48) u176 176),Z3954⟩,⟨(R u48 Z797 48),(R u98 (R u65 Z1695 65) 98),(R u119 (R Z2855 u117 117) 119),Z4036⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u55 55) u151 151),Z2011,(R u63 Z3232 63)⟩,⟨(R Z377 u136 136),(R u92 (R u82 Z1328 82) 92),(R u48 Z2229 48),Z3854⟩,⟨Z619,Z1520,(R u98 (R u82 Z2586 82) 98),(R Z3970 u79 79)⟩,⟨(R u82 Z901 82),Z1777,Z2948,Z4054⟩⟩,⟨⟨(R Z191 u66 66),Z1197,(R Z2058 u112 112),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u1 Z426 1),(R u92 Z1424 92),(R Z2275 u112 112),(R Z3913 u117 117)⟩,⟨Z680,Z1542,Z2647,Z3994⟩,⟨Z941,(R u98 Z1828 98),Z3003,Z4076⟩⟩,⟨⟨(R Z272 u2 2),Z1228,(R u109 Z2109 109),Z3445⟩,⟨Z512,(R u92 Z1444 92),(R u109 Z2361 109),Z3933⟩,⟨Z780,Z1606,Z2756,Z4018⟩,⟨(R u82 Z999 82),(R Z1901 u117 117),(R u63 Z3037 63),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4141,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1103 82),Z1965,(R Z3199 u190 190)⟩,⟨Z320,Z1283,Z2198,Z3670⟩,⟨Z565,Z1500,(R (R u48 Z2461 48) u176 176),Z3958⟩,⟨Z820,(R u98 Z1731 98),(R u119 Z2888 119),Z4042⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4158 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1159 119),(R u48 Z2020 48),(R u63 Z3237 63)⟩,⟨Z395,Z1356,(R u48 Z2236 48),Z3896⟩,⟨Z632,Z1528,(R (R Z2616 u55 55) u179 179),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u82 Z907 82),Z1789,(R Z2963 u125 125),Z4061⟩⟩,⟨⟨(R u1 Z207 1),Z1211,(R Z2063 u112 112),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z446 65),(R u92 Z1428 92),(R u109 Z2320 109),Z3917⟩,⟨Z719,Z1548,Z2681,Z4005⟩,⟨Z953,(R u98 Z1838 98),Z3015,Z4080⟩⟩,⟨⟨Z281,Z1235,(R u34 Z2131 34),Z3493⟩,⟨Z519,Z1456,(R u109 Z2365 109),Z3937⟩,⟨(R u48 Z784 48),(R (R Z1631 u28 28) u160 160),Z2794,Z4022⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),(R (R Z3094 u28 28) u188 188),Z4103⟩⟩⟩,⟨⟨⟨⟨Z88,Z4145,Z88,Z88⟩,(R u82 Z1113 82),(R (R Z1984 u55 55) u167 167),Z3222⟩,⟨Z333,Z1288,(R (R Z2217 u111 111) u123 123),Z3756⟩,⟨Z598,Z1507,Z2538,(R Z3962 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1737 98),Z2912,Z4046⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4162,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1182,(R u48 Z2029 48),(R u63 Z3243 63)⟩,⟨Z402,(R (R Z1366 u28 28) u155 155),Z2252,Z3901⟩,⟨(R u109 Z651 109),Z1533,Z2623,(R Z3980 u79 79)⟩,⟨(R u82 Z914 82),Z1795,Z2972,Z4066⟩⟩,⟨⟨(R u65 Z227 65),Z1215,(R u109 Z2091 109),Z3321⟩,⟨(R u65 Z452 65),(R u92 Z1433 92),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3922⟩,⟨Z723,(R u63 Z1562 63),Z2696,Z4009⟩,⟨Z964,Z1850,(R u63 Z3023 63),Z4090⟩⟩,⟨⟨Z293,Z1248,(R u98 Z2151 98),Z3559⟩,⟨Z541,(R Z1471 u157 157),(R u63 (R u48 Z2388 48) 63),Z3942⟩,⟨Z789,(R (R Z1656 u95 95) u128 128),(R Z2801 u117 117),Z4028⟩,⟨Z1039,(R u98 Z1936 98),(R u92 Z3113 92),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1120 82),(R u119 Z1994 119),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z350 u79 79),(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3817⟩,⟨(R u92 Z610 92),Z1513,(R u34 (R u18 Z2560 18) 34),(R Z3966 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R Z1745 u66 66) 98),(R Z2935 u185 185),Z4050⟩⟩,⟨⟨⟨Z176,Z4166,Z176,Z176⟩,Z1189,Z2044,(R u63 Z3266 63)⟩,⟨(R u1 Z417 1),(R u92 Z1375 92),Z2259,Z3906⟩,⟨(R u109 Z663 109),Z1538,(R u119 Z2633 119),Z3986⟩,⟨Z924,(R u34 Z1810 34),Z2994,Z4072⟩⟩,⟨⟨(R u65 Z237 65),Z1223,(R u109 Z2097 109),Z3328⟩,⟨Z497,(R u92 Z1439 92),(R u48 Z2341 48),Z3927⟩,⟨(R Z749 u143 143),(R u63 Z1569 63),(R (R Z2722 u55 55) u181 181),Z4013⟩,⟨(R u18 Z973 18),(R Z1874 u45 45),(R u63 Z3030 63),(R Z4094 u117 117)⟩⟩,⟨⟨Z300,Z1265,(R u98 Z2161 98),Z3632⟩,⟨Z548,Z1481,(R u63 Z2401 63),Z3946⟩,⟨(R u48 Z793 48),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2841 119) 127),Z4032⟩,⟨Z1063,(R u98 Z1943 98),(R u63 Z3126 63),Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
