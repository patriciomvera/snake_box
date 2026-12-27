import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 279253966913945622) (lf 7449960495) (lf 141838208024582)) (node (lf 12013756563) (lf 14027399305) (lf 8255332411) (lf 12013756563)) (node (lf 720663361889681550) (lf 423386749323591702) (lf 133051511095326) (lf 720663361889681550)) (node (lf 129205167055019) (lf 4722803383716452892704) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 110511187370119) (lf 1116994424628740264) (lf 1085497268139327664) (lf 110511187370119)) (node (lf 87421443301523) (lf 14832771277) (lf 1056831) (lf 87421443301523)) (node (lf 88521357631641) (lf 136903762043093) (lf 1753174) (lf 88521357631641)) (node (lf 4058562945784431853582) (lf 16242262243) (lf 4058562945784431853582) (lf 4058562945784431853582))) (node (node (lf 95118293082253) (lf 12685107373) (lf 1099011914909499570) (lf 95118293082253)) (node (lf 7969714099905612644488) (lf 123709085556881) (lf 3309861) (lf 7969714099905612644488)) (node (lf 1368103) (lf 14832787659) (lf 131956831289446) (lf 1368103)) (node (lf 132503030849705) (lf 136905372803273) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 2951695242168969052168) (lf 1630279) (lf 1892567) (lf 2951695242168969052168)) (node (lf 102815008776331) (lf 14430134419) (lf 123154966773776) (lf 102815008776331)) (node (lf 12416524455) (lf 1810589) (lf 12416524455) (lf 12416524455)) (node (lf 133603213631667) (lf 1941613) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 9799024774) (lf 12416639155) (lf 1974385) (lf 9799024774)) (node (lf 86321931657363) (lf 8560262142083443769480) (lf 16443613373) (lf 86321931657363)) (node (lf 87421510402190) (lf 14564384967) (lf 131953073193006) (lf 87421510402190)) (node (lf 1053944579064430763) (lf 123709823844560) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 900812294652502150) (lf 4501284809600976371738) (lf 67627683307571) (lf 900812294652502150)) (node (lf 100615582834823) (lf 15906480269) (lf 909375) (lf 100615582834823)) (node (lf 123705863954585) (lf 123709622509721) (lf 1966192) (lf 123705863954585)) (node (lf 97318524477583) (lf 495453140528185382) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 3154255887) (lf 851282596235411612) (lf 16443662517) (lf 3154255887)) (node (lf 1269787) (lf 132505178546321) (lf 3342667) (lf 1269787)) (node (lf 96218610196615) (lf 14765670602) (lf 133056611369066) (lf 96218610196615)) (node (lf 797232803100295312) (lf 1117020816129196200) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 6493974569610265067656) (lf 127008023060679) (lf 2039929) (lf 6493974569610265067656)) (node (lf 12550627467) (lf 5973385299) (lf 86871619387416) (lf 12550627467)) (node (lf 11879653513) (lf 123709890863261) (lf 11879653513) (lf 11879653513)) (node (lf 1482805) (lf 15906726093) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10134610055) (lf 828762948696850582) (lf 132507057856721) (lf 10134610055)) (node (lf 954862087519248530) (lf 15772262603) (lf 16376496316) (lf 954862087519248530)) (node (lf 53328528793629) (lf 972895731106496662) (lf 126456051843126) (lf 53328528793629)) (node (lf 11879686315) (lf 123709555343520) (lf 11879686315) (lf 11879686315))) (node (node (lf 13624254603) (lf 102816351084699) (lf 16443662563) (lf 13624254603)) (node (lf 118208171532435) (lf 495447641426542606) (lf 8658034785) (lf 118208171532435)) (node (lf 123705863905425) (lf 136904298930389) (lf 128657222615126) (lf 123705863905425)) (node (lf 96768768688270) (lf 15503777959) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 87420906365063) (lf 4228309039) (lf 1117027414004367540) (lf 87420906365063)) (node (lf 10671595675) (lf 1080978823225868432) (lf 3228003) (lf 10671595675)) (node (lf 127005875364007) (lf 1810525) (lf 136355683172466) (lf 127005875364007)) (node (lf 63225878470707) (lf 4501501009324950700074) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 7674638256168252833928) (lf 126458200121478) (lf 576527279736946744) (lf 7674638256168252833928)) (node (lf 121506572181645) (lf 14295916693) (lf 123155503644696) (lf 121506572181645)) (node (lf 1400875) (lf 6510338135) (lf 1400875) (lf 1400875)) (node (lf 16443154611) (lf 132507057627309) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 13356032135) (lf 101717107875993) (lf 132506990739664) (lf 13356032135)) (node (lf 47832447000599) (lf 5436448843) (lf 134156258083004) (lf 47832447000599)) (node (lf 18143888220177) (lf 66526426882073) (lf 126456320278586) (lf 18143888220177)) (node (lf 15906250925) (lf 194621209395299) (lf 15906250925) (lf 15906250925))) (node (node (lf 11476885643) (lf 102816283967642) (lf 134706483585203) (lf 11476885643)) (node (lf 7896026202252887867526) (lf 6510223377) (lf 3326211) (lf 7896026202252887867526)) (node (lf 1417385) (lf 123709622395033) (lf 128657893703776) (lf 1417385)) (node (lf 62125695688749) (lf 13282196226605859799080) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 96217938911367) (lf 1679561) (lf 2039991) (lf 96217938911367)) (node (lf 10537361547) (lf 14430150867) (lf 3219847) (lf 10537361547)) (node (lf 1035927981531652230) (lf 15101304989) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100617462112403) (lf 129758144512202) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 14161191059) (lf 14027399367) (lf 136905641238745) (lf 14161191059)) (node (lf 8117414157133615890572) (lf 14832803989) (lf 1294366) (lf 8117414157133615890572)) (node (lf 129204361732267) (lf 778271) (lf 129204361732267) (lf 129204361732267)) (node (lf 12685058197) (lf 925807) (lf 12685058197) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 279253966913847318) (lf 909415) (lf 1138823)) (node (lf 14161240211) (lf 15638143177) (lf 8255266875) (lf 14161240211)) (node (lf 87971601793174) (lf 423386749323493398) (lf 136350046027806) (lf 87971601793174)) (node (lf 129204361715851) (lf 123709890961617) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 110511187435657) (lf 1116994424494424216) (lf 1990771) (lf 110511187435657)) (node (lf 87421443301511) (lf 15906513101) (lf 1007727) (lf 87421443301511)) (node (lf 88521357631633) (lf 119311441764505) (lf 1835104) (lf 88521357631633)) (node (lf 4058562945784431820814) (lf 1892455) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 112710479126669) (lf 12685107357) (lf 2007157) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 132505178579089) (lf 3277107) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 14832787611) (lf 133056342933606) (lf 30239724216359)) (node (lf 132503030849681) (lf 136905372803241) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 97317584773263) (lf 5839069255) (lf 1892535) (lf 97317584773263)) (node (lf 10671579275) (lf 16309182611) (lf 131951059927056) (lf 10671579275)) (node (lf 11342766217) (lf 15101305045) (lf 11342766217) (lf 11342766217)) (node (lf 133603213598867) (lf 16175177963) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 2617319431) (lf 12416639143) (lf 4722875450107926216784) (lf 2617319431)) (node (lf 99516339658901) (lf 1663051) (lf 16443482301) (lf 99516339658901)) (node (lf 1318945) (lf 14430134471) (lf 1490998) (lf 1318945)) (node (lf 1053937981860438154) (lf 1013430876934635680) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 1138699) (lf 103916399648939) (lf 549502933931933778) (lf 1138699)) (node (lf 118207768879239) (lf 7449747527) (lf 778303) (lf 118207768879239)) (node (lf 123705863954577) (lf 136903762043081) (lf 1982578) (lf 123705863954577)) (node (lf 96218744414351) (lf 495452590436827174) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 3154370575) (lf 4228341815) (lf 16712114389) (lf 3154370575)) (node (lf 87421711769747) (lf 132506252353681) (lf 3211609) (lf 87421711769747)) (node (lf 127005338443943) (lf 14765670554) (lf 136355146301546) (lf 127005338443943)) (node (lf 1080961228892078224) (lf 1925227) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 7674566190327676371080) (lf 118210990497927) (lf 70926620893241) (lf 7674566190327676371080)) (node (lf 6862900449933387776138) (lf 14564368595) (lf 100065759117336) (lf 6862900449933387776138)) (node (lf 15637815465) (lf 15101304989) (lf 15637815465) (lf 15637815465)) (node (lf 7852171315) (lf 15906726061) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 132507057856689) (lf 11208351879)) (node (lf 1237015) (lf 13758980235) (lf 16376365244) (lf 1237015)) (node (lf 18144022437905) (lf 1777753) (lf 131953610063926) (lf 18144022437905)) (node (lf 12684992683) (lf 1013430876934635680) (lf 12684992683) (lf 12684992683))) (node (node (lf 10403045515) (lf 103366643826858) (lf 16443662547) (lf 10403045515)) (node (lf 100615985488007) (lf 495447641023889422) (lf 8657969249) (lf 100615985488007)) (node (lf 725166411895472272) (lf 123709622493337) (lf 133055269191766) (lf 725166411895472272)) (node (lf 96768768655502) (lf 1044962122311188646) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 96216999387271) (lf 4228309023) (lf 2040051) (lf 96216999387271)) (node (lf 102814874558611) (lf 1080987069898653840) (lf 3211625) (lf 102814874558611)) (node (lf 127005338427527) (lf 15101305045) (lf 127005338427527) (lf 127005338427527)) (node (lf 63225610002451) (lf 130307900334283) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 5570453523) (lf 1646665) (lf 16712114409) (lf 5570453523)) (node (lf 8117288054694580748428) (lf 14832836821) (lf 136349643374616) (lf 8117288054694580748428)) (node (lf 58827026571307) (lf 794719) (lf 58827026571307) (lf 58827026571307)) (node (lf 12685090997) (lf 1080994218401956012) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 7305658333200028598407) (lf 136901614297241) (lf 132506990739632) (lf 7305658333200028598407)) (node (lf 47830836371475) (lf 14027432139) (lf 1056891) (lf 47830836371475)) (node (lf 53328528777241) (lf 66526963769369) (lf 128655343566906) (lf 53328528777241)) (node (lf 15906349229) (lf 133606435250403) (lf 15906349229) (lf 15906349229))) (node (node (lf 13624369291) (lf 1548349) (lf 16309313747) (lf 13624369291)) (node (lf 1253401) (lf 7583965201) (lf 3293449) (lf 1253401)) (node (lf 1482921) (lf 136904298930329) (lf 131956428636256) (lf 1482921)) (node (lf 62125695688721) (lf 136905372803303) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 711647915559436422) (lf 1745097) (lf 1990887) (lf 711647915559436422)) (node (lf 12550643867) (lf 16309199059) (lf 3244411) (lf 12550643867)) (node (lf 7046766631) (lf 1810645) (lf 7046766631) (lf 7046766631)) (node (lf 102816485367955) (lf 129758144512170) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10403111059) (lf 15638012103) (lf 136905641107641) (lf 10403111059)) (node (lf 1302559) (lf 16443416725) (lf 117658348077086) (lf 1302559)) (node (lf 102815948431499) (lf 1843297) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443220149) (lf 7584210991) (lf 16443220149) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 279253416822489110) (lf 7449927727) (lf 1204359)) (node (lf 14161436819) (lf 14564270217) (lf 1702428286762434618) (lf 14161436819)) (node (lf 87971601793166) (lf 423386199232135190) (lf 1425454) (lf 87971601793166)) (node (lf 129205167022219) (lf 123709890961569) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 756688309946753158) (lf 1531963) (lf 67627817787491) (lf 756688309946753158)) (node (lf 100615985504407) (lf 14027432077) (lf 1007711) (lf 100615985504407)) (node (lf 123705863954589) (lf 123709622509769) (lf 1884262) (lf 123705863954589)) (node (lf 4058562945234340462606) (lf 495453140528414790) (lf 4058562945234340462606) (lf 4058562945234340462606))) (node (node (lf 1171471) (lf 12685058205) (lf 16712114419) (lf 1171471)) (node (lf 7969822186296669536392) (lf 132506252353737) (lf 3350935) (lf 7969822186296669536392)) (node (lf 56628540203047) (lf 14832722075) (lf 136354877866086) (lf 56628540203047)) (node (lf 132503030833297) (lf 132506789159081) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 114909770817679) (lf 6912925767) (lf 1761463) (lf 114909770817679)) (node (lf 12550660251) (lf 1089988771796639890) (lf 133050571571216) (lf 12550660251)) (node (lf 15637749927) (lf 123709890928797) (lf 15637749927) (lf 15637749927)) (node (lf 1089971177462849682) (lf 132507057873101) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 9597689991) (lf 12282388631) (lf 4722875450107926020144) (lf 9597689991)) (node (lf 117108525703317) (lf 7181262859) (lf 15906611389) (lf 117108525703317)) (node (lf 18144022470681) (lf 118211661586583) (lf 117659958689846) (lf 18144022470681)) (node (lf 1053944578930204810) (lf 123709823844512) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 10403029131) (lf 103916399648923) (lf 549502933931933746) (lf 10403029131)) (node (lf 118209782161559) (lf 495447641426575430) (lf 576527829895462974) (lf 118209782161559)) (node (lf 123705863938201) (lf 119311441666201) (lf 2031736) (lf 123705863938201)) (node (lf 792729753094504590) (lf 15638257891) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 87420906365067) (lf 4228341807) (lf 16712114357) (lf 87420906365067)) (node (lf 87421711769739) (lf 1080987069898653896) (lf 3318163) (lf 87421711769739)) (node (lf 127004935774343) (lf 14765605018) (lf 133057014022256) (lf 127004935774343)) (node (lf 1466419) (lf 67627280850987) (lf 1466419) (lf 1466419))) (node (node (lf 7674638247921714299016) (lf 127007083520135) (lf 576527280542384216) (lf 7674638247921714299016)) (node (lf 103914654638235) (lf 14832804051) (lf 1245208) (lf 103914654638235)) (node (lf 15637881001) (lf 14832803997) (lf 15637881001) (lf 15637881001)) (node (lf 12416622771) (lf 16175177933) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 13355835527) (lf 66524279136281) (lf 132507057660081) (lf 13355835527)) (node (lf 30238650343447) (lf 15772246155) (lf 15839494332) (lf 30238650343447)) (node (lf 53328528793625) (lf 66526963769431) (lf 136351656640566) (lf 53328528793625)) (node (lf 15906218155) (lf 1859683) (lf 15906218155) (lf 15906218155))) (node (node (lf 11476787339) (lf 103366643826842) (lf 16443662515) (lf 11476787339)) (node (lf 118208171532423) (lf 1712209) (lf 3195139) (lf 118208171532423)) (node (lf 1008894837687255184) (lf 136903762026649) (lf 136353804124246) (lf 1008894837687255184)) (node (lf 96218677297294) (lf 1908841) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 96217938927759) (lf 4228243487) (lf 2040039) (lf 96217938927759)) (node (lf 10537361555) (lf 1080987069898621072) (lf 3252619) (lf 10537361555)) (node (lf 1035923583082487942) (lf 15101305037) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11289920815357093109778) (lf 130307900137643) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 10134659219) (lf 5973352521) (lf 16712114393) (lf 10134659219)) (node (lf 8117414157133615939732) (lf 16443449557) (lf 1277980) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 778327) (lf 58827831894059) (lf 58827831894059)) (node (lf 12416622741) (lf 7584211051) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 9740205152083657170950) (lf 136901614280857) (lf 132506990543024) (lf 9740205152083657170950)) (node (lf 47830836371463) (lf 14832738507) (lf 1056879) (lf 47830836371463)) (node (lf 53328528777233) (lf 103972048137830297449857048) (lf 131953878499386) (lf 53328528777233)) (node (lf 1433647) (lf 15705358563) (lf 1433647) (lf 1433647))) (node (node (lf 13624500363) (lf 103916399665309) (lf 16309313715) (lf 13624500363)) (node (lf 101715631349909) (lf 62128917192721) (lf 3195173) (lf 101715631349909)) (node (lf 1482925) (lf 136903761928345) (lf 136354475212896) (lf 1482925)) (node (lf 132503030849709) (lf 132506789404873) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 783705509597364358) (lf 1745101) (lf 1990871) (lf 783705509597364358)) (node (lf 102815008776339) (lf 14295916691) (lf 86871082516496) (lf 102815008776339)) (node (lf 3825606697) (lf 14832803997) (lf 3825606697) (lf 3825606697)) (node (lf 133603213615283) (lf 129758144315562) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 12013723795) (lf 14564335817) (lf 1121530463204868280) (lf 12013723795)) (node (lf 88521357615255) (lf 1761367) (lf 123155906297886) (lf 88521357615255)) (node (lf 129205167038635) (lf 4722803383716721393696) (lf 129205167038635) (lf 129205167038635)) (node (lf 1499191) (lf 7449960551) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1204363) (lf 101717107957927) (lf 909359) (lf 1204363)) (node (lf 7748434236364146507923) (lf 15638012041) (lf 16443613405) (lf 7748434236364146507923)) (node (lf 87971601760398) (lf 14564384979) (lf 126455514972206) (lf 87971601760398)) (node (lf 837765199746654346) (lf 123709890896033) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 900812294115631238) (lf 4501284810151336230954) (lf 67627817787443) (lf 900812294115631238)) (node (lf 118208171548823) (lf 15906611405) (lf 909407) (lf 118208171548823)) (node (lf 88521357598865) (lf 136904298930391) (lf 1917034) (lf 88521357598865)) (node (lf 97318524510351) (lf 495453140528414758) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 2080514063) (lf 12684992669) (lf 16443662549) (lf 2080514063)) (node (lf 7969822190145161576584) (lf 123709085524113) (lf 3178821) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 14161633435) (lf 131957099724906) (lf 100617059377319)) (node (lf 132503030800529) (lf 136904835670185) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 114910844690577) (lf 5839052807) (lf 1117025763931635894) (lf 114910844690577)) (node (lf 12550627475) (lf 1744981) (lf 136349106503696) (lf 12550627475)) (node (lf 12416589993) (lf 15101305037) (lf 12416589993) (lf 12416589993)) (node (lf 1089973376486105234) (lf 132507057873069) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 11208302727) (lf 12282290327) (lf 4722875450107657584688) (lf 11208302727)) (node (lf 954862087250813074) (lf 1486246156249423882) (lf 16376496348) (lf 954862087250813074)) (node (lf 18144022470673) (lf 14430134423) (lf 123157516910646) (lf 18144022470673)) (node (lf 3020251149) (lf 123709823778976) (lf 3020251149) (lf 3020251149))) (node (node (lf 11476770955) (lf 103916399583387) (lf 549502933931802674) (lf 11476770955)) (node (lf 100615985488019) (lf 495447641426575374) (lf 8658034801) (lf 100615985488019)) (node (lf 123705863938193) (lf 136903762043033) (lf 123159664394326) (lf 123705863938193)) (node (lf 96768768688294) (lf 15638257831) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 96216999387275) (lf 4228341791) (lf 16443416757) (lf 96216999387275)) (node (lf 102815008792731) (lf 1008921229187940496) (lf 3162467) (lf 102815008792731)) (node (lf 100617059360903) (lf 14094516378) (lf 136355548954736) (lf 100617059360903)) (node (lf 63225610018867) (lf 4501501009324950700106) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 7674638256168252850316) (lf 117661167575174) (lf 576527280542253112) (lf 7674638256168252850316)) (node (lf 121506572230805) (lf 16443416787) (lf 117657945423896) (lf 121506572230805)) (node (lf 15637749897) (lf 14832738461) (lf 15637749897) (lf 15637749897)) (node (lf 12685058227) (lf 16175177901) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208417415) (lf 101717107974297) (lf 132506789224625) (lf 11208417415)) (node (lf 47830836387863) (lf 128656552321162) (lf 134156258083004) (lf 47830836387863)) (node (lf 53328528793617) (lf 53332287348761) (lf 1523770) (lf 53328528793617)) (node (lf 12685025453) (lf 63229100089443) (lf 12685025453) (lf 12685025453))) (node (node (lf 13624270987) (lf 103366643761306) (lf 134706483716307) (lf 13624270987)) (node (lf 118209782210711) (lf 7584096337) (lf 3285391) (lf 118209782210711)) (node (lf 160532187676712) (lf 136904298930377) (lf 126458870415456) (lf 160532187676712)) (node (lf 1450033) (lf 66528037642343) (lf 1450033) (lf 1450033))) (node (node (lf 96217938911371) (lf 178126521466952) (lf 2040023) (lf 96217938911371)) (node (lf 102814874558603) (lf 1728595) (lf 3187075) (lf 102814874558603)) (node (lf 1035927981128999046) (lf 1843421) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102816619602099) (lf 129207851638955) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 10403094675) (lf 5973286921) (lf 16712016089) (lf 10403094675)) (node (lf 8117414157133615939724) (lf 16443482325) (lf 100066161770526) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 6376054815) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443187381) (lf 7584211047) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 84122371432583) (lf 136901614182553) (lf 132506722107568) (lf 84122371432583)) (node (lf 47832447049751) (lf 15906480331) (lf 1056863) (lf 47832447049751)) (node (lf 53328528744465) (lf 123709622509781) (lf 133053390143546) (lf 53328528744465)) (node (lf 25841409253391) (lf 16242229475) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 86321394720907) (lf 12685107381) (lf 16309182643) (lf 86321394720907)) (node (lf 6789122479188201341064) (lf 132506252353741) (lf 3260709) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 9150562459341049888920) (lf 128658296356966) (lf 12081004712)) (node (lf 97318524493969) (lf 132506789404841) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 2951695242168969052172) (lf 14228750536) (lf 1990839) (lf 2951695242168969052172)) (node (lf 10671579283) (lf 16309215443) (lf 1179664) (lf 10671579283)) (node (lf 11879653543) (lf 1810637) (lf 11879653543) (lf 11879653543)) (node (lf 102816619585683) (lf 129207784521898) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 14161207443) (lf 15638077641) (lf 8255332459) (lf 14161207443)) (node (lf 88521357615247) (lf 423386749323591750) (lf 126454441230366) (lf 88521357615247)) (node (lf 102816082649227) (lf 4722803383716721328160) (lf 102816082649227) (lf 102816082649227)) (node (lf 279253966913945638) (lf 909419) (lf 279253966913945638) (lf 279253966913945638))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ee26f81bb0a09 0xadc1fc83730559 0x155613e825e8aa7 0x141a2abc1bb081d) (w 0x14221fdc54107f6 0xfee1fd83f7080a 0x97a283c1450755 0x5041d34509865a)) (q (w 0x156e14d85548ab3 0xf622aec1810369 0x934282455f886e 0x142c12984f88ac3) (w 0xfd41fe85408ac7 0x155e1db855687eb 0xe022b2c1750341 0x78c0044567862a))) (q (q (w 0x15ae09581068ad3 0xa22b6c0b70211 0xedc1d4456f801e 0x15ce1ab85228ae3) (w 0x156a2bac3e30831 0xd2c1c6838f05d6 0xf8c1ec455b869a 0x15e605381028aef)) (q (w 0xe422bdc0570011 0x364004457d858a 0xd8c12f457f81aa 0x14222c1c3670b03) (w 0x5440d745098646 0x161e1ab855a8b0b 0x37c2c4c0e30011 0x93e12784f88b17)))) (q (q (q (w 0x14522c6c35f04bd 0x163e287850d062a 0x12fc0ea84b70985 0x95e263825683ab) (w 0x38428280570209 0x145c285800904a2 0x12fe0508102896f 0x145c25b84c381ba)) (q (w 0x131e0728108896f 0x4222c8c181035d 0x1656070859380ae 0xf722cbc2510a09) (w 0x2c42bd45998302 0x40a2bdc103020a 0x12bc296459b81be 0x148c258852c895f))) (q (q (w 0x167e20385048b3b 0x168627c82550a09 0x1dc17c80ef0121 0x168e181852081df) (w 0xf222d2c2550345 0x169e20e841b04fe 0x16a61fe83f70a8d 0x16ae13e8283083d)) (q (w 0x16b6017803500d1 0x8822d7c1210205 0xa5a2d8c139027a 0x16ce1a5834f053a) (w 0x10b22dac1670391 0x73421645b783a2 0x16ee0b682888b73 0x16f605a80b10011))))) (q (q (q (q (w 0x41403d80b50b11 0x7cc11a45bf820e 0x5c40d245c183da 0x129c0ba81a48b87) (w 0x64c0c545c58956 0x16ca2e3c2350472 0x115c29945c985c2 0x117429a45cb88a6)) (q (w 0x222a8c5cb0aa2 0x6440c645cb81be 0xd2a2e6c1b50366 0x85423745cf81ca) (w 0x12940e882288ba3 0x5140d242298956 0xe401d83de834b 0xd401b83de894b))) (q (q (w 0x17561f183da8ba7 0x123a2ebc3730a45 0x5c40da45d98886 0x17760e881fe8bb7) (w 0x123a114c1710451 0x16400445df87c6 0x1154229839e8bc3 0x117c231839e8bc7)) (q (w 0x16361ad858c8bcb 0x162c1a745e78692 0xd0c18781088bd3 0x17b603f81028bd7) (w 0x68a2f7c2f508a1 0x74410045f1828a 0x17160a285c48be7 0x15561ad835f0aa9)))) (q (q (q (w 0x176621583e10bb1 0x17d611b823f03c9 0x123a2fbc0e70695 0x6c22fcc49503f6) (w 0x6c22fdc1950332 0x12542fec193032e 0x57c0d845fb8bf6 0x55a300c1570bff)) (q (w 0x6c40da815f002e 0x173401c81b48c07 0x424187834e8c0b 0x182617782e48c0f) (w 0x1062305c41507e5 0x5041d9460d877a 0x184604285b28c1f 0x1252309c0e50471))) (q (q (w 0x115c290461585ee 0x85404c852d0c2f 0x7fe25581ff040a 0xd241a680830b11) (w 0x186610a852c8b13 0x148230dc3570695 0xb7c1a7461d86ea 0x18861aa83488c3f)) (q (w 0xd22311c4650c39 0x6418885bf070a 0x148c2f48013002e 0x18741bc837309f2) (w 0x17ae02b85ea8bd3 0x242f5846102b1 0xde427c86230b12 0x17ae30e85e905c2)))))) (q (q (q (q (q (w 0x145c27681d103fd 0x16fc312c0e50252 0x14ac2f580130c0e 0x5041bc84f905be) (w 0x17a4311850b0c3a 0x162c08445e98bae 0x18040ac45eb8032 0x97c1a9834a8c03)) (q (w 0xf4149860104d2 0x162c2f5830d0b7a 0xde41b984f90a46 0x642f486230c3a) (w 0xc36170861a84d3 0x37c00c80370012 0xde41b984f90a46 0x6413480370012))) (q (q (w 0x1872134c5e90c3a 0xe142bd45eb88c2 0xb8406f83110696 0x13e42de83730a46) (w 0x242f5815906f2 0x17a4311861d006e 0x37c084415984d2 0x240ac861d0b7a)) (q (w 0x15ee1bc84f884d3 0x1184300426984d2 0x5642f48269007a 0x72a0acc61d0c46) (w 0x18942954269827a 0x148c22e85bf0212 0x5c1bc837309f2 0x188c28581590026)))) (q (q (q (w 0x6d20acc1410c3a 0x7fc0a285050452 0x394276851703a2 0x16fc08481290192) (w 0x119428585d702b2 0x1184292845d0a56 0x160c1c440c98af6 0x10740b583c883ff)) (q (w 0x32430e42298832 0xc7c192825e8193 0x16fe0cb82488af7 0x97a2f4c125071d) (w 0x15ec18845eb866e 0x181e14e834a8c03 0x542c585730695 0xde427c80c90616))) (q (q (w 0x188e1ba852106e6 0xa7614e83410c01 0xd2c14d80ff071d 0x14a2300c29d0c02) (w 0x16412f82c50aae 0x2415a829b00ca 0xb641708389071a 0x188c14e8601060e)) (q (w 0x115c230852d0a4a 0xdd427c85230a42 0x32401b837906e6 0x6a064c4a7093e) (w 0xde427c858901fe 0xe241c6834d0502 0x3240ac857b04be 0x141402485c48037))))) (q (q (q (q (w 0x38c07285170b9a 0x137c27c852701fe 0xa8c160837907b2 0xd342858525073e) (w 0x11841838389071a 0x6c16f815908ca 0x3241a480c905b2 0x15ca00dc5d70c3a)) (q (w 0x6e00d815986e6 0x15ca14ec2350a2d 0xc2430e449f86f6 0xc2600d849f0712) (w 0x3241a4830b0c39 0xa842c040c98036 0x6c18482790192 0x17641e7401b8bae))) (q (q (w 0x162c0ac834a8193 0xc3c1bc84f9016a 0x97a00dc61d0036 0x1340824159858a) (w 0xe44150838c8613 0xc2e12c825d067e 0x8e21e7c3b7081d 0x9f41c644a783c2)) (q (w 0xbd42474557871e 0x1606222848e85eb 0xd3215ec2bd0701 0x130a2c4c35f0522) (w 0xd5c24945c58252 0x109c0ea81368baf 0xd441be41d583d6 0x1766303834e83d7)))) (q (q (q (w 0x1806040822d01d5 0x181e22e8461073d 0xd2c1a4803b052d 0x7c421c84508c3b) (w 0xe3409782d08c47 0x189612e825b0712 0x11b2313c0e50469 0xaba314c3b50886)) (q (w 0x97a315c3f9056e 0x17aa316c3390666 0xafc0ac45eb8662 0x7c40fd823282b3) (w 0x18c615c83808c5f 0x18ce1db831b08e1 0x12b22ffc5ff0369 0xfa41ec4635880e))) (q (q (w 0x18e609381068c6f 0x102a31dc0d10209 0x24c181463d856e 0x190615c82ae8c7f) (w 0x129a321c09f0605 0xedc1d24645830a 0x192602382b08c8f 0x18f22e8c3190ba1)) (q (w 0x99417f463d8966 0x188614886208c97 0xe941d5815b0771 0x193602382ae8773) (w 0x154a327c0e9069d 0x9941d2455384ca 0x194e1ad848e8ca3 0x111c32ac363091d))))))) (q (q (q (q (q (q (w 0xe3c17983908caf 0x196e03e81028cb3 0x15ba32ec583091d 0x12cc15e416382c6) (w 0x15be1b28624857b 0x80225bc4b70ac5 0xdc4181420184a6 0x197e1b983808c4b)) (q (w 0x18ca324c3790c91 0x6c2d146338962 0x12e625c80008b47 0x4da000c4b50001) (w 0x130409b44b5897a 0x121626d8484826f 0x225ec4d7099d 0x136425a400189b2))) (q (q (w 0x130626a84d0896b 0x12e225dc4cd0975 0xbbc31144b9898a 0x1336151860a898b) (w 0x190a267c3730c55 0x20c2e344d186ee 0xfb411444d5800e 0x80604f820089af)) (q (w 0x193226cc0cf0469 0x7e404744db8576 0x40c07980f700ea 0xb04097838e80eb) (w 0xd40c5408f86d2 0x188e15d82ae8c17 0x22215c3970855 0x124a315c0b3015e)))) (q (q (q (w 0x4c004464385de 0x198616883888c9b 0xbfa331c051020d 0x112c247466585ae) (w 0xb5c14583488ccf 0x19ae0fd84948cd3 0x123c24a81fb08a1 0xdb41b7825e8cdb)) (q (w 0xbd617982f486db 0xdbe0e381c5027d 0x10b2337c2f50cd9 0x9e420c442d872a) (w 0x9fc20d427b84f6 0xa7c14b4671883a 0xf9414883d88ce7 0x19de0f884508ceb))) (q (q (w 0xe0233cc0110011 0x10e411a467b856e 0x10c41ed467d8926 0x1a0606d82348cff) (w 0x157e1f1855f0bbd 0x8e2341c1ef03c9 0xa0c2ba46858bea 0x854319468784fa)) (q (w 0x1a2606b8236842b 0x20c172468b830a 0x5641c7468d869a 0x135604284d48d1f) (w 0xc7c1c6469185ca 0xfb4336431f8d1e 0x1a5614b834c8d27 0x187417280070106))))) (q (q (q (q (w 0x11c610984708d2f 0x123a34cc2b706fd 0xa2c064469b87da 0x3261a5834d05ae) (w 0x97a34ec3c104bd 0x97a190c32b0642 0x106219ac33d066a 0x1a341a4469f87ca)) (q (w 0x18de14886368d1b 0x1a861f582410929 0x1a8e226823f0925 0x8cc11b808103c9) (w 0x1a9e22b868c8d4b 0x1a7a354c1590ae9 0x714210469f82b2 0xa7c1a446ab87e2))) (q (q (w 0xa8412f46ad854e 0x1abe1f784908543 0x163412f83ed0b01 0x199c12f458185b6) (w 0xfa433646678b1a 0x131424b46b184be 0x1a1c17a825e892f 0x8b41a544c587c6)) (q (w 0x1ad616e834a8d67 0x1a4a217c443085d 0x9741f9469384ba 0x1ae605781028d6f) (w 0x160a358c5830d61 0x1aee1c8838f066e 0x187223ac475091d 0xb9235ec25f05d6)))) (q (q (q (w 0xd5c1c446bf810a 0x123c23c84188d83 0x66424846c387da 0x1b1e1ca83a68d8b) (w 0x8da364c1eb0699 0x32c00446cb82fe 0x1b3e0c082388d9b 0xf7a368c0390011)) (q (w 0x33436646d38736 0x1b560c282388d9b 0xd961b4836504bd 0x8e236bc0e5069d) (w 0x125236cc23703de 0x36c11b436386c6 0xebe1d781ae8db7 0x6c236ec0530365))) (q (q (w 0x60411b46df8386 0x37c05081088dc3 0x17fc0ab81b48dc7 0x1b9e0f784928dcb) (w 0x1ba61a680830691 0x17641a78181052d 0x119a2ecc07f0472 0x22375c39d0882)) (q (w 0x16aa376c0e101ba 0xec40ab46ef8386 0x65c0cc84948763 0x5960b281568de3) (w 0x8ca379c14b035d 0x107237ac2370102 0xbbc22846f7832e 0x5d41e846f98866)))))) (q (q (q (q (q (w 0x1bf62c6834a8df7 0x19e237fc1f103c9 0x6f42d3467980fa 0xa6c16747018272) (w 0x1c1603e80088e07 0x1a122cdc0b10b35 0x2c4081470782fe 0x1c2e07181048e13)) (q (w 0x68a1d4c1450751 0x1fc084470d8092 0xd841a6470f81be 0xd32389c0d10e23) (w 0x1c5632782e505da 0x1c5e00180070171 0x1bf238cc2ed05c9 0x190e12d835b0c86))) (q (q (w 0x106238dc0cd0209 0xa7c1ef471d8782 0xaec324471f87b6 0x12402584dc8e43) (w 0x1c8e13282b089bb 0x142a207c2bb081d 0x12cc33d45978b2e 0x1c9e04f83008e4b)) (q (w 0x148c27c811709bd 0xa441aa834c8e53 0x18f61fc863c86ab 0x13e21f3c3e707b5) (w 0x164083472b8096 0x37c25f472d8146 0x12ac250837e897f 0x6bc019864c8e5f)))) (q (q (q (w 0xbdc228464d8362 0x1cce24a87318922 0x6ba104c2090465 0x5dc09f47358416) (w 0x85c10c82090e6f 0x158c12785170b42 0x1ce40cb87348e73 0x86428b8737027e)) (q (w 0x93c2d08563042e 0x178602b85e08e6b 0xae41bf47398212 0x1cee18a852086ff) (w 0x92c0f681f30539 0x88214ec50b0442 0x81e0b081ed040e 0x145a39ec085069d))) (q (q (w 0x994290473f8ac2 0x116c22e87418a4a 0x17f411b85168e87 0x142c09f824b02f2) (w 0x1d1610d821d043e 0x4fc12582170a15 0x5e40b387478a2e 0x1d260da81b30302)) (q (w 0x14a41ed83b70d8d 0x1d1a363c1bd0332 0xa723a3c18102f2 0xa763a481610e8a) (w 0x8cc248844503c9 0x87409f82410332 0x1d2e0f982328e8b 0x3743a282070442))))) (q (q (q (q (w 0x142c1258517053a 0x5843a381b10e6a 0x1b1c29242078e92 0x86c0a8813f0a5a) (w 0x1d1c0d88207042e 0x12a43a4814102c2 0x12ac2548622840f 0x1614380429d8516)) (q (w 0xf7414e8529037a 0x86409f874707d6 0x137c02282170436 0xa7639a820700aa) (w 0x16160b38161035d 0x7cc1208623827e 0x92c28b81810dea 0x81c2f0829d0a16))) (q (q (w 0x1cc435042078e6a 0x78414ec24107d6 0x4fc0be82410466 0x85c10d82190a2e) (w 0x81c2828597049a 0xfae0938662840f 0x124417b845f08a1 0x4fc120821b092a)) (q (w 0x822331c2170432 0x4fc1208663032a 0x1ce2104c2170432 0x159a10cc5e10c0a) (w 0x42c09485230572 0x137c2328521097e 0x86400385cd00aa 0x29410384ab0942)))) (q (q (q (w 0x141410d852d0e6a 0x82c1048517049a 0x6cc0b387368413 0x904352420b836a) (w 0x58409f87370433 0x1b140d8421b8416 0x88439b8241088a 0x9361058161027e)) (q (w 0x12fe0f681e30bc2 0x28417180bd010d 0x93402c85e1096e 0x165c25f823503e6) (w 0x92c28b873501ca 0x1482126c2090a16 0x21c15c82e10ace 0x42c05e85230456))) (q (q (w 0x171426f81af0a5a 0x87c0b084b70142 0x1642f0805502ce 0x7cc120821b027e) (w 0x3942cb84ab0942 0x142c12585170e6a 0x79205ec24d0412 0x8d40bf81ed0c22)) (q (w 0x39412680bd046e 0x165c285824b0a2e 0x2f610387350412 0x302103c61508a1) (w 0x5e42e640218042 0xfbc3804179836a 0x86e02c81088413 0x87e0bb85fd046d)))))))) (q (q (q (q (q (q (q (w 0x41a0f6c1ed0e95 0x1284318424d8252 0x92c28544b78956 0x106a2b3c517097f) (w 0x37438445c587c6 0x181605a821a8bfb 0x39430285c90011 0x1cba308c18102fe)) (q (w 0x39411b46158572 0x198e00a81088c63 0x198a362c05d0211 0xd411b4663816a) (w 0x8e2363c0e1020a 0x19e411a470983ca 0x1241584679820a 0x19e636386788e5f))) (q (q (w 0x165a153c2a707e5 0x178408243f38bc2 0x1baa363c0e50b2e 0xc5c31246eb88b6) (w 0x1c2f685b28e63 0x37411c81810bdb 0x37432d85970d8e 0xa9c249465b8d8e)) (q (w 0x52436e42a78922 0x196e32d85628d8f 0x6fc0a480530359 0xb04163825e835b) (w 0x1cd60de813e8583 0xbdc15047398382 0xa5406c834c8543 0x9dc005801c85ef)))) (q (q (q (w 0x2c25d81368017 0x2e02f8061031e 0x76169825905a9 0x63202fc25d059d) (w 0x4e42c281b3006a 0x1b6a030c16702c2 0x19ac2ef41378486 0xa8424a418f87c6)) (q (w 0xeec20d42778922 0xb4e01d80ea8543 0xb56226823f0921 0xe2225dc2430265) (w 0xf8c248466b82b2 0x1d16226848e8db7 0xd2a3a3c2c904bd 0x2f4061474981b6))) (q (q (w 0x1d2e23285208187 0xc64296474d8a16 0x1d36276824b0e9a 0x92c3a684590a15) (w 0xc5418c84f08497 0x13cc18b853c89e3 0xc6c277431789e2 0x97416844f18a5e)) (q (w 0x13c429a44f384b6 0xd40d74317862e 0x14be15a838889e3 0x1164232873b0a59) (w 0x8942b385230a6b 0x40c03b85e08e77 0x159c052824d0186 0xc4c39d873f0252))))) (q (q (q (q (w 0x30e127824b044a 0x15f2125c4f10365 0x422126c2590c5a 0x76c11a44f18162) (w 0x159e132862483b7 0xe422adc3590ab5 0x1004256473b8af6 0x113e227825e8e9b)) (q (w 0x222b2c4010ac9 0x1d46050874f8146 0xec2266c1990999 0x111c32940198032) (w 0x194e16186aa8763 0xfaa1bbc3770e4d 0x12cc34c43eb8146 0xa7609e829c8d33))) (q (q (w 0x1bea207c3f9081d 0x37c2f646ab8906 0x136e1bc84da8bdb 0xe0237dc37505fd) (w 0x11fc06443818962 0xfce1f985628193 0x1aaa258c3730d31 0xdcc39246998802)) (q (w 0x1aae003870686e7 0x1cba26dc3f909b5 0xdc61b882650572 0x3aa33bc4350ced) (w 0x191a075c003000a 0xd441a5464787ee 0x92c0ca818c8e0f 0x15cc1a64195835e)))) (q (q (q (w 0x63414b81b101fe 0x93c1bd82250e7e 0xe410781088e4b 0x12fc12780570362) (w 0xf22107c2250e7e 0x107c35d83910b56 0xf2410787248793 0xfbc0a3815107da)) (q (w 0x12fc15a841d032a 0x58a107c2250e7e 0x1b40378287024e 0x1540d8818d005e) (w 0x83c29182b909be 0x107420f819507de 0x89439f824f056a 0x1b61f1841c805f))) (q (q (w 0x169a017c02f056a 0x1cfc231814707c6 0x58e25f8459044a 0x6cc0cac0450e45) (w 0xbc25584a902c6 0x118c29282250e7e 0x58e25f84650a42 0x12a404181950211)) (q (w 0x149412780af0956 0x12fc232852108c6 0x20c06f85b28107 0x58c1278007005e) (w 0x18fc084824e805f 0x149406184ab04ca 0xe42b6852102a2 0x6c40d9814f0012)))))) (q (q (q (q (q (w 0x1cfc01785e1097e 0xc0a017c24f044a 0x118c0aa40838956 0x1c8c29041558276) (w 0x65625b84de82c7 0x12fa107c0930c49 0xadc32f43c988b2 0x6c40a786d08c7f)) (q (w 0x1aee04085e10366 0x89439f814f0b15 0x842391c4bf049e 0x14941db872308e2) (w 0x14b406184a108c6 0xf2401785290d76 0x12fc12782250e7e 0x11c608d84f48793))) (q (q (w 0x2bc00480390c99 0x93c25f83c90166 0x20a01cc2250e7e 0x6cc0a8852504ca) (w 0x2dc05785210bc2 0x93c25f80c30126 0xe408482250e7e 0x118c25f4039849e)) (q (w 0x1494232816282a3 0xaec25f84ab0952 0x11402a84df02a2 0x93c294873f0072) (w 0x1c6a017c02f044a 0x117c2a6403980ae 0x974176866082c7 0x29408143c984b6)))) (q (q (q (w 0xf6401e81868cc3 0xa141c8418787b6 0x137c0df806b0052 0x41c01680a50576) (w 0x15c00182b5020a 0xb615d84de8053 0x12fc29180290256 0xa62b082b7005e)) (q (w 0x842142c2bb09c1 0x72c09d816703ce 0x2cc0bc81070256 0x79e2f08009029e) (w 0x2bc01680550ad5 0x117c014852303ce 0x158401784bf044a 0xa612782b70812))) (q (q (w 0x14b2016c5ed0bc1 0x12a42508525079e 0x118c014802f036e 0x20a014c4bf08b2) (w 0x15b429082650186 0x20e0a88525097e 0x20e04180930211 0x20a0f3c45f0a55)) (q (w 0x20e04180e30b96 0x99406f8665010d 0x1194108852103ea 0x17840d480af03b2) (w 0x12fc06184ab0106 0x6f409f81510a4a 0x158401485290382 0xd141ec4083805e))))) (q (q (q (q (w 0x6f409f818f07c6 0xbc01485290382 0x4242f282250b9a 0x158402c8003029e) (w 0x93c25f80830166 0xbe03d82348053 0x1aba041c3ef0929 0x15ea061c3ef040e)) (q (w 0x75c09f415186d2 0x39c39e82348353 0x81e06d834c83b3 0x6d2127c2950c9d) (w 0x16e4119436980a6 0x12ae120813e879f 0xa9c39986b708a1 0x12fe11f84aa854f))) (q (q (w 0x1c1a270c5d30ab9 0x39c326456185ae 0x16e60f686228ad7 0x1bd22e5c23f0469) (w 0x100429f462382ee 0xa42b24665880a 0x1a661cb86988acb 0x177235bc2c304bd)) (q (w 0x146a2eec251028a 0x13ba28dc48108fe 0x6c2277c09f012a 0x1aee0018013031a) (w 0x13bc27580970a19 0x13be1bc82b289d7 0x1014132804b0565 0x1c1e04f82028a1b)))) (q (q (q (w 0x16721d3c425074d 0x6ec2944425889a 0x1c6e02a86de8377 0x1c8e13284030561) (w 0x33c33cc6790205 0x1c9614a83de819f 0x8d22edc5db07a1 0x154082472781a6)) (q (w 0xf9414883dc8e5f 0x1cce1df85c487cb 0x18b239ec6710b19 0x10d4249473f8546) (w 0x1d56198838c8ea7 0xe341c783330581 0x1d661fc840c8eaf 0x1d32113c029044d))) (q (q (w 0xb2c1c7474d8052 0x13ee27584fa8eb7 0xe3c1c6873f0cdd 0x160c1c6466f86ae) (w 0x4a41ab838c8e7f 0x6440cc83dc8ebb 0x107c1f8869c8ebf 0xb0c3a343f1883a)) (q (w 0x12421f8c3f10d3b 0x18323a3c1f703e6 0xf1412f47618592 0x1d96177861c8ec7) (w 0x14fa3abc1310ead 0x1a221fac3f50b52 0x99428345a982fe 0xda60c083688d13))))))) (q (q (q (q (q (q (w 0x66e0cd81970541 0x138a013c287004d 0x13b2143c2b9056e 0x26427444e38c32) (w 0xf9a30cc2fd09d6 0x1994256476782fa 0x1da611f813e8ccb 0x20a2f8c4050be1)) (q (w 0xf54339476b8482 0x11fc2a64673807a 0x1dbe02484de8edb 0xea23b8c1c70e65) (w 0x1cc0ea43a984ca 0x20e123808280e7 0x3da0eac6710e05 0x6a42e540f78082))) (q (q (w 0x91c07b4773827e 0xd7404680f281ef 0xd7604580be848f 0x16da393c1df0e4d) (w 0x44427a4775872a 0x1de624085168eef 0x4fa06bc0d70011 0x120c2a4477b8322)) (q (w 0x14c228dc51b0a3e 0x189228fc53308fe 0x22298c265062a 0x4542764533852a) (w 0x15261db8524822b 0x1afa0c3c3e3030d 0xd843a482350c86 0x6141ef462581b6)))) (q (q (q (w 0x3261cb80c88d7f 0x1ae2385c04d0e15 0x6740dd474981be 0x18660fe86188377) (w 0xba391c3750e45 0x101c1b8402f80fa 0xdd61ba850c86e3 0x30a286c4030d11)) (q (w 0xbac1e440c3827a 0x1a26241874c8793 0xea22f8c2510be1 0x101c0d043a98806) (w 0xde61bc86348e9b 0x1c1a312c2430c49 0xa42f9463584a6 0xfc60e283f08be7))) (q (q (w 0x1c521bcc25506f1 0x96c02f4707806e 0xbb412e869480bf 0x22176c5b305ca) (w 0x1ae400886958e0e 0x1df607281050206 0x16342498693089d 0x1dfe0c8818a889f)) (q (w 0x13fa3c0c0070e0d 0x13cc1c4478384ca 0xd5c2eb85ef08a2 0xe4432c833e8bdf) (w 0x842185c30b05a2 0x1a3a0aac1ef02aa 0x1c8a0f7c38d0666 0xaec3914659856a))))) (q (q (q (q (w 0x1e1e1ab838e8f0b 0x223c4c1470b21 0x100c2a0478b83be 0x1994282478d87f2) (w 0x18ce10986328ccb 0x13e2125c1470495 0xaf426f478f822a 0x137a3c9c5290f23)) (q (w 0x37435c4795823e 0x1e6610682388f2f 0x42c2f086ed0209 0x42c3c787970f1e) (w 0x48e09186b88f2f 0x42c05285e1020d 0x1e7609384c28f37 0x130e08584c30f35))) (q (q (w 0x2231cc0550c71 0x1e7e26f879b809a 0x1e7a3d0c0930acd 0x42c08f81050d72) (w 0x168437684ed0cf6 0x42c0938792823f 0x1684376811f0cc2 0x159c290411f8a6a)) (q (w 0x1e7e04984650f27 0x1e8e11b82410ee5 0x165427c80970acd 0x8422b3c5210a4a) (w 0x1cda319c1470c66 0x39c3d2c2390b96 0x240ef86330f4f 0x13b4232879f0ace)))) (q (q (q (w 0x2b43c945678a4a 0x1e8a056c5250126 0x18ce0bf814701d2 0x18cc0da804f0f21) (w 0x51c3d3463382fe 0x18cc00481df0422 0x22056c0bd015a 0x16a612185a90e4e)) (q (w 0x13e2056c0ad0acd 0x159c05684c30222 0x2b62d484f50a6a 0x47a2b3c0550269) (w 0x14a40148517015a 0x13b418d867a815b 0x1bb41218678823f 0x42c08d878f09ea))) (q (q (w 0x1dca08fc4ed023e 0x19ea319c7a302f6 0x5ec15346798a6a 0x75c0f080090d16) (w 0x90c11b823503be 0x198427c811109ea 0x34c06b417b8216 0x1bb427c811109ea)) (q (w 0x35e08f867902f6 0x8d2067c243019d 0x11fc2a341118f16 0x5ee0738008823f) (w 0x35c294423781d2 0xa9e3ca84ec81af 0xc2608586610612 0x12b4330c48103cd)))))) (q (q (q (q (q (w 0x46c27646798a2e 0x33408384f5014a 0x19e2052c0330216 0x1ddc27c40cd87f6) (w 0x35c05680cc8cf3 0x35e2408162819b 0x58e27081470c65 0x1c92270c6610a2d)) (q (w 0x2b425646618306 0x6040ef8238815b 0x2b63c680ac8cf7 0x1a2e293847f0a55) (w 0x119429083150c7d 0x130c2d486788c7f 0xd841a544c38f2e 0x1c9612181108b53))) (q (q (w 0x22261c4c309c1 0x130c05644e181aa 0x47a261c0cd0c7e 0x7841cf854d02c6) (w 0x147208fc17f0472 0x47e08f80d781ae 0x19ec2a3845f0ed9 0x2b408f80d70012)) (q (w 0x35a066c4c3019a 0x130c06680ad046e 0x33602b856c815b 0x149a056c0ad0a59) (w 0x1b7a06bc52507fa 0x17040aa411f809e 0x58e33d800882ab 0x97a0f0c37109bd)))) (q (q (q (w 0x18a42ba437189ae 0xe041a882b50bbe 0x704125438186fa 0x17540c980c28497) (w 0x51c0d744c3830e 0x64c0c344d78382 0x1c38a451d8baa 0x15363188111007a)) (q (w 0x1c522b6c6cb0221 0x18a633d8163052a 0x1c38387a10211 0x171a31fc5210a4a) (w 0x119431f46cb8f16 0x1b231fc5a10d96 0x131c02e806500c6 0x11940c2862b0efa))) (q (q (w 0xe7c2d0863f0baa 0x32606485268c7f 0xe04056863f0cc9 0x1cf21c0c535015a) (w 0x1a4c14b463f891a 0x704125863f069a 0x8fc2328629027e 0x2b41c082090ada)) (q (w 0x92e20185188413 0xa5a0f8c1f10dcd 0x63c37c43818b26 0xa428b45198bbe) (w 0x14aa104c2090adb 0x12b2064c5250192 0x146406b42098412 0x7ac10480ad0696))))) (q (q (q (q (w 0x117c2328521062a 0xc54232851e8413 0xd2c29a81ea8b27 0x150c23f853e83d7) (w 0xb5c325851e8a7f 0x7ac29f859308ca 0x2b428c82098412 0x15dc104451983d6)) (q (w 0x2b40f585190682 0x8dc0f5c45f073e 0x146c2b684ac8413 0x14aa11bc0d70412) (w 0x149c29285170d32 0x146e0f982488a33 0x63c24a80d50491 0xf6438083450012))) (q (q (w 0x8dc1f184c3094a 0x7ac056839f0412 0x135404341eb88be 0xc24004408783be) (w 0x22104c10b0d72 0x42c3a48209014a 0x119417285a8814b 0x42c3c7803f048e)) (q (w 0x29439480090cf2 0x1c92104c1eb06f6 0x8de0528679000e 0xe7c1b084c30191) (w 0x19e42828525080a 0x7ac1048237014a 0x19e42bf845f015a 0x137a064c1eb014a)))) (q (q (q (w 0x1ada08ec4f5023a 0x16b4123806f0046 0x70c08f803f009e 0x14843a082fe809f) (w 0x14d42d482d705c2 0x1ca433c804f0012 0x2b4085878f06f6 0x15fc0f580c9014a)) (q (w 0x13e0f580a50cf2 0xb92037c28b09dd 0x7cc10840a58792 0x9641f4865c8193) (w 0x1c0748714823f 0x96012828883d7 0x1ad2104c3970c8d 0xb842fb423781be))) (q (q (w 0x187414a8348848f 0x15ec183862085ff 0xc2622a839e860f 0x8e227dc61909f5) (w 0xb6c30e451f8c22 0x1c5c084453f84ba 0x15fe38281088adb 0x11f22c9c3290719)) (q (w 0x174c08245ad8426 0x7d404844a5894a 0x12b230cc0c1018e 0x138c28544ad8036) (w 0xffc1fc85468c53 0x191e0e184de8a8f 0x13d4276810d09f1 0xdf600d837c821b))))))))) (q (q (q (q (q (q (q (q (w 0xdfa325c0b50e09 0xffc293437f8036 0x100e201852487ff 0xb1e16381310721) (w 0x148a257c4af0a51 0xf8c338465d8cf2 0x12ce25985288ccb 0x160a153c2a70a45)) (q (w 0x54c36e4325864a 0x1a660b8874c8cf3 0xdfa35ac17f0011 0x6ec3864117822e) (w 0x9dc11446b789be 0x159c084422987c6 0xf0c20c45678206 0xc0e00d83028d97))) (q (q (w 0xc02182c01b0609 0x6c15743018036 0xac600d82b0855f 0xaca156c01b0559) (w 0x6c15e42b38036 0x1a2600d8688857b 0x13a320c01b0c81 0x6c056404f8036)) (q (w 0x6e00d86c8815b 0x17aa364c29f08e9 0xcdc36046dd8d86 0x160c36e81fe8dbf) (w 0x1d540ac46dd8dbe 0x154236fc2c506ca 0x11c22a85430e46 0x11a436f81250a02)))) (q (q (q (w 0x140616584e5056a 0x114024820b0a09 0x4fc12481610e46 0x10441f7847d03e6) (w 0x11a42a8848f0926 0x112c22a8543056a 0xb2c27282c50b06 0x1b7428081590662)) (q (w 0x13ac27d84f68093 0x82e16b86fa82c3 0xc12162c0990605 0x114c02444e585ae) (w 0x13ae14582ac8093 0xa22012c2710049 0xaba138c015001a 0x14061a484fb8516))) (q (q (w 0x150e0d8801302ad 0x12522a8c2650589 0xfbc37b46dd8546 0x1b9e1da83a88dbf) (w 0x30237bc36b0719 0x1b52077c38d01de 0x1bc1a446d581c2 0x15c60a2857080df)) (q (w 0xc0a37cc04b09dd 0x83436a47018126 0xab629782ac841b 0x14a2297c0e50699) (w 0x6ec20747078f0a 0x834004440f8a52 0x12da106c0af0166 0x2402884df0a6a))))) (q (q (q (q (w 0x1440ca44b783be 0x14d422c852d009e 0x118c08481030216 0x1d020cac20d0942) (w 0x1d04181420d88c6 0x1c3608984ec8a6b 0x25c38ac3190605 0x77c11882ec8e4b)) (q (w 0x13b418c85a28e4f 0x24c29085630152 0x39c03f85b28b47 0x1cf42d180088e7b) (w 0x1c9c10884590a5a 0x51c22f817f041a 0xa428b85630b42 0x1494104852c8b47))) (q (q (w 0x14a4106846308b2 0x14ac29385a309ae 0x8262b185a108be 0x137c2d1c2bb0561) (w 0x1140df8529041a 0x6042ae878909ae 0xa428b84a90412 0x11942b185a1028e)) (q (w 0x3a428b41478ac6 0x51c2b186330052 0x1492104c0290a2e 0x1c1c26f420d88c6) (w 0x6bc0228053037a 0x242908737036a 0x11940eb81df0352 0x145c10481470422)))) (q (q (q (w 0x168423185250052 0x77c3d346338ac6 0x51c319814f0012 0x168401485170412) (w 0x19ec39e41478ac6 0x1c54296463381ce 0x13b423184590e82 0x148431980090152)) (q (w 0x8240a3809308ca 0x158c2d080290a2e 0x13e027852c8153 0xc6427c80970a69) (w 0x2f427684590a5a 0x158c23184650a42 0x1c2ec40a98152 0x2bc2cb807d01ba))) (q (q (w 0x1f605480290a2e 0x17fc0a3c21f027d 0x14d611c81dd0413 0x1f417e86ab05d9) (w 0x2a432d80fd0b2e 0xc122b1c0290a2e 0x24c17e845b0e82 0x3f42d982d70ac6)) (q (w 0x2a401485170cb6 0x8260bf82088b43 0x158c2d0817f0a69 0x3f403e83f30b2e) (w 0x2a401485170cb6 0x1a0c0ee813e8a6b 0x1b84367821f0bfe 0xfcc07e85350302)))))) (q (q (q (q (q (w 0xa428b85970cb6 0x117c10fc07d0152 0x2417e81ea8a6b 0x145c10f807d0166) (w 0x14d629a80a90052 0x1bb429a803d0f31 0x87c03e80b30012 0x1f605480290a2e)) (q (w 0x64c11c81df0d29 0x1c1a10fc0e50a9a 0xbb426f817d07ce 0x87c001800500a2) (w 0x1f4084804505fa 0x2a4014851701ca 0x87e231839f0a4a 0x2961ab80a50b9d))) (q (q (w 0x8e425b85230baa 0x118c1cf81030216 0x1f408482ed00a2 0xa428b80e50006) (w 0xf9e17e80050152 0x148c0b685c50149 0x17042da81950446 0x8ac1088459017a)) (q (w 0x144009821f07ce 0x1f408482ed00b2 0xa428b80e50006 0x29617e80050152) (w 0x12a4297828b0565 0x145c0728109008a 0x2f6054807d0052 0xa241da83c5081d)))) (q (q (q (w 0x2f41c283870b06 0x8d40d484b70a46 0x1d0426f8505014a 0x14402c8015001a) (w 0x42417e84a10006 0x39403e81030216 0x118c05480290a2e 0xe0404340a5843e)) (q (w 0x1e433683d5053e 0xd5c29785cf046e 0x8e422c804f0a46 0x1284052869503be) (w 0x39403e810905fa 0x118c05480290a2e 0xa7c20d407988be 0x18fc1e1852f0d2e))) (q (q (w 0xb8c23387a50e0e 0x1b3c0d385b305ba 0xfcc0228239046a 0x165c02a84df00ae) (w 0x42403c82fd0a4a 0x1f4014851701ca 0x12341ed40878152 0x17dc2d981810dc2)) (q (w 0x21c0f18085073e 0x165c084805707e6 0x2a4072807d00f2 0x15ca043c0290a2e) (w 0x17dc052c3510c2a 0x40c08586cf010a 0x165c02a84df07e6 0x145c072810900f2))))) (q (q (q (q (w 0x2f6054807d0052 0x137c081810b0149 0x145c072810900aa 0x165c054807d0052) (w 0xa7c33640a580f2 0x1154052852f0d2e 0x2f42d982dd05c6 0x165c1f98057010e)) (q (w 0x145c072810900f2 0x1f417e80a90052 0x1f6320852280f3 0x1482043c45b0a49) (w 0x39405440a588ba 0x196a05ec0290a2e 0x1e43a5416d88ca 0xb841ab85f6832b))) (q (q (w 0x18c411c845d0d06 0x1e429080bd0c22 0x165c01485170152 0x117435540bd832a) (w 0x145c325816d01fa 0x2a405b85970052 0xd3a0b6c0790a42 0x4241f980850516)) (q (w 0xabc0ca80a902da 0x11402a84df0572 0x2f429184a90212 0x2a40b681950b2e) (w 0xa428b80a901ca 0x119428f8596817b 0x2a403c8521017a 0x2a407280290a2e)))) (q (q (q (w 0x199a014c0290a2e 0xdc203cc2c90586 0x97415f869f077e 0x1d8c35440a984b2) (w 0x5b63238504817b 0xb920cac1c10a09 0x6414441df8e1e 0xd2200cc157001e)) (q (w 0x1274324415789d6 0x88e2598522843f 0x149429585dd0a15 0x12421c0c505053f) (w 0xf0c1c2c2d50956 0x145c0f686a487cf 0x84c22c8453053e 0xfce2a181ae83db))) (q (q (w 0x11640f685050b0a 0x145c0308380881f 0x87423e40618426 0xcdc111421d884a) (w 0x6d42824381895e 0x12ae229868c8953 0x12de2c686c30d79 0x41a275c2250a31)) (q (w 0xc0c0498161005a 0x1164016c6ef026a 0x1494132833d0446 0x96c12c869706c2) (w 0xcac29084eb0a0a 0x1c741f083130b3a 0x88c2ce8453096e 0xcac23b85748657))))))) (q (q (q (q (q (q (w 0xe12195c2230b3a 0xf8c2ba86cb08f2 0xf9a19ec2230b3a 0x88c2ce841908f2) (w 0x134c0b984b4870b 0xeac1dc83d102b6 0x141424e849b074a 0x11a418981e9005a)) (q (w 0x148413282230812 0xe5c312845904e6 0x149c2ce84530a56 0x62c01e81ea805b) (w 0x4fc35281c102b7 0x114c34b848d005a 0xcd41f783e108b2 0x167411183ed0642))) (q (q (w 0x121c34b402d84b6 0xb42d54173888a 0x145c19e8385096e 0x88c2ce85250656) (w 0x16da016c59d08aa 0x105423a41e98936 0xb42ce82230aaa 0x9ce262861c83d7)) (q (w 0x1a74161832185d6 0xb0e01685550446 0x149c16b84430855 0x126c33a8349091e) (w 0x14ac16782a30e06 0xcae2ce822308a6 0xa8c1508525073e 0x7ac16182cf08a6)))) (q (q (q (w 0x9f42aa82230b3a 0x1d1409f402d805a 0x88c2ce81bd0382 0x9f602282ae83d7) (w 0xb415f838304e5 0xa860ac802c84e7 0x9ce15082eb04e5 0xa8622085e50dd5)) (q (w 0x26627680990a15 0xbcc19042c38606 0xd5c34b42f384ba 0xe0e016857b067b) (w 0xe0a1c2c3670d25 0xb41798385098a 0xc9c179833c8707 0x1b0a19ec02d0706))) (q (q (w 0xe0c139833d06ce 0x160c2ef433d805a 0x9cc19e857508f2 0xcde0168383066e) (w 0x12417983a306e1 0xb413983370846 0x1b7c09f42838506 0x9cc1418525077e)) (q (w 0x9cc20c84950bf2 0xc4c2a8808684e7 0xcdc2bd85210a16 0x18b4276845f005a) (w 0xcdc13983ed005a 0xa0e22d833684e7 0xb0e290845f0585 0xb0a179c4870831))))) (q (q (q (q (w 0x1484141852504ca 0x9cc2c183250672 0x9ce0168313066e 0xa0e09582c1071d) (w 0xe0412f83670d91 0x9cc257802d0662 0x97c1b383270956 0xb41c084af0662)) (q (w 0x114c257402d84e6 0x27c272815684e7 0x115c28587410a42 0x12bc24e845908aa) (w 0x12cc2b98389056a 0xab20abc223005a 0xd1c18884550e82 0x9e4145849d01fa))) (q (q (w 0xe34095829b05a2 0xd5c1c4815709f2 0x3f6257802d0446 0x127422b827d03bd) (w 0x114c14584f3056a 0x55c27c838d0256 0xd2c257802d0712 0x3f6111835701fa)) (q (w 0x13cc07e82730d4d 0xd5c1c4838d0256 0x13e411184af005a 0x4941c640fd82ae) (w 0x15f439f415786d6 0x564179866a8447 0x169a139c44b08e6 0x1bc42ea85c5075a)))) (q (q (q (w 0xd8c12481930272 0xa6c30e83e3031e 0xd242e7866b0712 0xb42ce815706ae) (w 0xe1c2ef861c84fb 0xb5c13e8273057e 0x1b0401680fd0446 0xfc40ea4273805a)) (q (w 0x112c12486df032e 0x75624785f9092a 0xab61f683e30c39 0xd2c2e780d103aa) (w 0x1dbc39141d58692 0x10943a3847c8587 0xb0c29242f3805a 0x141422b84550a42))) (q (q (w 0xc9607e81c10587 0x1154292839703d1 0x17520f4c52b0a4e 0x124422181e9085a) (w 0xc9409f81970322 0x142c15a82c903a2 0x145c22c871d0ce2 0xbcc229852b0936)) (q (w 0x9cc0ea858d0782 0xc9e07e82d704fa 0x18c401e817d0b65 0xcc6072834f0482) (w 0xcde003803d0e11 0x199415a82c90649 0x116419b85b30aea 0x3941a78331027e)))))) (q (q (q (q (q (w 0xf0422982f3064e 0x9f413981d50b1a 0x1412193c0fd05ae 0xdc0f681090c06) (w 0xd7c1a28297007a 0x640da433d88b2 0x103c28285e1082a 0x145c030818d053e)) (q (w 0xd3c06f80e501c6 0x11f422c8213067a 0xf8c246848708aa 0xf04229832707de) (w 0x9f413981d50b1a 0x84e07e802d05ae 0x105400c85e10b99 0x103c22c80610a0a))) (q (q (w 0x63422a847d03da 0x114c1f7848d090e 0x9ce2ce802d0782 0x65c248844303d1) (w 0xad41648325027e 0x116438e86710a16 0xf04229827305e6 0x167407e81d50b1a)) (q (w 0x39428b80e301be 0xf8c18483d884e7 0x3f4229834f04e6 0x110c3ba42738b3a) (w 0x64424885170baa 0xc9409f81970662 0x116415a82c90a16 0xf8c2ba866505e6)))) (q (q (q (w 0xf04229852b0936 0x167407e81d50b1a 0x6dc3b7874c853f 0x5d438e86710592) (w 0x7542c684a10a2e 0xa7c29380fd0b3a 0x114c22c833682eb 0xc262ce81d5068a)) (q (w 0x1412192c1c1027d 0x5d433883278e72 0x16341e082f30612 0x7541af829f052e) (w 0x5d613980fd0b3a 0x121c22a833d08f9 0x9cc14f8175091a 0xb40ea858d0782))) (q (q (w 0xb920bac59d01fa 0x1674229825b08ae 0xf8c1f68297000e 0x4fc19b806083ab) (w 0x190c23e81f308b2 0x75412f844b08aa 0xfb41f78347052e 0x1674016845307c6)) (q (w 0x124c28d847c83ab 0x97c2c6844b0a5e 0x9ce389859d005a 0x4fc282821d0acd) (w 0x7640c6806103da 0xd0c246800700fe 0x116422b869705ca 0x114c1f1845508fa))))) (q (q (q (q (w 0x96c389859d005a 0x1861f783ed04e6 0x96c030845702e5 0xfbc2ce81d504e6) (w 0x1482030c3e307da 0xb6429583970ca2 0xeec12f85810a4a 0x149c03083b50782)) (q (w 0x3f424e83ed07c6 0x149a030c1750b3a 0x19d429584430856 0x16041cf85250d36) (w 0xf041dd86670b1a 0x10820c6c59d0936 0x65c1cf85250656 0xd7c32984950336))) (q (q (w 0x7562ce845304b2 0x1254139c1970835 0x142c3af81e8853f 0x124422184590ce2) (w 0x199c14f834104e6 0x145c2ce845303aa 0x7a42f183d883ab 0xd8412484910886)) (q (w 0x116428585170682 0x1674179845303aa 0x754217848e83ab 0x145c22c850b03a2) (w 0x634229852b0936 0x3f4109817500c2 0x7ac16141d58b3a 0x106420d82b50d3a)))) (q (q (q (w 0x1674247844b01fa 0x3f41098175031a 0x69c11c41e980c2 0xb940ef8691010a) (w 0x106c2f1845707b2 0x3940f4834106b6 0x1840c6845303aa 0x167410980fd02ea)) (q (w 0xf0420881fe80c3 0x14bc19b82ec82eb 0x11f40f9824901ca 0x112c11b82d90bae) (w 0xd5c156866b08b2 0x55c1f783e302ea 0x1840248423005a 0x112c32a404981fa))) (q (q (w 0x18401683570cd6 0x183a024c04901fa 0x264182820304c2 0x118c250850b0c52) (w 0x12411181290426 0x5d6030802d01fa 0x5040b8819f0951 0x1c8c1d583d1008a)) (q (w 0xe5c132849d0936 0x6340ba8524831b 0x149c1d083e10822 0xb642ef848f0a42) (w 0xe2433582b505de 0x124211835704fa 0x126030802d01fa 0xb407e853f0cd5)))))))) (q (q (q (q (q (q (q (w 0xd5c024852b00c2 0xd5c335417580c2 0x5d41f18657031b 0xb407e80490a56) (w 0x1d94249404980c2 0x19ac16581330486 0xb411180490712 0xd5c07e859d070a)) (q (w 0x167429585f30a2e 0x142c27680950c52 0x12ea030c04909f2 0xd5c1c484950596) (w 0x17cc28b806107c6 0xb42ce82230a56 0x12427c84ed012a 0x117407e850b0c52))) (q (q (w 0x5d61ab859c80c3 0x19ac15a82d90a01 0x137c02381750712 0x4c402484f9093a) (w 0x167401680fd0446 0x4c423280608263 0x74c00084ca80c3 0xddc102846b063a)) (q (w 0x5042858635013e 0xabc1d9828d08c6 0x99c13180bb0a4a 0x1924099826104ca) (w 0x184290837b01da 0xb5c17382cb09be 0xb6c1d0852b0926 0x123c20885df0a4e)))) (q (q (q (w 0x13e415a850105de 0x56424e84a10092 0xb42ce8223070e 0x13ec1a6400181fa) (w 0xe1c15a849d0002 0x167407e802d0446 0x6016859d0d82 0x11c26f82cb0d81)) (q (w 0xb42ce84f90002 0x18d2000c04901fa 0x1a74208844b0b5a 0x1a8c35d406180f2) (w 0x1b41e18165027e 0x14840a08061083e 0x115c2fd81b30a16 0x70c022845908aa))) (q (q (w 0x12c282804709be 0x124016800109f2 0xf0420f406181fa 0x1841ad858d0d3a) (w 0x11c28284df0386 0x12407e84f90096 0x56c0c440618002 0x11f4246845703da)) (q (w 0x115409f842505e6 0x70c0e281c70a0a 0xf0420f84530aea 0xd5c1af835b04be) (w 0x4c601680fd0002 0xa2422b817304f5 0x7242da816908fa 0x97c1e0841f0aea))))) (q (q (q (q (w 0x3f4000835f06b6 0x15920acc131005a 0xf3c28b415b80c2 0x644357844302b6) (w 0xe5c0ac83ef04e6 0x126c28284550a4a 0x114c2ba85270a56 0x97c1e0841f036e)) (q (w 0x3f4000835f06b6 0x9413885da82b3 0x642928457072e 0xf8410e845908aa) (w 0x7040de871d027e 0x149c20f813102b2 0x14ac24e849b0aea 0xd6c12f83c108a6))) (q (q (w 0x401680fd06be 0x99410f401986ae 0x115422b85250a42 0x137c02484f90002) (w 0x97c00c82b50592 0x6607e835f06b6 0xaca012c4590001 0xb604f83050cd2)) (q (w 0x99401680250a15 0x424e84550a4a 0x12427c801900c2 0x8da000c0010c2e) (w 0x12b200cc25f0b1a 0xff429c40258002 0x1261f18276805b 0x18600080290959)))) (q (q (q (w 0x3f6126836503dd 0x4c623d81f70441 0xdf20acc3bf083d 0xbe4048415b8002) (w 0x62c305856c82cb 0x5ce00a826e82d3 0x7920bac0e50b0d 0xce41634189810a)) (q (w 0x16620cfc7570b06 0x12420d3c3e90522 0x17520e9c23f0c5e 0x9e40b941d58302) (w 0x52c0ac81b30766 0x4b407e4173877e 0x1aac22d860281fb 0xe841d9412d82fe))) (q (q (w 0x432f41df88b6 0x7ae17185b283d3 0x40a0f6c3e30cd9 0xe641d241ef8d9a) (w 0xd24169834a83e7 0x7fe1fa806083ef 0x17d208ac1150a45 0xd2a109c6d5030a)) (q (w 0x10cc11a821d8916 0xfbc2d3421f886a 0x9b41d942378272 0x9860e086f2849b) (w 0xdf2131c3190589 0x27c1824267862a 0x39c26a85b284db 0xc541b9426f800e)))))) (q (q (q (q (q (w 0x81e1b0820684e7 0x15d213bc56f0599 0x14aa13ec06d02d6 0x4942ab428d8ef2) (w 0x6c40af855c853f 0x1994024415f8302 0x1ac2156c06d0093 0x1362161c3330672)) (q (w 0x109c2e842c58486 0xbc08442c78936 0x135c39a81ae805f 0x45427e41d783ae) (w 0x158418041158f1e 0xa1429d42cd86fa 0x6041ed4285850e 0xb4e18a865e850f))) (q (q (w 0x5ca16dc22f0ad5 0x4f410c41738382 0xd5c2bd866a8433 0x9be0ce826e85cf) (w 0xbce12d82d90df9 0xc42105c2650415 0x49c08142f98682 0x422184c0e5014e)) (q (w 0xc6607280590166 0x149a18ec47f0a4d 0x1972195c5170906 0x117c34543318b52) (w 0xcde229868a8667 0x2219ec2430d01 0x41401a80110bda 0x197407282390206)))) (q (q (q (w 0x43c26f43418216 0x1d5c087c4f509f2 0xd041ab8175021a 0xd06195833d0216) (w 0x48a1a1c35f0d25 0xfe42d141238196 0x7ae00381ea86b7 0x69212ac2550341)) (q (w 0x94c10141a5880a 0x13e000804e8407 0x822129c33b0585 0x96c13b420981c2) (w 0x84e003821284ef 0x692161c0290d6d 0x3a43c041a584a2 0x82602b820884a3))) (q (q (w 0xb0a13bc25d04ed 0x1cc23742c3880e 0x1102039c49b0602 0x9941364363843e) (w 0x86e051821a86cf 0xd5c24784cd0711 0x6cc1808313062e 0x87c15082d705fa)) (q (w 0x5c04982fd0d16 0x2e434584530212 0x2e6084833305fa 0x2e403f821d0541) (w 0x1a2c22982fd0212 0xb8c00440b9846a 0x2e402c821d8b66 0x39411c817f0d16))))) (q (q (q (q (w 0x8e412081688173 0xccc05c80e50c4e 0xc5400d40b985fa 0xd34229852d0ae6) (w 0x1a2c24d85c7007a 0x6e07282390682 0x6c0bf821b0439 0x2e434580e50472)) (q (w 0xf606885ae8037 0xd9a00dc01b0655 0x145400d850305ae 0xcdc22d85450666) (w 0x70c3bf40b98d16 0x45c2a784e70ce2 0xd5c119853d0962 0x18741a8848b090e))) (q (q (w 0x114c1a0849b04b2 0x6b409f40d18d16 0x14142738241045e 0x1ab40258047092a) (w 0x34412f858d00de 0x3a4073800904ca 0x111c22d821f0a8a 0x114c28182a10892)) (q (w 0xbf434584a30172 0x1be2023c32b0036 0x6fc09f406f8e86 0x904037850505b6) (w 0x1ab42f384950516 0x136c26f406f86be 0xdc4145806f0a52 0x97c22d85e70536)))) (q (q (q (w 0x99c291406f88d2 0x96430e835106ae 0xd04251849b00de 0xa8410f84470892) (w 0x1a2c023846905fa 0x11e00d84f90656 0x13e42858367010d 0xccc345804705ae)) (q (w 0x1a2c052801b8036 0x1be16c82e6808f 0xc8205cc3c50841 0x3463c3868f057e) (w 0x16a08bc1f1027d 0xd3a0b4c005000e 0xa0a0d6c34d0e32 0x13fa10dc5230ae6))) (q (q (w 0x148a10ec511013e 0xadc294411d823a 0x8d62518720843f 0x87212cc4530519) (w 0x87618086fb04ca 0x156a141c3150149 0x54c0da429b81b6 0xb041658276836b)) (q (w 0x9de047873b0af6 0x302150c40500c1 0x2f20fac0c703ea 0x12b205ec3e30cae) (w 0x70439942b784b2 0xb0639284ec857f 0xb9e350868b00c1 0xfbc173846307e9))))))) (q (q (q (q (q (q (w 0xd5c12086a1092a 0x18b43ae42e788be 0x1a2c0ee80468603 0x15cc18383888643) (w 0xd0c26243418a46 0xdae1b285e886bf 0x1c6c39680a10da1 0x722050c6390e5e)) (q (w 0x107a1b8c06d04fa 0xad42f881b70dce 0x101c1ad82b10a52 0x114c296435b84ca) (w 0x41bec26706ef 0xe0e21f80468703 0x11c1a5822d0ea5 0xe02116c3830656))) (q (q (w 0x41bf43818cba 0xe0402684df023a 0xd442b9835706c2 0xdc30f8521045a) (w 0xf8c3b0422d8066 0x133c15985290e82 0x1143a182b086ff 0x148c26f82b90946)) (q (w 0x163422e837e8563 0x162c171834f0516 0xac4028804d0012 0xac629180450946) (w 0x116c159c7410565 0x100a1bfc28b008a 0x142a1bfc37f08b6 0xf7c0b8845f034a)))) (q (q (q (w 0x14942f08505008a 0xdfc1a782e308b6 0x117c286850a834b 0xdfe02c85050a4a) (w 0xdfa158c3570561 0x14840d283950736 0xe062cf806086ff 0x6921c1c58b00b2)) (q (w 0x100c25641a58736 0xa40008383034a 0xdc158834c834b 0xd2a1c1c45d034a) (w 0xe0c00482e30562 0xdfe22e81a506fe 0x155c1c684c50615 0xa2c148807d0602))) (q (q (w 0x1c8c043407d89be 0xd242af85290576 0x96426f82b100fa 0x162c07280ff00a2) (w 0x14840d284a306fe 0x137a03ec04508ba 0x117c28540ff86b6 0x117429080ff034b)) (q (w 0x11402c80510a0a 0x29207fc45b0a4a 0xd441be42b18e46 0x692180c0010692) (w 0xc0416b830b84da 0x14c28283750516 0x11415882b909be 0x149429080ff09f2))))) (q (q (q (q (w 0xac622d845d0e82 0x692180c28b0565 0x148427c81a589a2 0x12f40f9435b88ba) (w 0x160c1448257076a 0xd2415a829904ea 0xba4277828b0e46 0xf2c211804505ae)) (q (w 0x148420184f9001a 0xd6c18985230a4a 0x3fc22e87410562 0x1d04185801508b6) (w 0x117429080ff09f2 0xce430c41f388b6 0xd4c1ac8583021a 0x19641c542578216))) (q (q (w 0x18b4105862084eb 0xc4c181809709da 0x13e43a0825704ea 0x42c22d85250a42) (w 0xddc18a81a4812f 0x13e43a085230a42 0x3422d845d012e 0x3fc02280050022)) (q (w 0xcc270409783e6 0x6962b486ce81ff 0xa2c20180450565 0x7ce04b80ff069e) (w 0x142c0278645056d 0x4201874104da 0xbf427c80970052 0xbdc1ac85230746)))) (q (q (q (w 0x7cc16b82e30012 0xbf403e809701fe 0xa64391404f8746 0x160a07fc4ef051e) (w 0x132407f41f38046 0xc1404d809d0972 0x9b4285409b89f2 0x100c3a0809a813b)) (q (w 0xac01b834f05ae 0xbf403e83cb008a 0x100c180402b8746 0xac00482e3069e) (w 0xe8c17e8097008a 0x15cc133852c8057 0x12b4374825906a2 0xa400084ef0516))) (q (q (w 0x9d40f980c08137 0x197408686210c5a 0x1d0402d809b0216 0xbf427c80450806) (w 0x1dc03d80090746 0xcc00482e301ce 0x1f404b804f0056 0xe02015c0a5010e)) (q (w 0x18ec3944033833a 0x1492027c10b023a 0x11b202dc4610542 0x16f42634077874e) (w 0x1da03ec0450e56 0x101422b852d0002 0x142c2308525028a 0x1de22e852b08ca)))))) (q (q (q (q (q (w 0x6140db807d0e99 0x14a42ea85c502e2 0xa3403b83b5076e 0x14b430380290d16) (w 0x1174230852508ae 0x18f415a834080ef 0x14a41db80010816 0x181c1ed85d507c2)) (q (w 0x118429284570a5a 0x51420280290b86 0x149439580330d16 0x1174232850b08c2) (w 0x13b418d821a80fb 0x1dc072830905e6 0x14b4161805b051a 0x14940a2845d08ae))) (q (q (w 0x1f4232850b08c2 0x7b413d82f880ef 0x61417985bd04be 0x17541f180e507b2) (w 0x117422b84c3098a 0x181c33a807d033a 0x117402d868b00ee 0x9e0b7802680b7)) (q (w 0x1de26f80fd0e19 0x148403ec00105a5 0x26e1a8818e810f 0x1dec0d482170421) (w 0x3fe10b835c814b 0x246062813b0121 0x53c0bb81bd035d 0x61609d826882df)))) (q (q (q (w 0x92097c12f04ed 0x94c34541f38d16 0xdc436f80c28417 0x86e3398494842f) (w 0x5e00b80110ab9 0x1252129c63f0bbd 0x54c1b44257868a 0x96c343818c84d3)) (q (w 0x96e22e852a831b 0xcfa13ac61f0d09 0x9de1f1868705ea 0x14aa13dc45b0a55) (w 0x10d437f428988a6 0x5740d140818102 0x3420a1c1430c6a 0x13b2068c22306ae))) (q (q (w 0x108c2334095812a 0x68e218852a82bb 0x51a111c67f091d 0x51e0c086d902be) (w 0x1402385690d15 0x944176428d800e 0x4340cf810e84a3 0x141214cc65d051f)) (q (w 0x41bc42a18d9e 0xace16f852a8563 0x11420eec1dd0a55 0x15a429542b78846) (w 0xb7e21183a085a7 0x14aa174c43b0a55 0x10dc29542f3887a 0x79621181e485eb))))) (w 0xb9217bc00108dd 0xb8c29542e58846 0xbe621f852a85c7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,129),(5,121153815958616096782777132909099325988878),(11,1058448728514551943),(12,112163609108627),(13,128654806835287),(14,131956429430928),(16,65289410570967669760229511),(18,8188182590),(19,128102769434758),(20,63),(21,16309379215),(22,1053965465556934752),(23,6936818032266620067982),(25,999471),(28,788217906391654539),(30,87421711753366),(35,15704932475),(36,1085496716839846064),(39,123154967150625),(45,1761327),(47,123159598211216),(48,999534),(54,132506923434160),(55,1085491219684548812),(57,20439334824658866588895419905951989782),(58,544757696257681158551681302668),(59,8892344039765488967711),(60,1121528814205804689),(62,544988887064903712),(64,134702389682331),(65,132505916514461),(67,963836847220981792),(71,123708816728209),(72,4381525416582241217224683948228744),(74,83566574952471),(75,133606434529415),(76,100065759387671),(77,132506923212893),(78,819702966440738847),(80,8892118861434395500689),(82,3793263735438554786575352534868118),(84,9150670557277851328681),(86,74962256289190918019350625),(92,8892393607402762928297),(94,8966203116540755804329),(97,1117025764669620397),(100,6973693518111768363158),(102,7932924206644854997131),(103,102815075917981),(104,16175079584),(107,15705358447),(117,837756402579759239),(119,557138306314228841378277933192),(123,8117346603139205382289),(126,132506251927705),(127,55315034689386229911437448),(134,86871888822305),(135,86871888756769),(136,6936818045460759527558),(138,123155906756641),(139,120958292951208),(142,123155772473377),(143,134156191015117),(145,824246153520504977),(150,56523997470041351514079371),(151,123709487816849),(152,1103501218134016168),(155,12550750365),(161,272373105067004267623121936398),(163,1058448728514576526),(168,1013431426757615773),(170,467997858884264306003884032134),(171,123709554942109),(172,1085494517749383337),(173,53332488683552),(174,1117019165787865203),(175,1058448728514699406),(176,963870386419859479),(177,71031291808897980798419078),(178,995394484165582994),(180,86871284777103),(182,132503029792784),(183,8892172917275381571719),(185,8892371099301103132841),(186,123707608793247),(188,6862977020473640075402),(189,102814740201606),(194,131953543487632),(195,8892389113697733558444),(196,1089987120515678387),(198,132506923573449),(199,132506923532469),(202,132503030800430),(205,1121528813870096557),(207,15100747921),(209,16443531378),(210,73450914353572713774268550),(211,129206375112879),(212,842273747646120104),(214,1089988771125084306),(218,1040427732599685255),(221,131951059410991),(233,129754922918058),(234,1085496717980688559),(235,72844680538322124993282214),(236,111063292403859),(237,846779546430816403),(238,102816485367922),(239,1053969871657287846),(240,648574977700454447),(242,819754100241612915),(243,1499250),(244,53332220182560),(245,133606367510675),(246,9150675064176684794068),(247,720663362091008134),(248,14765433011),(249,133056611336254),(250,7969808679346279465096),(251,8117513250619136376978),(255,131957100691578),(256,391843957598208031),(257,252231818252902422),(259,13557522589),(260,842272098110136459),(261,1089994819445661819),(262,1499238),(263,680096875953184838),(265,73148682898672905106964619),(266,4464621029226963197977),(267,74962330125735401027387536),(268,1089973926376087722),(269,120959903695019),(270,8486322015905900060754),(271,16106922065),(273,1094504467595493546),(275,549472143847866410),(276,9150670557278186832060),(278,1094503361909186683),(282,554004881271414801),(283,1117025214175510701),(291,120960708993171),(293,126456320352314),(294,8560329705973458714759),(295,129206710657163),(296,73148646126784696070324367),(297,1099010816001679536),(298,4058499894839557218318),(299,129755996717211),(300,16711630971),(301,1761394),(304,1085494515534741673),(305,544983388365709337),(307,4722911471757045719072),(308,8671010148973494280327),(310,391858252256043039),(311,128655411011631),(312,8560262142083443318919),(313,544997683829071904),(314,64987216131165294085488786),(315,9150670557277314531480),(317,1892466),(318,132506923434153),(321,133598783742041),(322,131956428898385),(323,1062978719843836079),(324,2039922),(326,128655411011707),(327,123705662603297),(332,10604478497),(333,123707608793245),(334,1117025764266959021),(335,1013430875927601309),(336,1058448728715903022),(339,123155504037921),(342,132506923270320),(343,60478508843022),(344,8187666463),(345,14430134386),(347,1117027411990839411),(350,508960090112655377),(351,1085496718316134569),(352,684613669652840479),(353,131951059394598),(354,102816283877533),(355,37178933583177474428526617),(358,46548366858543641076695062),(361,842271545871089778),(362,136905036882101),(365,851283145722814619),(367,15705333875),(369,14161174642),(370,963886882650996851),(371,123707608981677),(372,15235440754),(374,8929278091646307811466),(377,15235178610),(378,134705409843314),(379,66528238829624),(380,14161436786),(383,120960373588107),(385,48384350666774),(387,129207717535959),(390,123709487792275),(395,1117015867252736089),(396,842273747377578119),(398,15704481907),(399,1085491220020125856),(400,128655411290235),(402,1085466478122492076),(403,132503232192558),(405,15704998011),(408,1008921775856369697),(409,15704973435),(410,136903761952921),(411,16712024187),(414,12550815901),(417,136355684163789),(426,129207717437594),(431,1117025764670005465),(433,8966135548799899549850),(434,123709890822301),(435,463918595878346783),(437,1013424278790725789),(438,14832697501),(439,132503232192657),(441,62128917250080),(442,463918595341410335),(448,1425530),(450,1117025764669923533),(468,468430991934283823),(471,1049465718582927530),(472,16309387477),(484,1080987619922960528),(498,132506923409578),(501,87421443252359),(505,8486322025807343861928),(506,131957100691567),(509,131956831797359),(511,1917039),(513,1884271),(551,9150675064174335721653),(568,85768416796697),(578,1783493080055103546),(587,9150648031032437604531),(591,1843421),(594,1058470167984726155),(595,1094477526070542490),(596,93469629595694),(600,62128917282848),(607,12685107368),(608,3252579),(611,102815008735374),(615,62128917135374),(619,1085468127255675049),(622,86871082655759),(625,136349642858551),(632,968361341395034254),(633,131955691233424),(637,111607812849678),(643,4058747620858488348719),(644,119311441690777),(654,8892389113697934983342),(664,544992186270933014),(665,129206240559238),(675,16108044399),(676,126451958292585),(681,508963389251969098),(682,14832836817),(683,123709823721632),(684,752161617890566242),(686,1058448728514674830),(693,842269899086971035),(696,36574175502955779451183151),(697,1810528),(699,132506923581642),(700,968361891486449817),(701,123709622509772),(702,1085491219751575712),(703,6604650535400697315462),(706,101716571013289),(708,15772262554),(709,10671579270),(710,1810632),(711,9150593984536427307062),(712,1058448728581857446),(713,1013430876867133593),(714,842269348257251467),(717,118208238706835),(719,1425519),(722,4058499894839288782862),(723,9150670557827942449320),(724,14094147738),(728,136351858475181),(729,128656954572938),(730,833263249520951440),(732,842274846889312426),(733,65289669010057027776749704),(735,851282596235452572),(739,8633918497494601515146),(740,1053960520640651402),(741,102816485359770),(745,129207784038539),(746,132506923581610),(747,16376406204),(751,134156593750236),(752,96217938935951),(753,2040035),(754,1859767),(757,136904298930380),(758,128653599170707),(759,74962330121226302499750032),(760,463901001410535438),(763,120960373448851),(764,15839494325),(766,968376734960574611),(768,6973675491067398676618),(770,968370137823658119),(772,1103514963975757970),(774,1085497268072218825),(777,102816283967647),(779,2039894),(781,15101214874),(782,128657626120396),(784,129207717478605),(785,846779546028318867),(788,136351656902713),(789,100615985488010),(790,123709622419609),(795,15772434637),(797,87971601817742),(798,62129655578721),(799,132505983754416),(806,792729753094414482),(807,115462278439051),(814,123155906789409),(816,129207784300683),(817,968383331963191431),(818,132506923376816),(819,136905037021384),(820,14764630091),(822,1117025764334338260),(823,1117025763595649177),(824,132506990485680),(825,15906463915),(826,132506923581645),(827,136355885252787),(828,1040428282691068039),(829,8670811988390866796691),(830,8966108527751958323354),(834,8929066404872709161106),(836,70375925309487),(838,1089992070465749194),(844,770149624362426382),(846,132505379938449),(853,8929066404873044705419),(854,15906521293),(857,990907379427532979),(858,842269349062525062),(860,824246703410593939),(863,1058470170803527819),(866,52594139911488624389079174),(867,792729753027223687),(870,87421711769734),(871,1058448728716075162),(873,1094503917571096746),(875,115462278439071),(876,102816485294234),(877,134156593750204),(878,120960306487484),(880,1058449279075868826),(881,87421443268750),(882,8486322025257252274310),(886,102815008776326),(889,1040428282691272873),(890,103366643761299),(891,123709554950301),(894,14094499994),(896,83019034189894),(898,98416425255046),(901,87971601719435),(903,116009148244110),(904,13557276826),(907,963870386017198219),(911,129207784546474),(913,56630687957006),(916,123155906691105),(917,10603585551),(918,788217906391621767),(920,436896997308571670),(921,1085496718316142761),(928,15436791879),(929,1990727),(934,279249568330498062),(935,716156463526068362),(936,87421443301514),(940,576522881958805552),(941,1085491220019675281),(944,1085497268072161425),(947,1085496717980688557),(948,103916399591592),(949,132505916629165),(951,9664061455),(952,1085496718316085393),(956,12483256435),(957,98967926169768),(961,1035914781552861214),(962,508963388580306958),(965,842273747645841542),(966,16108011631),(970,79171347030041),(973,716152614832693382),(974,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1032180c4390a55 0x78c29543058002 0xc26211860883c7 0x19b2185c423073d) (w 0xec4295431b8846 0xcfe211868c8673 0x1aaa1a0c67d0a55 0x108c14e434f8846)) (q (w 0xd4e3a1852a853b 0x19ba061c4230185 0x4344435b8846 0xda6369852a86bb) (w 0x113a1b8c4230bdd 0x405643778846 0xd0e2118342815b 0x14aa1bcc4230709))) (q (q (w 0x108c176437d894e 0x7b621181ec85db 0x1d620f5c1eb0a55 0x108c109437f8002) (w 0x99e00082668427 0x1a12000c0010599 0xd8c29542cd8846 0x866211821886c7)) (q (w 0x14aa0d6c4230359 0xa0c29540bd817a 0xae015852a8507 0x85a116c22d0a55) (w 0x108c10542178846 0x6960d2852a8417 0xd7a0c4c4230311 0x25c295435f8846)))) (q (q (q (w 0x7ce21181f2812f 0x942111c2230a55 0x39430242518846 0xe163c680248707) (w 0x16ca1c3c5470049 0xb340d242b38566 0x17543c6438b8302 0xe5e03084610616)) (q (w 0x941cdc46101ad 0x1821cbc029072e 0x96c1cb81810736 0xa3433d850a872f) (w 0xe5c07283830012 0xc2c24682868737 0x694370824708c2 0xe5c0728383051a))) (q (q (w 0xe2c18e82b2848f 0xe5c1cd81fd048e 0x4b2123c0e50706 0x91c066859500ae) (w 0x60c37240cd81ca 0x141202bc00300ae 0x1d440f7412d8802 0xd24175833e8307)) (q (w 0x97c152807483df 0x65c0d1849080eb 0x68e2c683ef0ce2 0x6a123c2670a45) (w 0x152c09680250cee 0x4742ea8491048e 0x6f43bd81970052 0xfbc09c813d038a))))) (q (q (q (q (w 0x19c41ab836106a2 0x16341f783390a42 0x8da00dc25b0346 0x6c24a819704f6) (w 0x96200dc28907de 0xc2c030831d0ece 0x167a0d1c4550036 0x16340d18671037a)) (q (w 0x35c01241a387de 0x64c12c830b0baa 0x68c24a876b0336 0x66e00d802907de) (w 0x66c0618197046d 0xebc28241a38036 0x106c0c9852706ba 0x30c0cb83ef0346))) (q (q (w 0x90428b801b0336 0x71600d819b0186 0x106c0e283ad07b5 0x30c0cb81930346) (w 0x6e1f7801b0336 0xfca013c0270189 0x148a061c13902ee 0xd5c09cc4ed08e2)) (q (w 0x13ec0d6419786c2 0x1140f380e508ca 0xaec2f08505080e 0xb320cdc05109be) (w 0x68e07280290d32 0x149c3a683cd06fd 0x11401481a3012e 0x178428284090376)))) (q (q (q (w 0x9402884df0576 0x178428284070052 0x1e14106419b8336 0x8b20d1c4650a42) (w 0xd401b82cd06d2 0x137c0d186ed0702 0x17840cd8009009a 0x17c429241c5808a)) (q (w 0x6ec0d1850b038a 0x66c004804d09be 0x11420485e10a0a 0x68e24685f68337) (w 0xcc20e2c4cf0ae5 0x3841a7420d8c36 0x6d602c81b4845b 0x37437a81ab005d))) (q (q (w 0x54c11680090ed2 0x14a20a5c4630296 0x1b5c14585f7038a 0x1b3c04284bf0382) (w 0x1140c080dd0dea 0x6042ae81b50012 0x52c231822d0b22 0x6ae192854681bb)) (q (w 0x4fa0dac029070d 0x2142e581b502e6 0x8b407285b304a2 0x70616f831d08c6) (w 0xc7411f81ab00c1 0x52e0a581b301ba 0x52c072802f05d9 0x118c06e81c1045a)))))) (q (q (q (q (q (w 0xb429b402f8a0a 0x3761c88114805b 0x1974018803b01e5 0x48401c40318216) (w 0x963bc80248077 0xcfa079c6750639 0xd2a090c25d0522 0x58a0a5c35705f2)) (q (w 0x58e0a7866102f6 0x14820bdc23d03b5 0x1a7420e41ab84b6 0x32606482328383) (w 0x14120e2c0510211 0x7c40f241db80b6 0x137c08984f883e3 0x6543c6411389da))) (q (q (w 0x48c362422d880e 0x2bc0658007000a 0x48e339831a8197 0x18211ec25900c1) (w 0xa41c24247808e 0x48416e825e84a3 0xc0a090c36d0696 0x97604f81e90556)) (q (w 0x8120d0c0290341 0xa43a642058052 0x50e014814284cf 0x920f9c02903e5) (w 0xfdc2b840258052 0xa36066802e8053 0x1de3948077021d 0x182152c3f900c1)))) (q (q (q (w 0xf24172424b8496 0xace20180248557 0x4fa16ec1e708c6 0x5bc26b81d70192) (w 0xb9c09f40c9829e 0x4406481850b0a 0xb740c081af00a6 0x1acc1b8416f829e)) (q (w 0x116423282ab06ae 0x3240c2816f0422 0xb740c081e7035e 0x53c002801100a6) (w 0x5be1ab818e8193 0x53c064855d0049 0x8460c7813e830b 0x6141ab878d045a))) (q (q (w 0x6cc001817908c6 0x79c0a780c90aba 0x19e436681048193 0x1e5408580550806) (w 0x53e0e1852880ab 0xfe40a7805509e9 0xdec08a87950236 0x14a202ac59f0176)) (q (w 0x1cb40c140bb87f2 0x474394810b0076 0xdec02a84ed0b3e 0x2ec050859e8077) (w 0x154276803b0216 0x1560e381588077 0x286055801f03e9 0x18208dc2250049))))) (q (q (q (q (w 0x2ac010414f81ae 0xca40774021865a 0x3bc01e811c81df 0x2d4081800d00a2) (w 0xaa424c403d8216 0xdb405f813101f2 0x47404580ff048a 0x7d419685090652)) (q (w 0x2d4085803d0276 0x42c083800d00a2 0xc1c1c6403d816a 0x7cc153810b032e) (w 0x14402c8505080e 0x2d40858107007a 0x9ac2dd403d84b6 0x10c020825f027e))) (q (q (w 0x59c23282208083 0x284063807108ae 0x2fe055810b003e 0x42c05f83910e51) (w 0xf408580dd007a 0xf408580dc817f 0xd94078802081bb 0x23402040218726)) (q (w 0x7c05080c70182 0x37405580210e52 0x8601e810b017e 0x42c01083910cb9) (w 0x17c42854021807a 0x141423084650a4a 0x1c40228053036e 0x1ca400f804300d6)))) (q (q (q (w 0x42c19485090cba 0x44a010c021007a 0x10e0868041825e 0x8601e8021022a) (w 0x43c19483650719 0xf408581130e52 0x432029c0210502 0x14c00f8115025e)) (q (w 0xf4021401f807a 0x10c19486f68087 0x5941c640538216 0xca40fa80c100a6) (w 0x1408580430156 0x1b1c0ed4043803e 0x119422b822102ce 0x42c05580c70142))) (q (q (w 0x10c3948115003e 0x1554247401f807a 0x45400f85090546 0x14e01e80210086) (w 0x14c0fd82b704b5 0x45400f8323065e 0x155436e803d0086 0x45400f80210a12)) (q (w 0x83200fc03d0086 0x8632e82e101aa 0x8400480d90e21 0x31a01ec65d003e) (w 0x8c0348167061e 0x3dc284825f027e 0xa4c17f808b011a 0xfc01880d9006e))))))) (q (q (q (q (q (q (w 0x42c010800906c2 0x1ca432e8115003e 0x42c2c94021807a 0x84020802106b2) (w 0x186a010c021051e 0x162a011c01f0b16 0x1c2c26f4031803e 0x242bc84ed0232)) (q (w 0x42c2cd801f09ea 0xa7c03a836a807b 0xc401e857906b2 0x8e085802305b2) (w 0x42c2cd801f0011 0x101c08d40318042 0x96c08580390a0a 0xc601080310a2e))) (q (q (w 0x474053879b0201 0x166c00f80310272 0x162c01080230216 0x14a2011c01f0042) (w 0x70c2824031854a 0x2dc2fe82748073 0x8408580230206 0x3840828037006a)) (q (w 0x2401180210216 0x8408585fd003e 0x6f4282401f8046 0x8e0bb85048043) (w 0x141201ac15f0a09 0x34c0bd403d828e 0xb60168060807f 0x1502020c1bd0185)))) (q (q (q (w 0x70c0e0404386e6 0x1a604f850a80a7 0x4fa035c1b10a09 0x98c27640718106) (w 0x94c17786fc80eb 0xd0c156866504be 0x2362c6818e8117 0x148418a825d00c1)) (q (w 0x14b4231850b08c2 0x28613d87790a46 0x106c2d8807b004d 0x4cc12481f701d6) (w 0xb2c1a580ed0b7e 0x12541c482ef05f6 0xd7c0f685df031e 0x127c07d80d107c6))) (q (q (w 0x2843bc84630062 0x1d6c03b402784f6 0x4fa03bc10b01f6 0x1ca40c780830ee2) (w 0x9c07d829906c2 0x1ee13d87790062 0xa641ac80770061 0x9c07d877900f6)) (q (w 0xffc030402784f6 0x9c03bc31d0063 0xcac030407b84f6 0x28618e814e8107) (w 0x7ca04dc09b02b5 0x18b406240a787ea 0x16fc11b82488157 0x2de0c6816f0452))))) (q (q (q (q (w 0x2f205fc07b0565 0x2fc0f340a98152 0x14e0298504817b 0x1a612d80690a41) (w 0x10e18a85310085 0x2f403485310355 0x2fc03d85250a5a 0x1c405b40698a46)) (q (w 0x1ec054835702de 0xb02038c069017e 0x18411a84df033e 0x2fc12d85210e82) (w 0x14a4034807b0a5a 0x1a603d840300e2 0x1ec03480d70105 0x47c17a863680d3))) (q (q (w 0x1ee298852480e3 0xab2038c0710c41 0x14742ea81870322 0xf8c03c806c817b) (w 0xe3c2ab82d0817f 0x30e09685268183 0x1c07182950359 0x31e02381b4818b)) (q (w 0xd9204dc3150135 0x34618f81510afa 0x1412069c1810a09 0x52428240d582a6) (w 0x16602c850481b3 0x141202ec19d00b9 0x6740c540dd835e 0x38e0ce81c881c3)))) (q (q (q (w 0xfea075c17f0a09 0x6fc28240ed833a 0x3c60ce85b481df 0x141207bc34f0a09) (w 0x193428240f98de6 0x3fe2c2850481f7 0x1412080c55d0a09 0x16e4282410f8c46)) (q (w 0x47e2b585048233 0x2f2096c4d70a09 0x6740aa40bd833a 0x4c62ca8504825f) (w 0x141209dc19d0b8d 0x82428241478dc2 0x54614385048293 0x14120a9c1d50a09))) (q (q (w 0x984282415582e6 0x57e0d3850482b3 0x14120b2c3190a09 0x75c282416785b6) (w 0x5ce0ce821682df 0x14120bbc1a50a09 0x9a42824017802e 0x5ee35a850482f3)) (q (w 0x1412020c0410a09 0x334282405780ae 0x5fe1468504819b 0x14120c0c5e10a09) (w 0x674065416382c6 0x32606485048197 0x30a0c1c2bf0a09 0x7c29040c3833a)))))) (q (q (q (q (q (w 0x37c1078102830b 0x1a603484f881bf 0xa0c1f582bd09bd 0x13b401586e30012) (w 0x14942918529042a 0x1a40fe80570566 0x41c3a78138830f 0xc54015863b01be)) (q (w 0x7c08585230e82 0x15c1598187030a 0x37e296806903fa 0x148c10f825b010d) (w 0x1d0401440878566 0x21c00f85250a52 0x1b2014c52d01be 0x7a415a82b902da))) (q (q (w 0x96c2908523062a 0x13a043c2b30052 0xacc015833900a6 0x14b401483e3010e) (w 0x141c12d8740809f 0xe541598525080a 0xa6014804f017a 0x13e08586f70531)) (q (w 0x49406880fd04ed 0x1843c680b702ae 0x1d2029c0690052 0xc4c38040878e82) (w 0x1d205bc38d020e 0x14843a080b70252 0x1de41ab825b0056 0x14b402980690052)))) (q (q (q (w 0x14e3c6823d0053 0x17ac089808f0219 0x185a027c04f0676 0x113436d4069813e) (w 0x89c0ca877b0476 0x175433381710cca 0x1d60e8867507c6 0x1d401482590495)) (q (w 0xc2c029802904b2 0x96401980290512 0x9cc29440298052 0x1d6296852300a7) (w 0x2ec08d408f8a42 0x9c27c40b78a2e 0x26c29040278052 0x6c0c18461027e))) (q (q (w 0x2dc29685230052 0x148c01d80608137 0x9c04d85170902 0x4fc2b9818e804f) (w 0xa41bd81830036 0x842013c0b7004e 0x9201dc01b04fa 0x1c5a012c027080e)) (q (w 0x9413d4027824e 0x9601484550052 0x3d4178808905c9 0x20a014c3610b52) (w 0x9601283ff004a 0x1482037c06f0c39 0x94285408380b6 0x2262c78372804b))))) (q (q (q (q (w 0x894012c2dd0049 0x2de1a281f08137 0x14b429185490c79 0xc2c0a883e10a52) (w 0xe642ac40bb804a 0xac26083b70952 0x1214294852d0a4a 0x26c01280d30796)) (q (w 0x1492015c0bb00c2 0x2ee29485230aa6 0x2de01280b70599 0x2dc37a80850345) (w 0x2ec2904085804a 0xc2c1ef828b08ae 0x943c6802b01a6 0xae3c6802b0512))) (q (q (w 0xd842d48673092d 0x36c1218207067a 0xac05340b7804a 0x2f60ee80248177) (w 0x92068c23f0049 0x34c01240df82fa 0x3d6169802481a7 0x92074c0e90049)) (q (w 0x36c01240e781ce 0x396072802481b7 0x9207ec2310049 0x90c01241078466) (w 0x46e11c80248227 0x92011c0230049 0x78c01240eb81d6 0x49e1158024824b)))) (q (q (q (w 0x920abc2410049 0xd04012416d845e 0x60e263802482fb 0x920c2c64f0049) (w 0xa7401240f781ee 0x4060808024830f 0x920c5c2d50049 0x6a40124137826e)) (q (w 0x6461278024831f 0x920cbc1d90049 0x43c012419d8b96 0x46608c8024821f) (w 0x9208fc11f0049 0x1e74012412f825e 0x4c609880248347 0x92088c1110049))) (q (q (w 0x1afc012413b8276 0x69e1be8024834b 0x920a3c1470049 0x52401241a98542) (w 0x6ae0e980248293 0x920bac1750049 0x54c012415182a2 0xd601a802482a7)) (q (w 0x920d7c26f0049 0x57c01241b18426 0x1ce04d807282bf 0x9204dc6d70049) (w 0x59401241b3897e 0x59e0b3802482cb 0x920b7c16f0049 0xb1401241bd859a)))))))) (q (q (q (q (q (q (q (w 0x7063b38024837f 0x920e1c3630049 0xc8401241c98432 0x74e14d802483a3) (w 0x920bbc1770049 0x1dac01240a5814a 0x5e00b802483ab 0x920bcc1790049)) (q (w 0x33c01241d78db2 0x7663098024819f 0x920bdc17b0049 0x33401240418082) (w 0x5fe0bf8024819b 0x92017c02f0049 0x58c012419b8336 0x76e3c5802482c7))) (q (q (w 0x9201fc03f0049 0xf401241dd840e 0x7741b0821a804b 0xb8c0e1403d8226) (w 0x151207ac17b01ea 0x2ec12d41c386ce 0x154c334826c83bb 0x10c1a8854504ca)) (q (w 0x10e04f85290962 0x13e2044c0890a25 0x148c29080890086 0x10e05d81dd0512) (w 0x22602180b70531 0x10c04481370531 0x7fa021c0bb0512 0xae01580430666)))) (q (q (q (w 0x163c18a81c30a05 0xd32021c521043a 0x4fc14b81950c7e 0x3ac06980d10686) (w 0x11c069814e8113 0x34c0f940b781a6 0x14da05dc0d301ae 0x10c28784fd06ce)) (q (w 0x16cc12d82d70a42 0x3ac05b80fd0176 0xc2c0a9404381a6 0x6ca0e1c02b016f) (w 0x41c08d8167032a 0x64417481a482cf 0x3ec06c81770a66 0x494193813f01ba))) (q (q (w 0x1040e18167017a 0x4fa0b3c0430056 0x59c05040d181a2 0x696023814e8323) (w 0x2401b82f90309 0x4fc06e806b01b2 0x69405e8125064e 0x10402181670322)) (q (w 0x178c0a940378056 0xa22021c0370056 0x10c06b803703e6 0x5bc1858162806f) (w 0x10e06981a9034e 0x840c781b3020d 0x34c0968043023e 0xa5c0cb82ec8087))))) (q (q (q (q (w 0x1ae1a180eb0112 0x35c044c33300c1 0xdc01580438086 0x4fc0ab810e8057) (w 0xac066815c806f 0x5dc02c8024817b 0xc54296405780ae 0xbe40a485b281b3)) (q (w 0x376072804703a2 0x60c09880590011 0x7ac06c80010126 0x15c066852101ca) (w 0x601580bd01ca 0xac05e80570059 0x39402b800101ba 0x602000c02b017a))) (q (q (w 0x408581050bda 0x2f401580e500ae 0x10c05685228003 0x6000802b02ca) (w 0x6240a8848d0695 0x6a40a381d70616 0xb607280d300ae 0xcdc0a7802b8056)) (q (w 0x4da015c02b0002 0x1164015403d807a 0x17240bd40018002 0xc340de402b81a6) (w 0x40ae80f70056 0xd5c091834c8057 0x1405d81bc8087 0x52c0d4402b8056)))) (q (q (q (w 0x3ac07a40578002 0x1640a5811a80b3 0x40158057073a 0x5f4093824680b3) (w 0xc2d980d706ae 0x4015805700b2 0x24c17c811a8127 0x15c02c80030b66)) (q (w 0x44188402b8056 0x72c13c80350a66 0xe241c6806705a2 0x40a9815d060e) (w 0x5440cc871f07be 0x47c1a283470616 0xd6073830b07be 0x7fc1bc806f02b9))) (q (q (w 0xd418e800106ae 0xc0a01ac02b0176 0xc4c316816106a6 0x148418282b50712) (w 0x41c04085d680b3 0x88c1f0805880df 0x96c1ab80710a52 0x6dc3c680350002)) (q (w 0x16601580d3023e 0x80c0a080970201 0x4ca038c629012a 0x10541c4838f0c5a) (w 0x36c1ef8151068a 0x34c08f803907ca 0x3400781008073 0x1c6038850a801f)))))) (q (q (q (q (q (w 0x140c3c1826309d1 0x3c055807109ee 0x4fc083801703f2 0xe408c82f30012) (w 0x39c08f83e5032a 0x104069802b01d2 0x402c825b0a42 0x1ab430e4041806a)) (q (w 0x18042eb84950602 0x91c1ab80e901b6 0xac01a804101ae 0x36c14c402b8002) (w 0xf7c04281508083 0xc2c05380d30352 0x16405b80a080b3 0x72c07f847c80b3))) (q (q (w 0x122403382d104fe 0x6640378389071a 0x54407d83450bd6 0x39c06983df0e3e) (w 0xac000878d03e6 0x282033c0590616 0x402c80670072 0xae01582890616)) (q (w 0xd40728057029d 0xd402b80dd0056 0x14b201ac02b01ca 0xb40154039810e) (w 0xd419b814f0057 0xc2c2e9402b8056 0x940d481a703b6 0x34c01580010192)))) (q (q (q (w 0x39c0748008805b 0xac00080c9006b 0x2240154001805a 0x6d2000c00101ae) (w 0x9ec069802b863a 0x3bc0b4402d8002 0x94000803701f2 0x9601681bd03ae)) (q (w 0xb60e481d7027d 0x413d80250055 0xde1de824c804b 0x94000846100d5) (w 0xb202bc0d30046 0x15c000802502b2 0x31a012c00104f6 0xb6069802501fa))) (q (q (w 0xdc0aa8377027d 0x39c0bd80d508c2 0x940b680230002 0x9ec01680d305be) (w 0xd4012402d8002 0xa1403e8522806b 0xc6c17d80aa806f 0x3041e98133091e)) (q (w 0xdc1ab82ab0692 0x5ac1d984610a42 0x7240af81cb01fe 0x9408f80e701b6) (w 0x14b4007801702f2 0xb406a84a9002a 0x3e01580350002 0x7241f181ab027d))))) (q (q (q (q (w 0x4016800f02b2 0x77c20981aa802f 0x4fc06a84a9002a 0x3a408f80210012) (w 0x3c0ac802501ce 0x3e00b8001005a 0x9ec00780410049 0x115400084630002)) (q (w 0x5fc13d400f8002 0x5600780010046 0x5406681c9005d 0x413d8001001e) (w 0x572000c00108c6 0x13e2007c00100b6 0x562908741013a 0x5e291819f09d9))) (q (q (w 0x428583a90105 0x14a4292852d076e 0x8e034850a8043 0x81421484570029) (w 0x149428581450046 0x944010800109f2 0x860898028802b 0x42c027865d022a)) (q (w 0xcc0004023803e 0xa60db8266804b 0xf8c33381710cca 0x3cc015c0010baa) (w 0x4007804b063a 0x5401284f90616 0x15dc0b68256802b 0x7ca012c5d507c6)))) (q (q (q (w 0xf8418d402d8186 0xce1588000805f 0x1ccc03680d10091 0xec306858c806b) (w 0xf7414582af056a 0xd40db81a102e2 0x5400080330946 0x1dc1f1801b09f2)) (q (w 0xce27c80010096 0x5a01ac4610029 0x80403982c7062a 0x6e40cf84e3013e) (w 0x14b429480010376 0x137c15a800a802f 0x13b4189819f0712 0x109c0e782c705ee))) (q (q (w 0xbc182400b8402 0x137c1c482bb09e6 0x2c271819f0416 0x15cc00b82550b4a) (w 0x1840a180530a46 0x14a429680350a42 0x4019840709f2 0x2e00084f90096)) (q (w 0x142c00584550029 0x2a00ac4630017 0x1164005401788ca 0xbc00b808e805f) (w 0xad40f783888067 0x14841ba87230516 0xd5c00085250e56 0x13e40198017002a))))))) (q (q (q (q (q (q (w 0x22c0b88028802f 0xa600085d5004a 0x71c1b7818f0339 0x94014808b09ba) (w 0x70401780010016 0x7cc00b80150616 0x1972005c001080e 0x56027802301b6)) (q (w 0x43200bc0db0041 0x2c085835b03a6 0x197400b81148043 0x2c00f810b0042) (w 0x172005c00b002a 0x5608281030022 0x5e000805d0afd 0x1d0427680990e61))) (q (q (w 0x68c010c2fd0a46 0x6c422a86170012 0xfac01040238016 0x115430b800b0046) (w 0x8600581f301ca 0x240df86e30269 0x2c00a801700ba 0xf1c09f40238002)) (q (w 0x62c333810904e2 0x4d433980a3066a 0x37c01e8589035a 0x540118005037a) (w 0x7cc00580010362 0x8400e861705fa 0x7622c800b01ca 0x13408480270209)))) (q (q (q (w 0x79409e80e08043 0x22012c13b037a 0x6c4000805d09e2 0x5c09d40278016) (w 0x66c29440178002 0x7422a80ec8053 0x68c004401d8002 0x33c08e81390042)) (q (w 0x40c0828011003e 0x7ca017c00b0216 0xce00580090362 0x1d201ac05b0001) (w 0x174371401d803a 0x148201bc0070346 0xba00ec01d006a 0xee005801d01ca))) (q (q (w 0x42c08286b90051 0x7400580e50076 0x6740e3877a803b 0x2c38281d9017e) (w 0x18c05f4029800e 0x6bc01481090206 0x1c011800b0002 0x9f43bd4029803a)) (q (w 0xf8c2ea80790316 0xa4019403b817e 0x2c0d880088053 0x18c03681f28083) (w 0x166c084805d00ca 0x62024c0070162 0x8c1f185890ec2 0xcc003801d0016))))) (q (q (q (q (w 0x75402a81168033 0x4ec00b82b506a2 0x1c00c81e902b6 0xa400e8049062e) (w 0x40058033006e 0xa400e804902ba 0x148c000800b0066 0xec09a8014800f)) (q (w 0xc2f18001007a 0x5e0058007003a 0x28c08480450055 0x178c0038675002e) (w 0x3a00bc00b003a 0x23409f400f88c2 0x93200cc1c70ec2 0x38c20b82cf029a))) (q (q (w 0x22c0ae801902e6 0xa4406f801d0002 0x6f40d683d507ae 0x5c003800f000a) (w 0x140018001004a 0x3e2328007800e 0x4d409f806504f9 0x76409781930212)) (q (w 0x1ae405780cb006e 0x400481db0222 0x3c402f8090802f 0x4d42f283db014a) (w 0xd7c0c3808b02e6 0x1164000803d07c6 0x4c0058103003a 0x2cc0e28109001a)))) (q (q (q (w 0x3c0628017000a 0x7cc003801d0016 0x4203800b01ca 0x36231802f000f) (w 0x4841ea82c90171 0xfc09f81c70136 0x2401b807f0272 0x129400a87050236)) (q (w 0x4006830b0382 0x414008801f003a 0x2c003810b0206 0x2c0728001005a) (w 0x360288104800f 0x104013812b0b35 0x3e23280070016 0x4602e812b0205))) (q (q (w 0x10430d870f00fe 0x3c06280070002 0x4408440138016 0x3c06280130c56) (w 0x3e003800b0002 0x1da008c76f0341 0xb64021400f801e 0x198c1aa857b0622)) (q (w 0x6f40008003004a 0x2c05a8457000a 0x32009c00f000e 0xaac30d400d8256) (w 0xf8c1aa8666802b 0x4c0068015031a 0x2c0078005000e 0x140018001004a)))))) (q (q (q (q (w 0x6ec0084015801e 0x101c0084017880e 0x17e409f8733036e 0x5c1f1835702ba) (w 0x37c0b880150026 0x3c0068005037a 0x94000800b000e 0x3c00280030002)) (q (w 0xc242ef82aa8007 0x14232861b06ae 0x1c0078003001a 0x394000802d0016) (w 0x1614480038016 0x1482003c00304f5 0xc13d825b0072 0xc0f380050a16))) (q (q (w 0x360e682048017 0x148404f807b0a59 0x148c0038005006a 0xc0f3850b09f2) (w 0x2a407185a6801f 0x67c001800107c6 0xb0c00d80070016 0x514002800b033e)) (q (w 0x3c001827b0a4a 0xc0f380010a16 0x5140068046800b 0x27c00085250062) (w 0x1c00280350a42 0xc0f384f90a16 0x162c0108008800b 0x2c1f581a3006a)))) (q (w 0x7842924009800a 0x2401a85210a46 0x5d2000c001000e 0x2c00280010252) (w 0x303ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h95 h96 h97 h103 h109 h123 h125 h126 h128 h143
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1364 u59 59) u155 155),(R u63 Z2821 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R u98 Z1838 98),(R u63 Z3137 63),(R u65 Z449 65)⟩,⟨(R Z772 u111 111),(R (R Z2193 u59 59) u171 171),Z3978,(R Z772 u111 111)⟩,⟨Z1064,(R Z2460 u176 176),Z1064,Z1064⟩⟩,⟨⟨Z176,(R Z1442 u96 96),(R Z2911 u128 128),Z176⟩,⟨Z539,(R u98 Z1942 98),(R u63 Z3236 63),Z539⟩,⟨Z804,Z2252,(R (R Z4068 u32 32) u96 96),Z804⟩,⟨(R Z1153 u151 151),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1153 u151 151),(R Z1153 u151 151)⟩⟩,⟨⟨Z287,(R u126 Z1535 126),(R Z2963 u125 125),Z287⟩,⟨Z613,Z2052,Z3495,Z613⟩,⟨Z917,(R u109 Z2307 109),Z4154,Z917⟩,⟨Z1215,Z2690,Z1215,Z1215⟩⟩,⟨⟨(R Z378 u136 136),Z1746,(R u127 (R u123 Z3061 123) 127),(R Z378 u136 136)⟩,⟨Z658,(R u109 Z2103 109),Z3909,Z658⟩,⟨(R u82 Z998 82),(R u126 (R u109 Z2365 109) 126),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1274,Z2753,Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u123 Z1371 123),Z2859,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z486,Z1850,(R u126 Z3221 126),Z486⟩,⟨(R (R Z776 u95 95) u111 111),(R u123 Z2204 123),Z4030,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1071 u81 81),(R (R Z2482 u111 111) u128 128),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1473 u157 157),Z2931,(R Z191 u66 66)⟩,⟨Z546,(R u98 Z1950 98),(R u63 Z3245 63),Z546⟩,⟨Z810,Z2256,(R (R Z4075 u32 32) u96 96),Z810⟩,⟨Z1161,(R (R Z2619 u59 59) u179 179),Z1161,Z1161⟩⟩,⟨⟨(R u39 Z310 39),(R Z1547 u96 96),(R u126 Z2998 126),(R u39 Z310 39)⟩,⟨Z618,Z2056,Z3670,Z618⟩,⟨Z949,(R (R (R u109 Z2323 109) u111 111) u125 125),Z4159,Z949⟩,⟨(R Z1229 u96 96),(R Z2697 u114 114),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z400,Z1780,Z3071,Z400⟩,⟨(R u109 Z664 109),(R u34 Z2119 34),Z3919,(R u109 Z664 109)⟩,⟨(R u82 Z1008 82),Z2370,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1288,(R u126 Z2787 126),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1388 u95 95),Z2897,(R u65 Z125 65)⟩,⟨(R Z510 u66 66),(R u109 Z1886 109),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z510 u66 66)⟩,⟨Z781,(R Z2218 u111 111),Z4044,Z781⟩,⟨(R u82 Z1103 82),(R (R Z2486 u111 111) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1490,(R u123 Z2940 123),(R u65 Z227 65)⟩,⟨Z551,(R (R u39 Z1983 39) u167 167),(R u63 Z3270 63),Z551⟩,⟨Z821,Z2261,Z4119,Z821⟩,⟨(R (R Z1179 u95 95) u119 119),(R u123 Z2640 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z331,(R u63 Z1571 63),(R Z3015 u114 114),Z331⟩,⟨(R u109 Z648 109),(R Z2060 u103 103),Z3769,(R u109 Z648 109)⟩,⟨Z961,Z2329,Z4165,Z961⟩,⟨Z1248,(R Z2722 u181 181),Z1248,Z1248⟩⟩,⟨⟨Z405,(R (R Z1798 u97 97) u103 103),(R (R Z3096 u59 59) u188 188),Z405⟩,⟨Z715,(R u98 Z2152 98),Z3931,Z715⟩,⟨Z1023,(R u63 Z2388 63),Z1023,Z1023⟩,⟨(R u82 Z1323 82),Z2795,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1428,(R (R Z2906 u119 119) u128 128),(R u65 Z130 65)⟩,⟨Z522,(R u34 Z1906 34),(R (R u126 Z3229 126) u128 128),Z522⟩,⟨Z788,Z2233,Z4059,Z788⟩,⟨(R u82 Z1115 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1499 u95 95) u125 125),Z2948,(R u65 Z237 65)⟩,⟨Z562,(R u39 Z2020 39),Z3327,Z562⟩,⟨(R u82 Z906 82),Z2267,Z4136,(R u82 Z906 82)⟩,⟨Z1186,(R Z2673 u50 50),Z1186,Z1186⟩⟩,⟨⟨Z343,(R u98 Z1735 98),(R u127 (R u123 Z3051 123) 127),Z343⟩,⟨(R u109 Z653 109),(R u109 Z2091 109),Z3868,(R u109 Z653 109)⟩,⟨(R Z969 u81 81),(R u109 Z2359 109),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1264,(R (R Z2747 u119 119) u125 125),Z1264,Z1264⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1826 98),Z3111,(R u65 Z441 65)⟩,⟨Z723,(R u98 Z2161 98),(R (R Z3966 u32 32) u96 96),Z723⟩,⟨Z1053,(R u63 (R u39 Z2402 39) 63),Z1053,Z1053⟩,⟨(R u82 Z1331 82),(R u63 (R u39 Z2814 39) 63),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u59 59) u155 155),(R u63 (R u39 Z2823 39) 63),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u98 Z1839 98),(R u63 Z3139 63),(R u65 Z450 65)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2195 u59 59) u171 171),Z3979,(R (R Z773 u95 95) u111 111)⟩,⟨Z1065,Z2472,Z1065,Z1065⟩⟩,⟨⟨Z185,(R Z1446 u96 96),Z2912,Z185⟩,⟨Z543,(R u98 Z1943 98),(R u63 Z3238 63),Z543⟩,⟨Z805,Z2253,(R (R Z4070 u32 32) u96 96),Z805⟩,⟨(R Z1154 u151 151),Z2594,(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z288,(R u126 Z1536 126),Z2965,Z288⟩,⟨Z614,Z2053,Z3559,Z614⟩,⟨Z922,(R u109 Z2309 109),Z4155,Z922⟩,⟨Z1218,Z2691,Z1218,Z1218⟩⟩,⟨⟨Z387,(R u39 Z1751 39),(R u127 (R u123 Z3062 123) 127),Z387⟩,⟨(R u109 Z659 109),(R u109 Z2109 109),Z3914,(R u109 Z659 109)⟩,⟨(R u82 Z999 82),(R u126 Z2367 126),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1280,(R u126 Z2781 126),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u123 Z1376 123),(R Z2880 u184 184),(R u1 Z91 1)⟩,⟨Z497,Z1852,(R u126 Z3222 126),Z497⟩,⟨Z777,(R u123 Z2210 123),(R (R Z4035 u32 32) u96 96),Z777⟩,⟨(R Z1072 u81 81),(R Z2483 u111 111),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z194,Z1478,(R (R Z2933 u59 59) u185 185),Z194⟩,⟨Z547,(R u39 Z1964 39),(R u63 Z3246 63),Z547⟩,⟨Z812,Z2257,(R (R Z4076 u32 32) u96 96),Z812⟩,⟨Z1167,(R (R Z2620 u59 59) u179 179),Z1167,Z1167⟩⟩,⟨⟨(R u39 Z320 39),(R u63 Z1566 63),(R u126 Z3003 126),(R u39 Z320 39)⟩,⟨Z645,Z2057,Z3726,Z645⟩,⟨Z950,(R (R (R u109 Z2325 109) u111 111) u125 125),Z4160,Z950⟩,⟨(R Z1234 u96 96),Z2700,(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z401,Z1781,Z3090,Z401⟩,⟨Z665,(R u98 Z2145 98),Z3923,Z665⟩,⟨(R u82 Z1009 82),(R u126 Z2371 126),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R u126 Z2788 126),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,Z2898,(R u65 Z126 65)⟩,⟨Z512,(R u109 Z1887 109),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z512⟩,⟨Z782,Z2223,Z4046,Z782⟩,⟨(R u82 Z1107 82),(R Z2487 u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1495 u95 95) u125 125),(R u123 Z2941 123),(R u65 Z231 65)⟩,⟨Z555,(R (R u39 Z1984 39) u167 167),(R u63 Z3272 63),Z555⟩,⟨(R Z824 u96 96),Z2262,Z4121,(R Z824 u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2643 u119 119),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z332,(R u63 Z1572 63),(R u127 (R u123 Z3045 123) 127),Z332⟩,⟨Z650,(R Z2061 u103 103),Z3794,Z650⟩,⟨Z962,(R u109 Z2356 109),Z962,Z962⟩,⟨Z1251,Z2732,Z1251,Z1251⟩⟩,⟨⟨(R u1 Z426 1),Z1799,(R u123 Z3099 123),(R u1 Z426 1)⟩,⟨Z719,(R u98 Z2154 98),Z3938,Z719⟩,⟨Z1027,(R u63 (R u39 Z2390 39) 63),Z1027,Z1027⟩,⟨(R u82 Z1325 82),(R Z2802 u114 114),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z139,Z1430,(R (R Z2907 u119 119) u128 128),Z139⟩,⟨Z525,(R u98 Z1932 98),(R u63 Z3232 63),Z525⟩,⟨Z790,Z2242,Z4060,Z790⟩,⟨(R u82 Z1120 82),Z2525,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1500,(R u123 Z2952 123),(R u65 Z238 65)⟩,⟨Z565,(R u39 Z2021 39),Z3357,Z565⟩,⟨(R u82 Z907 82),Z2268,Z4137,(R u82 Z907 82)⟩,⟨Z1192,Z2678,Z1192,Z1192⟩⟩,⟨⟨(R Z348 u103 103),(R u98 Z1736 98),(R u127 (R u123 Z3055 123) 127),(R Z348 u103 103)⟩,⟨(R u109 Z654 109),(R u109 Z2096 109),Z3869,(R u109 Z654 109)⟩,⟨(R u18 Z974 18),(R u126 (R u109 Z2361 109) 126),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1267,(R (R Z2748 u119 119) u125 125),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1828 98),Z3113,(R u65 Z443 65)⟩,⟨Z724,(R u98 Z2163 98),Z3970,Z724⟩,⟨Z1057,Z2435,Z1057,Z1057⟩,⟨(R u82 Z1332 82),(R u63 Z2815 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u59 59) u155 155),(R u63 Z2824 63),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u98 Z1840 98),(R (R Z3149 u45 45) u62 62),(R u65 Z452 65)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2196 u59 59) u171 171),(R (R Z4019 u32 32) u96 96),(R (R Z774 u95 95) u111 111)⟩,⟨Z1069,Z2474,Z1069,Z1069⟩⟩,⟨⟨(R Z188 u66 66),Z1447,Z2917,(R Z188 u66 66)⟩,⟨Z544,(R u98 Z1944 98),(R u63 Z3239 63),Z544⟩,⟨Z807,Z2254,(R (R Z4073 u32 32) u96 96),Z807⟩,⟨(R Z1155 u151 151),(R (R Z2615 u59 59) u179 179),(R Z1155 u151 151),(R Z1155 u151 151)⟩⟩,⟨⟨Z300,(R u126 Z1545 126),(R u126 Z2992 126),Z300⟩,⟨Z615,Z2054,Z3613,Z615⟩,⟨Z935,(R u109 Z2311 109),Z4156,Z935⟩,⟨Z1224,Z2692,Z1224,Z1224⟩⟩,⟨⟨Z388,(R u39 Z1763 39),(R u127 (R u123 Z3063 123) 127),Z388⟩,⟨(R u109 Z660 109),(R Z2114 u97 97),Z3915,(R u109 Z660 109)⟩,⟨(R u82 Z1000 82),Z2368,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1285 u81 81),Z2782,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u123 Z1383 123),(R Z2883 u184 184),(R u65 Z115 65)⟩,⟨Z498,(R u39 Z1868 39),(R u126 Z3223 126),Z498⟩,⟨Z778,Z2211,Z4039,Z778⟩,⟨(R Z1074 u81 81),(R (R Z2484 u111 111) u128 128),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),Z1479,(R (R Z2934 u59 59) u185 185),(R u65 Z225 65)⟩,⟨Z548,(R (R u39 Z1979 39) u167 167),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z548⟩,⟨Z816,Z2258,(R (R Z4077 u32 32) u96 96),Z816⟩,⟨(R Z1176 u95 95),(R u123 Z2622 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z328,(R u63 Z1568 63),(R u126 Z3004 126),Z328⟩,⟨Z646,(R Z2058 u103 103),Z3756,Z646⟩,⟨Z953,(R (R (R u109 Z2326 109) u111 111) u125 125),Z4162,Z953⟩,⟨Z1235,Z2709,Z1235,Z1235⟩⟩,⟨⟨Z402,Z1782,(R (R Z3092 u59 59) u188 188),Z402⟩,⟨Z700,(R u98 Z2148 98),(R (R Z3925 u32 32) u96 96),Z700⟩,⟨(R u82 Z1011 82),(R u126 Z2374 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),(R u126 Z2793 126),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1404,Z2901,(R u65 Z127 65)⟩,⟨Z518,(R u109 Z1898 109),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z518⟩,⟨Z784,Z2229,Z4048,Z784⟩,⟨(R u82 Z1109 82),Z2488,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1496 u95 95) u125 125),(R u123 Z2942 123),(R u65 Z232 65)⟩,⟨Z556,Z2011,Z3319,Z556⟩,⟨(R Z829 u96 96),Z2265,Z4122,(R Z829 u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2647,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z334,(R u63 Z1573 63),(R u127 (R u123 Z3049 123) 127),Z334⟩,⟨(R u109 Z651 109),(R Z2062 u103 103),Z3854,(R u109 Z651 109)⟩,⟨(R Z966 u81 81),(R u109 Z2357 109),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1260 u17 17),Z2736,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1810 34),(R u123 Z3100 123),(R u65 Z434 65)⟩,⟨Z720,(R u98 Z2157 98),(R (R Z3946 u32 32) u96 96),Z720⟩,⟨Z1038,(R u63 (R u39 Z2399 39) 63),Z1038,Z1038⟩,⟨(R u82 Z1328 82),(R u63 Z2808 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1436,(R (R Z2909 u119 119) u128 128),(R Z165 u2 2)⟩,⟨Z530,(R u98 Z1936 98),(R u63 Z3234 63),Z530⟩,⟨Z792,Z2249,Z4061,Z792⟩,⟨Z1129,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z239 65),Z1532,(R u123 Z2953 123),(R u65 Z239 65)⟩,⟨Z603,Z2031,Z3489,Z603⟩,⟨(R u82 Z910 82),Z2269,Z4139,(R u82 Z910 82)⟩,⟨Z1212,Z2679,Z1212,Z1212⟩⟩,⟨⟨(R Z349 u103 103),(R u98 Z1739 98),(R u127 (R u123 Z3056 123) 127),(R Z349 u103 103)⟩,⟨Z656,(R u109 Z2097 109),Z3897,Z656⟩,⟨(R u18 Z981 18),(R u109 Z2362 109),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1268,(R (R Z2750 u119 119) u125 125),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1836 98),(R Z3123 u128 128),(R u65 Z446 65)⟩,⟨Z751,Z2170,Z3972,Z751⟩,⟨Z1058,(R Z2458 u176 176),Z1058,Z1058⟩,⟨Z1341,(R u63 Z2817 63),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1369,(R u63 (R u39 Z2826 39) 63),(R u65 Z28 65)⟩,⟨Z455,(R u98 Z1841 98),(R u126 Z3220 126),Z455⟩,⟨(R (R Z775 u95 95) u111 111),(R u123 Z2199 123),Z4028,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1070 u81 81),Z2476,(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1469 u157 157),Z2919,(R Z190 u66 66)⟩,⟨Z545,(R u98 Z1948 98),(R u63 Z3244 63),Z545⟩,⟨Z808,Z2255,(R (R Z4074 u32 32) u96 96),Z808⟩,⟨Z1158,(R (R Z2616 u59 59) u179 179),Z1158,Z1158⟩⟩,⟨⟨(R u39 Z309 39),(R u126 Z1546 126),(R u126 Z2997 126),(R u39 Z309 39)⟩,⟨Z616,Z2055,Z3632,Z616⟩,⟨Z948,(R u109 Z2320 109),Z4158,Z948⟩,⟨Z1227,Z2693,Z1227,Z1227⟩⟩,⟨⟨Z399,(R u39 Z1764 39),(R u123 Z3068 123),Z399⟩,⟨(R u109 Z663 109),Z2117,Z3916,(R u109 Z663 109)⟩,⟨(R u82 Z1007 82),(R u126 Z2369 126),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1286 u81 81),Z2783,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u123 Z1387 123),(R Z2884 u184 184),(R u65 Z117 65)⟩,⟨(R Z509 u66 66),(R (R Z1877 u33 33) u45 45),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z509 u66 66)⟩,⟨Z779,(R u123 Z2212 123),Z4041,Z779⟩,⟨(R u18 Z1082 18),(R (R Z2485 u111 111) u128 128),(R u18 Z1082 18),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1481,(R (R Z2935 u59 59) u185 185),(R u65 Z226 65)⟩,⟨Z550,(R (R u39 Z1982 39) u167 167),(R u63 Z3269 63),Z550⟩,⟨Z818,Z2259,Z4115,Z818⟩,⟨(R (R Z1177 u95 95) u119 119),(R u123 Z2629 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R u63 Z1569 63),(R u126 Z3010 126),Z329⟩,⟨Z647,(R Z2059 u103 103),Z3765,Z647⟩,⟨Z960,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4163,Z960⟩,⟨Z1239,(R Z2721 u181 181),Z1239,Z1239⟩⟩,⟨⟨Z403,(R (R Z1794 u97 97) u103 103),(R (R Z3094 u59 59) u188 188),Z403⟩,⟨Z704,(R u98 Z2151 98),Z3929,Z704⟩,⟨(R u82 Z1012 82),(R u126 Z2375 126),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1319 82),(R u126 Z2794 126),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1423,Z2904,(R u65 Z128 65)⟩,⟨Z519,(R (R Z1901 u97 97) u103 103),(R u126 (R Z3228 u125 125) 126),Z519⟩,⟨Z786,Z2230,(R (R Z4050 u32 32) u96 96),Z786⟩,⟨(R u82 Z1113 82),Z2499,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1497 u95 95) u125 125),Z2946,(R u65 Z233 65)⟩,⟨Z557,(R u39 Z2019 39),Z3324,Z557⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2266,Z4135,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2652,Z1182,Z1182⟩⟩,⟨⟨Z340,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u123 Z3050 123) 127),Z340⟩,⟨Z652,Z2064,Z3866,Z652⟩,⟨(R Z967 u81 81),(R u126 (R u109 Z2358 109) 126),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1262,Z2745,Z1262,Z1262⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1814 34),(R u123 Z3105 123),(R u65 Z437 65)⟩,⟨Z721,(R u98 Z2160 98),Z3964,Z721⟩,⟨Z1051,(R u63 Z2401 63),Z1051,Z1051⟩,⟨(R u82 Z1329 82),(R u63 Z2811 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨Z172,Z1440,(R (R Z2910 u119 119) u128 128),Z172⟩,⟨Z531,(R u98 Z1937 98),(R u63 Z3235 63),Z531⟩,⟨Z795,Z2250,Z4062,Z795⟩,⟨Z1141,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1141,Z1141⟩⟩,⟨⟨Z275,(R u126 Z1533 126),(R u123 Z2954 123),Z275⟩,⟨Z612,Z2051,Z3493,Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2273,Z4153,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1214,Z2680,Z1214,Z1214⟩⟩,⟨⟨(R Z377 u136 136),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u123 Z3057 123) 127),(R Z377 u136 136)⟩,⟨(R u109 Z657 109),(R u109 Z2102 109),(R (R Z3903 u32 32) u96 96),(R u109 Z657 109)⟩,⟨(R u82 Z997 82),(R u126 (R u109 Z2363 109) 126),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1273,(R (R Z2752 u119 119) u125 125),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1837 98),(R u63 Z3135 63),(R u65 Z447 65)⟩,⟨Z752,(R (R Z2191 u59 59) u171 171),Z3975,Z752⟩,⟨Z1063,(R Z2459 u176 176),Z1063,Z1063⟩,⟨(R (R Z1363 u59 59) u155 155),(R u63 (R u39 Z2820 39) 63),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
