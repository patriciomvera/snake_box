import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126456320278586) (lf 155655) (lf 155655)) (lf 129204361715851) (lf 123709085524113) (lf 3424519)) (node (node (lf 87420906365063) (lf 133057014022256) (lf 87420906365063) (lf 87420906365063)) (lf 6863008549520194945170) (lf 53332555817037) (lf 3539279)) (node (lf 32437539397651) (lf 1581215) (lf 127558852821190) (lf 3473791)) (node (lf 352291) (lf 129207314768011) (lf 1990771) (lf 119857371365406))) (node (node (node (lf 4765048839) (lf 13825065027) (lf 4765048839) (lf 4765048839)) (lf 26941189349391) (lf 16309182611) (lf 3326245)) (node (lf 10035389090457605750796) (lf 9002857885867424759956) (lf 121510733389981) (lf 3514795)) (node (lf 120409073868947) (lf 1745097) (lf 132506789404841) (lf 15369109520)) (node (lf 1026919682631073954) (lf 14832771277) (lf 8121131123) (lf 1573027))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 62125695688749) (lf 1630359) (lf 3309875)) (node (lf 12013756563) (lf 66524279136297) (lf 1585337444088922204) (lf 3391851)) (node (lf 1288081172555055118) (lf 127007486173319) (lf 129207851638955) (lf 123155503644696)) (node (lf 127005875298439) (lf 113813078204559) (lf 16712114409) (lf 12886327342))) (node (node (node (lf 1171471) (lf 15435874405) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 1117015867118911640) (lf 3350935)) (node (lf 10268893319) (lf 12550824107) (lf 827491) (lf 3408249)) (node (lf 15101075615) (lf 1663051) (lf 1080994217999302828) (lf 119857237147676)) (node (lf 15637749897) (lf 53331750363153) (lf 8658034801) (lf 119858981978166)))) (node (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 8855446076609772716176) (lf 3522841)) (node (lf 113811198713999) (lf 1482805) (lf 6241869853) (lf 3342675)) (node (lf 50029859659795) (lf 1499311) (lf 1908841) (lf 85771570872336)) (node (lf 1400995) (lf 1053962173263995018) (lf 1666395641519816754) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 15704342595) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417102) (lf 6241820755) (lf 3162411)) (node (lf 1204243) (lf 30239992635415) (lf 1008927827197329564) (lf 3342691)) (node (lf 8043618172539944263818) (lf 125358554317000) (lf 136905372803241) (lf 133050571571216)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 8121131093) (lf 14631067738))) (node (node (node (lf 13624254603) (lf 126458467762266) (lf 13624254603) (lf 13624254603)) (lf 11216124826914660876304) (lf 2040021) (lf 3424567)) (node (lf 29139004497941) (lf 11511308765289616048152) (lf 1843421) (lf 3285391)) (node (lf 1302683) (lf 5436416071) (lf 129207784521898) (lf 128653061865496)) (node (lf 8486322024707295297670) (lf 114363102445710) (lf 7852630077) (lf 123156980039726))) (node (node (node (lf 25840603766799) (lf 16107044965) (lf 25840603766799) (lf 25840603766799)) (lf 63225878470707) (lf 12765570287955624935450) (lf 3227973)) (node (lf 10671546503) (lf 846779546229620890) (lf 1876195) (lf 3539321)) (node (lf 12953297041) (lf 99739700883462732043010058) (lf 62129454063665) (lf 128653330300956)) (node (lf 58827831877675) (lf 132505178595533) (lf 3187075) (lf 126456051843126)))) (node (node (node (node (lf 89070240874630) (lf 15033958496) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 12470512450370236071954) (lf 3440927)) (node (lf 113810124955783) (lf 4094107701) (lf 53332555702301) (lf 3539291)) (node (lf 85232590957988797898440714) (lf 12953526449) (lf 66527500755017) (lf 95667175669776)) (node (lf 1417379) (lf 6241755211) (lf 134706483716275) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 119860592590926) (lf 13356032135) (lf 13356032135)) (lf 97318524510351) (lf 14832804051) (lf 3408175)) (node (lf 5570224147) (lf 1396146124410372118) (lf 6510338139) (lf 3457383)) (node (lf 14832345229) (lf 12027628456416746422278) (lf 9150666052578913616040) (lf 10200834072)) (node (lf 88858040197222780681601030) (lf 43435743043599) (lf 134706483601589) (lf 15704342563))) (node (node (node (lf 11476885643) (lf 136354072559706) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 1843353) (lf 3211577)) (node (lf 17044108140563) (lf 1531963) (lf 63229100089443) (lf 3482023)) (node (lf 10671579287) (lf 14027399367) (lf 7315742765) (lf 86871887822876)) (node (lf 3825606697) (lf 53331750412361) (lf 1711438234930479164) (lf 128654538260526))) (node (node (node (lf 43432789794827) (lf 16644874360) (lf 43432789794827) (lf 43432789794827)) (lf 92487031301390908245950482) (lf 120410684874907) (lf 3211591)) (node (lf 1253401) (lf 33539064438813) (lf 1892455) (lf 3391869)) (node (lf 15100747921) (lf 129206509478091) (lf 13577380161131920359472) (lf 10603487262)) (node (lf 58827831861259) (lf 114912858284177) (lf 3293443) (lf 136351656640566)))) (node (node (node (node (lf 2617368583) (lf 15705047146) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 133605361361107) (lf 3178789)) (node (lf 7600842271574581174410) (lf 12416622771) (lf 123709890978005) (lf 3408225)) (node (lf 120409073885339) (lf 680003) (lf 108807456308923179341512744) (lf 9664225296)) (node (lf 1876137) (lf 14027432139) (lf 134156727894194) (lf 12215148598))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 11745452175) (lf 16443482325) (lf 3522863)) (node (lf 12013707411) (lf 828762948696850582) (lf 6376087583) (lf 3211625)) (node (lf 17044242358287) (lf 15503794375) (lf 1630362445917470762) (lf 12886147096)) (node (lf 127005875314855) (lf 12322848423038629232654) (lf 1693423836756607080) (lf 16241279011))) (node (node (node (lf 15944059559947) (lf 128657893703776) (lf 15944059559947) (lf 15944059559947)) (lf 132503030800529) (lf 16711950549) (lf 3440955)) (node (lf 30238650327059) (lf 1414163272303001642) (lf 133606435250403) (lf 3391859)) (node (lf 10671562897) (lf 15638077641) (lf 132507057873069) (lf 102265050841116)) (node (lf 11342766217) (lf 62128917192781) (lf 25636634718) (lf 102266795671606))) (node (node (node (lf 43433863536647) (lf 136354877866086) (lf 43433863536647) (lf 43433863536647)) (lf 133602810945683) (lf 120960977551514) (lf 3342667)) (node (lf 1253513) (lf 106115557138589) (lf 1612345848116297766) (lf 3359103)) (node (lf 1008911880251736216) (lf 129206375243915) (lf 1085497268139327664) (lf 102265185058846)) (node (lf 129204361732267) (lf 132506252353741) (lf 3482023) (lf 119859250413626))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128655343566906) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 132505178546321) (lf 3244303)) (node (node (lf 96216999387271) (lf 136355548954736) (lf 96216999387271) (lf 96216999387271)) (lf 8929061901273753084066) (lf 6510321755) (lf 3162451)) (node (lf 32437539397643) (lf 1532087) (lf 127558852821158) (lf 3506559)) (node (lf 417827) (lf 1053962173398221003) (lf 64329148424243) (lf 123155906297886))) (node (node (node (lf 79187223900077411688054791) (lf 14630469699) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941189316623) (lf 133605361344659) (lf 3211559)) (node (lf 10035389090457605750792) (lf 1499191) (lf 123709890928797) (lf 3539297)) (node (lf 120409073868939) (lf 1876169) (lf 136904835915977) (lf 126453501706256)) (node (lf 1368103) (lf 15906513101) (lf 66528306159669) (lf 13825064995))) (node (node (node (lf 5033385995) (lf 123159932829786) (lf 5033385995) (lf 5033385995)) (lf 26941189333009) (lf 14161600663) (lf 3391797)) (node (lf 14161240211) (lf 66524279136281) (lf 12987084341976450695248) (lf 3441003)) (node (lf 1288081172555022350) (lf 15503777927) (lf 129758144512202) (lf 10201374744)) (node (lf 6715398561535624495238) (lf 114363102478534) (lf 16712114361) (lf 11677491246))) (node (node (node (lf 17043571204107) (lf 15436914790) (lf 17043571204107) (lf 17043571204107)) (lf 63225610018867) (lf 1794139) (lf 3547567)) (node (lf 12282175639) (lf 12550824091) (lf 860261) (lf 3424633)) (node (lf 10537345169) (lf 58829174317131) (lf 1974385) (lf 123155772080156)) (node (lf 1400875) (lf 62127843385361) (lf 8658034785) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 1572931) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 1728595) (lf 3244315)) (node (lf 113810124955787) (lf 3825639475) (lf 6510321749) (lf 3359067)) (node (lf 32437673615371) (lf 1499295) (lf 66528037642343) (lf 86871082516496)) (node (lf 1466531) (lf 1053962173398212746) (lf 1666395641519685682) (lf 128653464518686))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 1360113478899384334) (lf 7852433491) (lf 3309867)) (node (lf 1812111379) (lf 1396146674501828646) (lf 1008927827197264028) (lf 3359079)) (node (lf 1286173) (lf 1630279) (lf 132506789159081) (lf 136349106503696)) (node (lf 30239724199943) (lf 1695823) (lf 8121131061) (lf 15033172003))) (node (node (node (lf 10403045515) (lf 128657491050586) (lf 10403045515) (lf 10403045515)) (lf 132504104607919) (lf 1745049) (lf 3473719)) (node (lf 86321931657363) (lf 136902151184565) (lf 15101305041) (lf 3375473)) (node (lf 10671546511) (lf 7047028807) (lf 1941613) (lf 131951596797976)) (node (lf 3288670247) (lf 113813011087502) (lf 7852499005) (lf 11677769774))) (node (node (node (lf 43432789811215) (lf 16108003440) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 12765570287405265141786) (lf 3260741)) (node (lf 12282224791) (lf 1548349) (lf 1908965) (lf 3187075)) (node (lf 15100780689) (lf 99740291179273090748661770) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 32438747488267) (lf 114912858316945) (lf 3195139) (lf 128655075131446)))) (node (node (node (node (lf 1105927) (lf 1572965) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 14698586323) (lf 3473695)) (node (lf 113811198697607) (lf 7852204085) (lf 6510321693) (lf 3244381)) (node (lf 120407194837147) (lf 1581233) (lf 66527500754985) (lf 100065222246416)) (node (lf 1482915) (lf 7315497035) (lf 134706483585203) (lf 11677319203))) (node (node (node (lf 7305658333200028598407) (lf 123159127523406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524477583) (lf 16443416787) (lf 3440943)) (node (lf 3422773267) (lf 12282388647) (lf 6510338127) (lf 3506535)) (node (lf 14832607389) (lf 12027736542807803314182) (lf 1925227) (lf 95667712540696)) (node (lf 88859811084653856798556166) (lf 12322848423588720623686) (lf 1103514964915290292) (lf 15704809578))) (node (node (node (lf 13624369291) (lf 15033213024) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 2040009) (lf 3309881)) (node (lf 30238247673875) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 10671595665) (lf 1646791) (lf 7584194637) (lf 10469269532)) (node (lf 7046832169) (lf 62128917192783) (lf 1711438234930348092) (lf 131953073193006))) (node (node (node (lf 43433863536651) (lf 128658296356966) (lf 43433863536651) (lf 43433863536651)) (lf 92487031319405306755432466) (lf 120960977617098) (lf 3342663)) (node (lf 1261038683667218452) (lf 4094124077) (lf 57731273482311) (lf 3416479)) (node (lf 15101075609) (lf 113813212455051) (lf 132507057660081) (lf 10940039198)) (node (lf 90067113590792198824411146) (lf 132506252353743) (lf 3326211) (lf 12886425658)))) (node (node (node (node (lf 4764852231) (lf 16107700336) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 133604958691475) (lf 3195173)) (node (lf 7600842271574581174406) (lf 16443154611) (lf 123709890977997) (lf 3440993)) (node (lf 120407194820755) (lf 811075) (lf 108807751488355205353373736) (lf 113259361976336)) (node (lf 1482925) (lf 14832738507) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 16443416725) (lf 3178801)) (node (lf 10403111059) (lf 1515577) (lf 6375989279) (lf 3309929)) (node (lf 1288046537603203086) (lf 13490512007) (lf 1630362445917274154) (lf 10201096216)) (node (lf 127004935774343) (lf 114912858300615) (lf 13872528070710125199416) (lf 16644333688))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 16711852185) (lf 3473723)) (node (lf 30238650327047) (lf 1414163272303001626) (lf 1053968771944571042) (lf 3424627)) (node (lf 12953313433) (lf 1908937) (lf 130307900154029) (lf 12886179868)) (node (lf 15637749927) (lf 53331750395921) (lf 1056889) (lf 12886392886))) (node (node (node (lf 43433863667727) (lf 131957099724906) (lf 43433863667727) (lf 43433863667727)) (lf 133603213631667) (lf 120410617757850) (lf 3359055)) (node (lf 1269787) (lf 1581243) (lf 1612345848116068390) (lf 3383707)) (node (lf 1008911880251703440) (lf 129207314800843) (lf 132506990543024) (lf 12886196254)) (node (lf 129205167038635) (lf 123709085556881) (lf 3514795) (lf 123157785346106))))) (node (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 132506252353681) (lf 3490065)) (node (node (lf 113809185431687) (lf 136355683172466) (lf 113809185431687) (lf 113809185431687)) (lf 8929043885775664726162) (lf 53332555816989) (lf 3277139)) (node (lf 50031738724379) (lf 1532079) (lf 127558852591782) (lf 3539327)) (node (lf 811043) (lf 981897982156300426) (lf 63228563054643) (lf 10604027934))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 25841409253391) (lf 1089990970819895442) (lf 3309863)) (node (lf 11879456911) (lf 31339772796967) (lf 123709890863261) (lf 3162467)) (node (lf 6862900449933387776138) (lf 1745101) (lf 136904835915945) (lf 128652524994576)) (node (lf 30239724216359) (lf 15906611405) (lf 7852679253) (lf 13825761358))) (node (node (node (lf 5033517067) (lf 14630559834) (lf 5033517067) (lf 5033517067)) (lf 62125695688745) (lf 14094483606) (lf 3359031)) (node (lf 14161436819) (lf 66524279021593) (lf 1585337444088922192) (lf 3457387)) (node (lf 10671579287) (lf 1035941177416278150) (lf 129758144512170) (lf 15369175064)) (node (lf 8486285992611741450374) (lf 936862535504150670) (lf 136905574121656) (lf 113261375242286))) (node (node (node (lf 25839664226311) (lf 15704342629) (lf 25839664226311) (lf 25839664226311)) (lf 63225878454323) (lf 12765570287955625001034) (lf 3178821)) (node (lf 10671546515) (lf 12550758555) (lf 893029) (lf 3449251)) (node (lf 12953297049) (lf 58829979639883) (lf 62129722695761) (lf 10469810204)) (node (lf 32438747504683) (lf 62128917192721) (lf 8657969249) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 13825998926) (lf 1335435) (lf 1335435)) (lf 4094042157) (lf 63228026200147) (lf 3359007)) (node (lf 113811198697611) (lf 4094074931) (lf 53332555767837) (lf 3391835)) (node (lf 50029859659787) (lf 1433759) (lf 62129454243913) (lf 9663963152)) (node (lf 1859747) (lf 1679437) (lf 1666395090623021106) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 16241279043) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 6241820693) (lf 3326251)) (node (lf 1812127763) (lf 1396146674501828630) (lf 995415378645057692) (lf 3408231)) (node (lf 51131384569883) (lf 56630151028807) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 56628540203047) (lf 44535523139655) (lf 136905641320661) (lf 15033720928))) (node (node (node (lf 11476787339) (lf 131956025983066) (lf 11476787339) (lf 11476787339)) (lf 132503030849681) (lf 1843401) (lf 3506487)) (node (lf 99516339658901) (lf 136902151184537) (lf 1843409) (lf 3441009)) (node (lf 1302679) (lf 7047094345) (lf 7584194667) (lf 133051108442136)) (node (lf 3825541159) (lf 1712209) (lf 7315628093) (lf 15369355310))) (node (node (node (lf 43433863553039) (lf 16242221170) (lf 43433863553039) (lf 43433863553039)) (lf 63225878437907) (lf 121510733439179) (lf 3293509)) (node (lf 12282159239) (lf 33539064504349) (lf 1941733) (lf 3219847)) (node (lf 15101075613) (lf 99740291233316286277107722) (lf 13577380161132188991536) (lf 133051376877596)) (node (lf 58827831894059) (lf 123709085573321) (lf 3227907) (lf 131953610063926)))) (node (node (node (node (lf 2617319431) (lf 1876160) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 16309199059) (lf 3490079)) (node (lf 113811198828687) (lf 7852236853) (lf 6241820701) (lf 3318163)) (node (lf 120407060603027) (lf 581699) (lf 66528037642313) (lf 102264245534736)) (node (lf 1417385) (lf 6241787981) (lf 133605898215603) (lf 11678277678))) (node (node (node (lf 13745036271623) (lf 13825253454) (lf 13745036271623) (lf 13745036271623)) (lf 11879702671) (lf 1810645) (lf 3457327)) (node (lf 5570256915) (lf 12282388631) (lf 6510338079) (lf 3539303)) (node (lf 8117414155484147122316) (lf 13893181639) (lf 59930564976683) (lf 100065759117336)) (node (lf 88859811120682653817520134) (lf 12322848423588720623630) (lf 1117027413064843444) (lf 16107044899))) (node (node (node (lf 13624500363) (lf 15369764960) (lf 13624500363) (lf 13624500363)) (lf 106114751733905) (lf 1646745) (lf 3359035)) (node (lf 17044108140551) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 12953313437) (lf 15638012103) (lf 7584194605) (lf 95667980976156)) (node (lf 7046897705) (lf 53331750412305) (lf 1711438234393477180) (lf 133052584837166))) (node (node (node (lf 25840603750407) (lf 131956831289446) (lf 25840603750407) (lf 25840603750407)) (lf 133602945179827) (lf 990912328639266970) (lf 3162443)) (node (lf 1261038683667218440) (lf 4094124061) (lf 57731273482279) (lf 3441021)) (node (lf 15101075601) (lf 129207314784459) (lf 132506990739664) (lf 95668115193886)) (node (lf 90068884478223274941366282) (lf 123709085573265) (lf 3350935) (lf 12482797626)))) (node (node (node (node (lf 2617434119) (lf 16241918066) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 16309248211) (lf 3227941)) (node (lf 1187857) (lf 16443220149) (lf 123709890977949) (lf 3473761)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 136905372803303) (lf 119856431841296)) (node (lf 1876141) (lf 15906480331) (lf 133605831098546) (lf 12483584058))) (node (node (node (lf 2885804043) (lf 131955220676686) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 1728711) (lf 3162419)) (node (lf 12013723795) (lf 31339772813337) (lf 1843297) (lf 3342697)) (node (lf 10551960965571011592206) (lf 15503843527) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 127005875364007) (lf 114912858300559) (lf 1693423836756607032) (lf 100067235512366))) (node (node (node (lf 112710479126669) (lf 133055940280416) (lf 112710479126669) (lf 112710479126669)) (lf 7084346957107568115856) (lf 16711950537) (lf 3506491)) (node (lf 10268893331) (lf 1414163272302936090) (lf 1089997568963535010) (lf 3252619)) (node (lf 15100797081) (lf 1646729) (lf 132507057627309) (lf 10469531676)) (node (lf 12416589993) (lf 62127843418129) (lf 1056881) (lf 12214362166))) (node (node (node (lf 81605370723237347941498886) (lf 133056611369066) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 133602945163411) (lf 1810525) (lf 3457359)) (node (lf 32437673631771) (lf 1581239) (lf 1612345298024710182) (lf 3408255)) (node (lf 1008911880117485712) (lf 120410416439435) (lf 132506722107568) (lf 10603749406)) (node (lf 129204227498123) (lf 132505178579089) (lf 3547567) (lf 12483076154))))) (node (node (node (node (node (lf 1204359) (lf 133053390143546) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 8265082710607389065360) (lf 3424537)) (node (lf 113810124972175) (lf 8929061901273685835922) (lf 6241869909) (lf 3293523)) (node (lf 32437673615379) (lf 1532063) (lf 127008761233574) (lf 83572547584016)) (node (lf 1368227) (lf 1053955576194228362) (lf 1666395641519816786) (lf 15369224222))) (node (node (node (lf 10134610055) (lf 15435874371) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417126) (lf 1744981) (lf 3326247)) (node (lf 7674638247921714299016) (lf 31339772698647) (lf 1008927827197329612) (lf 3309923)) (node (lf 8043618172539944263826) (lf 1876173) (lf 136905372803273) (lf 131951059927056)) (node (lf 56628003282983) (lf 14832738445) (lf 7852679221) (lf 14630469667))) (node (node (node (lf 11476770955) (lf 15369715802) (lf 11476770955) (lf 11476770955)) (lf 62125695688721) (lf 1843413) (lf 3408183)) (node (lf 7748434236364146507923) (lf 11511025036863824265240) (lf 1585337444088905808) (lf 3539307)) (node (lf 10671579279) (lf 1646665) (lf 129758144315562) (lf 126454038577176)) (node (lf 8486322021408760414342) (lf 114363102478478) (lf 7852630109) (lf 119858445107246))) (node (node (node (lf 43431850270727) (lf 15705350250) (lf 43431850270727) (lf 43431850270727)) (lf 32439284424723) (lf 12765570287955625000986) (lf 3195205)) (node (lf 12282159251) (lf 102816351084699) (lf 958565) (lf 3506553)) (node (lf 15100780697) (lf 58829174300683) (lf 62129722695729) (lf 126454307012636)) (node (lf 58827026571307) (lf 123709085573325) (lf 3162371) (lf 15369420854)))) (node (node (node (node (lf 1335443) (lf 14631305306) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 12470404363979179180050) (lf 3408159)) (node (lf 96217938911367) (lf 7852171315) (lf 6510321741) (lf 3490139)) (node (lf 50031738740763) (lf 864793395251757214) (lf 62129454243881) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 134706483716307) (lf 133051511095326))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 11879702699) (lf 1745107) (lf 3359023)) (node (lf 3422740499) (lf 1396146674501730326) (lf 1008927826794610844) (lf 3424615)) (node (lf 14832345243) (lf 56630151012359) (lf 9150634525732254580904) (lf 86871619387416)) (node (lf 56628003266567) (lf 44535523139599) (lf 136905641320629) (lf 15436374118))) (node (node (node (lf 13624270987) (lf 133055537627226) (lf 13624270987) (lf 13624270987)) (lf 106114751766673) (lf 2040033) (lf 3522871)) (node (lf 1237015) (lf 7084382990303170461848) (lf 1859683) (lf 3457393)) (node (lf 1302671) (lf 5436416009) (lf 7315742797) (lf 136349643374616)) (node (lf 7046766631) (lf 53331750412365) (lf 1711438234930479196) (lf 126455514972206))) (node (node (node (lf 25840603750411) (lf 16643981413) (lf 25840603750411) (lf 25840603750411)) (lf 92484965266054652776169490) (lf 121510733373595) (lf 3342661)) (node (lf 6715326495144419672198) (lf 4094124085) (lf 2007269) (lf 3375485)) (node (lf 12953264273) (lf 120410416455883) (lf 13577380161132188794928) (lf 136349911810076)) (node (lf 58827026554891) (lf 132505178595529) (lf 3260675) (lf 133053121708086)))) (node (node (node (node (lf 1543626759) (lf 15436611686) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 14295916691) (lf 3522847)) (node (lf 6420178585566483398790) (lf 93091568025198314593337364) (lf 105180088500219139439820828) (lf 3375457)) (node (lf 120407060603019) (lf 614467) (lf 66528037642281) (lf 12886081552)) (node (lf 1482921) (lf 7315628109) (lf 134156727894226) (lf 12214255651))) (node (node (node (lf 900812294652502150) (lf 15369617486) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745452199) (lf 2007253) (lf 3506479)) (node (lf 5570453523) (lf 100617327796375) (lf 6376087631) (lf 3178857)) (node (lf 1302559) (lf 127007486189767) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 127005338443943) (lf 12322848423588720590862) (lf 2039929) (lf 16107462768))) (node (node (node (lf 7453250302387237781643) (lf 126458870415456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607913) (lf 2039961) (lf 3391803)) (node (lf 30238650343447) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 15100797085) (lf 1712329) (lf 132507057873101) (lf 100066027552796)) (node (lf 11879653543) (lf 62127843434513) (lf 1056863) (lf 136351119769646))) (node (node (node (lf 43432789794823) (lf 133056342933606) (lf 43432789794823) (lf 43432789794823)) (lf 133603213615283) (lf 120960977617050) (lf 3244363)) (node (lf 1253527) (lf 106115557187765) (lf 1612345848116297798) (lf 3539325)) (node (lf 864778000343957648) (lf 120410282221707) (lf 132506990739632) (lf 100066161770526)) (node (lf 90068884532266470469812234) (lf 132505178595473) (lf 3449251) (lf 113262180548666)))) (node (node (node (node (lf 4764917767) (lf 16644571256) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 14698569875) (lf 3309861)) (node (lf 44533509398543) (lf 16443154581) (lf 121510733455517) (lf 3490145)) (node (lf 120409073901723) (lf 1679561) (lf 132506789404873) (lf 123154966773776)) (node (lf 1876149) (lf 13758980237) (lf 2007157) (lf 1572899))) (node (node (node (lf 5033287691) (lf 133054732320846) (lf 5033287691) (lf 5033287691)) (lf 26941189365777) (lf 1728663) (lf 3277107)) (node (lf 14161207443) (lf 66524279136309) (lf 12987084341976450695248) (lf 3359083)) (node (lf 1288081172555055126) (lf 13893165191) (lf 130307900334283) (lf 119856968712216)) (node (lf 127005338427527) (lf 114912858267791) (lf 1693423836756508728) (lf 102266258800686))) (node (node (node (lf 918828892453707914) (lf 136354475212896) (lf 918828892453707914) (lf 918828892453707914)) (lf 1466419) (lf 16711753881) (lf 3522875)) (node (lf 10671562903) (lf 1414162721943142426) (lf 1089999767986790562) (lf 3375481)) (node (lf 15100797073) (lf 15638012041) (lf 1067481769849749676) (lf 113260167282716)) (node (lf 15637815465) (lf 62128917192777) (lf 1056865) (lf 113261912113206))) (node (node (node (lf 113809185431691) (lf 136355146301546) (lf 113809185431691) (lf 113809185431691)) (lf 133603213598867) (lf 53332555817045) (lf 3490127)) (node (lf 50029859676187) (lf 1581231) (lf 128108608643271) (lf 3441023)) (node (lf 319523) (lf 129206509461643) (lf 1085497268139327664) (lf 113260301500446)) (node (lf 129205167055019) (lf 132506252353737) (lf 3383707) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221e38f82470f91 0x222638b82470f81 0x222e1e984b30765 0xf1a446c3570651) (w 0x13da447c3cb06a2 0x1a411448918656 0x225637d86aa9127 0x18ca306c6fb0c19)) (q (w 0x142c42f48978dca 0x43c09f489990ae 0x227602680969137 0x22444fc3eb078d) (w 0x228e37286e29143 0x229637186e50d99 0x1402453c10f0ff5 0x115419448a989b2))) (q (q (w 0x18be37d862e9157 0x1a6e37186e50d35 0x142c2dc46e3898a 0x21240878800915b) (w 0x22c63068696915f 0x1c0c2ec48b38286 0x185445bc5fb116b 0x176245dc1431173)) (q (w 0x1b7c45ec5ff0df2 0x230637d86de917f 0x1be2461c6fb0d2d 0x176434b88c58df6) (w 0x1b7a464c4c5118f 0x22b427b88cb912a 0x1bec32a48cd8a16 0x1e341f2870a8cab)))) (q (q (q (w 0x19b434a861e919f 0x16f2468c31d031e 0x17e435848d3917e 0x1b7a46bc4fd11ab) (w 0x22fc45648c5918a 0x2306460864491b3 0x14c246dc37b08e5 0x107423948dd83b6)) (q (w 0x23861cc888c91bf 0x1bec36548e38792 0xfac1f8832891cb 0x23a61b9832891cf) (w 0x50430bc5fd0c2d 0x23ae2ec8705021e 0x89a302c6a10c09 0x18bc36548ed835a))) (q (q (w 0x18d4368861291df 0x23ce19583c891e3 0x50247ac3e50989 0x238c1e548f7821e) (w 0x12c425a878091c7 0x210c25c878291f3 0x7b411448f991f2 0x23f63ba877911f7)) (q (w 0x23fe0c5827f0021 0x9c430c86eb0c79 0xbbc2e8463d831e 0x15b2480c5db0b56) (w 0x1aaa481c2450a2e 0x22942b648e591ca 0x24162a6850b0b7e 0xfa419449078bb6))))) (q (q (q (q (w 0x242e1a883451213 0x50a486c8f10281 0xa64140490f81ae 0x5940b388108533) (w 0x17e431a822a9223 0x1d6a489c1430c26 0xfcc2ba491582e6 0x1ce40b6872c922f)) (q (w 0x246e21788e09233 0xc7434986dd0cd1 0x1bcc34c4497892e 0xbfc3ba46938de2) (w 0x1a8434f491d8602 0x2486368867c923f 0x18dc33fc6a10cfd 0x17de2fb86489247))) (q (q (w 0x42492c8b10985 0x1a2a493c115022e 0x1972345c6970df6 0x1bcc32b49298bf6) (w 0x1a3a496c60f1257 0x1ea400849299252 0x24be3d080108f53 0x42498c7ad0021)) (q (w 0x17d4337479d8f3a 0x24d61f683289267 0x24d249bc33d0785 0x1bfc2ec49358936) (w 0x24ee1be880c9273 0x18d2455c44b1155 0x2c093493d8bf2 0x14c23941278252)))) (q (q (q (w 0x24fe1f383288253 0x424a0c815101a 0x19124a1c11b023a 0x230415749458df6) (w 0x252612f82da928f 0x185415785fb0c99 0x25362fb86109297 0x253e2b885fd0da9)) (q (w 0x1c023ccc7990021 0x18d62ec86350da2 0x17f431c49518456 0x255637986f092a7) (w 0x186a2fdc5fb0c29 0x255e0c786510dda 0x18824acc6650639 0x11e22fac18f0bea))) (q (q (w 0x13bc2cc462186fa 0x231c261495b89d2 0x2034045892e92bb 0x25860ff854692bf) (w 0x42349c693098d 0x13642a2496380a2 0x19ee37d867a92cb 0x1bcc34649678d2e)) (q (w 0x25ae2ed881e92d3 0x184a4b6c3350791 0x176c42f496f9242 0x178c3c849718bbe) (w 0x225c32449738f06 0xf0c02780968c93 0x12ec3ba48978792 0xdf423949758f8a)))))) (q (q (q (q (q (w 0x1e4425c885092ef 0x25ee28584fa92f3 0x25f63c884bb1081 0x42472c8e50ae1) (w 0x1e94008497f8f2a 0x215c25a87888f4b 0x260e268878a9303 0x134442c49858f1e)) (q (w 0x261e4c284b510ba 0x26263c384b510a9 0x1eb63d684b50ee5 0x262e27484ef0b2d) (w 0x7124c6c90b0af9 0xd6429741c5830e 0x1d9a4c7c57b0aee 0x2646400878901fa))) (q (q (w 0x185630a86a10e05 0x1c0e1ab835b0af9 0x210a4c9c5f90d9d 0x15824cac7630912) (w 0x1afa4cbc4ed0746 0x266636f86bf8df6 0x266e2b588a50b7d 0xb724cec3410791)) (q (w 0x15b24cfc2f503da 0x1b9436d49a191de 0x1b5a32cc6590db7 0x152c2bb46d78df6) (w 0x269619f80329347 0x269e3f081ad1091 0x191a4d4c6d70d95 0x131a323c6d90de6)))) (q (q (q (w 0x39400844c78d36 0xf341e449ab81d2 0x26be276855e935b 0x175c2a6850b1335) (w 0x8b432482aa9337 0x1926324822c9363 0x26c613481ed1361 0x18644d9c6eb0bcd)) (q (w 0x7bc4dac18f0006 0x16843c849b783ce 0x26ee37986d89373 0xab24dec6d70dbd) (w 0x216a323c5890c8e 0x7b411649bf8af6 0x270e16187409383 0x179e2f485e70005))) (q (q (w 0x97c2ff86450559 0x16842c545e98dbe 0xabc46085be938b 0x18c63798630938f) (w 0x272640481ed0fad 0x46449380930409 0xfbc19449cb809a 0x9c05d8010939b)) (q (w 0x274613482de939f 0x174a2fec5fd0cbd 0xbd42e949d38b42 0x16f24eac5d70926) (w 0x131e26389d78586 0x13724ecc1ad09f9 0x1bba26ec18d09d2 0x277616d89db8caa))))) (q (q (q (q (w 0x15224efc5f90c95 0x174a4f0c05100a6 0xdec1e549e393ba 0x134027854893cb) (w 0xf94123857093cf 0x16fa4f5c5d713d3 0x12d43bf49ed8a16 0x12ec3c149ef8966)) (q (w 0xdec4f7c9ef1066 0x12d43a049f191f2 0x12d43bb49f38e5e 0x9a42c649f58fc6) (w 0x27e64a1847a93ef 0x27ee090841f08f5 0x18623d6c7ad0021 0x27f60c786830dd6))) (q (q (w 0x1b624ffc1ad1361 0x12d43ba46d98c62 0x48423b4a018f92 0x216425a878a9407) (w 0x281e36886c4940b 0x274429e8a098cb6 0x282e42e87fb03da 0xaac4efc9df0d61)) (q (w 0x1bcc3604a0d89fa 0xb745048538941f 0x28462fe82d89413 0x27ac477c8ef0451) (w 0x18c436049eb848e 0x15d2318c53d0452 0x1bac34146c18a96 0x19d2509c6650d07)))) (q (q (q (w 0xda433286758dd6 0x126449a4a15863a 0x24404a897e926b 0x28661bd847a942f) (w 0x27b250dc5090b7d 0x15342ea49ed8bae 0x30c08e892e943b 0x207a50fc47308f2)) (q (w 0x15342b74a218586 0x289622383289447 0x107c513c445066a 0x203c1be836f0022) (w 0x203a514c77b0972 0x1dec49784b906fa 0x28a2515c0eb01ce 0x1e8440a8a2b0616))) (q (q (w 0x28ae185877a9453 0x28be4068a2d8976 0x12d45154a299452 0x28c621783289457) (w 0x2042519c44d144e 0x2032514ca2b1452 0x10bc4708a2d0792 0xa40168031088a)) (q (w 0xf2c514c8151452 0x28ae51780310052 0x1aba517c41d08f5 0x26841154a358dca) (w 0x28de19e83ca9343 0x28e640683ed1281 0xca451dc49b08f1 0x28f61e18413066a))))))) (q (q (q (q (q (q (w 0x28f451fc04b078d 0x107c209892f1472 0xca251ec80d102a 0x126c1e28a41866a) (w 0x290e23d89770096 0x11ca522c49b0651 0x126c2394a478932 0x39c525ca271493)) (q (w 0x290e5238a430022 0x38c23a892702ed 0xfd451c8a270932 0x203c51e8a4307ce) (w 0x1dec25a84b91022 0x28ac516880d0616 0x38e3d088151452 0x28e20bbc2f50eb5))) (q (q (w 0x28a61d583f5888e 0x28ae01680310889 0xd5c516c4350651 0x28ac4fc4a438742) (w 0x12c425a880f0ef6 0x1e8451489f99022 0x27e63d089f89453 0xca2526c095078d)) (q (w 0x12e44078a471492 0x29341e1877b066a 0x38c3d088150392 0x27e6514893713f2) (w 0x291e01480310789 0x11ca4fcca2913f2 0x12dc408880f0992 0x27e64fc880d0966)))) (q (q (q (w 0x257a514c3350785 0x1dea4afc80d0122 0x7244078a4d0972 0x28e449b8a47147a) (w 0x27e407187a1101a 0x11341944a3d888e 0x1b7c2d085bc948f 0xaac2ffc6450bfe)) (q (w 0x11e408f87f304d2 0x207c19482c30936 0x1144227844d0e72 0x1f6c0d188150bae) (w 0x12ec3bd844701c6 0x12dc407841d103a 0xf2a51ec9f9147a 0x107c4af880d0062))) (q (q (w 0x203c25a877b0966 0x27e451e88110962 0xf2c1d08a40949b 0x293440a8a1f078e) (w 0x1dec20f841312be 0x12cc25a880f101a 0x27e451e88110962 0x28f61b78a2493f3)) (q (w 0x12d425c8811101e 0xcd40e4830d0ef6 0x38c3d08815067a 0x11da520c03113f2) (w 0xddc1944a4d8992 0x293420f8413125e 0x205418681c90672 0x203c3d080311286))))) (q (q (q (q (w 0x12cc25b877b1022 0x38c520880d0976 0xe6c23b4a4193f2 0x204451e880c949f) (w 0x3943bd84b50976 0x27e440a841f088a 0x137c2804a3d9482 0x108420b832906e2)) (q (w 0x26ac0e1844503b6 0x12e4406877b012a 0x205451e880f096e 0x13c0088a4101c6) (w 0x2042528c7a113f2 0x29562588a53889a 0x11343bd84b51021 0x107c52bc44501ca))) (q (q (w 0x29045288a55101e 0x1e844fc804f0022 0x445208a5694a3 0x29563d089f9009e) (w 0xe1425c80950ef5 0xc7c52a841f101e 0x7244fc804f0022 0x295607187a114a2)) (q (w 0x295e25c8a3d101d 0x203c20f811b1499 0x203425984b71022 0x295452b877b012a) (w 0x13c0088a510392 0x2564fc80e30f42 0x20440e4c3f50791 0x203c25b84b1101a)))) (q (q (q (w 0x4404a8a41147a 0x28e41e44a3d8f42 0xd5c1e44a51901a 0x294e2598a5294ab) (w 0x290451e8a55101a 0x12c44084a3d812a 0xf241be83ed101e 0x29044fc8a53101a)) (q (w 0x203a529ca3d012a 0x24ee25884b31276 0x25452083ab0391 0x27e451e893b1022) (w 0x203c1bb8a24812b 0x20445298815096e 0x7264fc8a3d1276 0x2560e480951019))) (q (q (w 0x27e440a891b1455 0xa452083c9012a 0x1b44d841c9812a 0x1c5c3f987c11032) (w 0xc1c18682c306ea 0x1ce4194881f02be 0x1144226844f103a 0x20545158413083a)) (q (w 0x27e407187db0346 0x204425d877b012a 0x203425b880f0966 0x77c29740958392) (w 0x206c071c5750af6 0x1b1429d854b0a9a 0xbd416e865b0bf2 0x205451341c9902a)))))) (q (q (q (q (q (w 0xdbc0a481268bf3 0x203425b880e824f 0x291a362c37106ea 0x12cc40889b1888e) (w 0x20424fcc815101a 0xdec40784b11466 0x27e640a86c513f2 0x203425d81490ef5)) (q (w 0x250c3bd4127824e 0x2044222833f096a 0xe1c1c484710bf2 0x27e402987a1024e) (w 0x17e619f8444824f 0x28f63d08471124e 0x12e440881570ef5 0x2032520c80f0962))) (q (q (w 0x44c51e877b0976 0x47c3bd4a3d9482 0x14c406838b0976 0x4842fc892e8717) (w 0x1dea520c05308e2 0x290440784b9060e 0x27e451e81270716 0x27fc2838816824f)) (q (w 0xb0c362881909be 0x113421e881f0652 0x104c036881d089e 0x1fcc3e087db083a) (w 0xc2c38b8739149a 0x57c0ae8307061a 0x12dc3bd8811101e 0x1e8440a84bb0966)))) (q (q (q (w 0x26921c5c127012a 0x107c194892f06ba 0xdbc1be88150826 0xca421a84768d8b) (w 0x1b14222835313f3 0xdbc0938095102a 0x15ea093c38b101a 0x117419446c587e6)) (q (w 0xcf40f681c893ff 0x4141e48819089e 0x1f043ad839906e2 0xc340ab8a330fe6) (w 0x20443bd844d060e 0x49c40784b10972 0xd8440a838b101a 0x12e40a7877a824f))) (q (q (w 0x26c20e4c80f024e 0x20540e48a3d86de 0x1dec20f895e8393 0x290625884b5101e) (w 0xf040e48811088a 0x2032093c1270756 0x162a093c1270716 0x7262d085bd137a)) (q (w 0x49c1c5c14908f1 0xf1440684bb0ef6 0x11e2523c127099a 0x1fca0a3c127028e) (w 0xf0c4064a4d83da 0x291c0a3877b0976 0x5f20a3c4cd024e 0x44c4d283eb01f2))))) (q (q (q (q (w 0xd5c23c8a1f0652 0x20343bd895f078a 0x12cc25a8413083e 0x20540a38811088a) (w 0xf0a04ac127012a 0xf2c4af84171472 0x203409384b11022 0x203c25c877b096e)) (q (w 0xca204ac445012a 0xe8422283570862 0x22220a3c095102a 0x51c1e1417d810e) (w 0x26c20a3c127101a 0x204440784178936 0x20540a384b3096e 0x30c5254095812a))) (q (q (w 0xf1c015804b125e 0x203c04a8127102a 0x10f40938472828f 0x29124afc095101e) (w 0xcec4af89a58932 0x203425d877b1286 0x2543d08815028e 0xc2c3ed4147901e)) (q (w 0x287e40a841692bf 0x203a0a7c14f078d 0x203c0a38479143e 0x49c0a74147824e) (w 0x12e43bd84b7101a 0x53e1fa8147828e 0x53c25b838b101d 0x104c513414f824e)))) (q (q (q (w 0x203c4068a3907ce 0x53c3bd84b90976 0x51c2658147102a 0x53e5218478828f) (w 0x53c1e38a4108f5 0x1dec19f8943102a 0x203c09387a1096a 0x2044259880d0962)) (q (w 0xf2a04ac147012a 0x26ac49d808b0886 0x203425a877b0f42 0x11ec04a88110966) (w 0x1dec4d5893b023a 0x2543d08811096a 0x51e40a8417024f 0x53e40b84d11031))) (q (q (w 0x12ec0a6c14d0ef5 0xdbc1e2438b901a 0x113422389b11282 0x273c05d892f005e) (w 0x11dc40687a1102a 0x1e844d5877b0976 0xbe0a38127012a 0xbc094814708ed)) (q (w 0x28e41e2402f828e 0x12c3bd84bb101a 0xe2a094c053023a 0x49c094847906fa) (w 0x104c04a8443028e 0x12ec5284129805e 0x26ac497877b004e 0x110c05f84130252)))))))) (q (q (q (q (q (q (q (w 0x2543d08127005e 0x25425c814c805f 0x13ec4ef82ae812b 0xbc04a880e817f) (w 0x25618687c0805f 0x15ba093c3ed127d 0xfcc1e1412991de 0x5364a78638828f)) (q (w 0xc7400189b30cc9 0x98413389b48717 0x6b447284f887db 0xca21fac5d70a16) (w 0x7b4504463987fe 0x136e27484da8ccb 0x1e863e284b30f91 0x12a625483250955))) (q (q (w 0x165a255c6a10da5 0x106423b88e58872 0x24ee1bd83c291df 0x1c4a49fc3530889) (w 0x13024a0c7bd00d2 0x3ec23e813f1162 0x253e20e8a2f08e6 0xb724d5ca4f08f5)) (q (w 0x1bcc30749b385ea 0x277e2d088d2939f 0x1bf2463c8c70981 0x11962ec846512d2) (w 0x282625885df0906 0x287e1ac83510a09 0xe1a520c92d05b9 0x291623b847300a6)))) (q (q (q (w 0x291e156894d0285 0x15da2afc3a50abd 0x259c25f4a4b84ae 0x14da527c3d3076a) (w 0x14742be4a518a9a 0x1a364e7868c94a7 0x273e08784691136 0x1b4452ac7010bb1)) (q (w 0x2966284857c94af 0x18e24ffc45913fd 0x3fc234463987f2 0x85c2af4a5b86ca) (w 0x1a3a52ec57d0aea 0x22c426248b7916e 0x297e03583d50282 0x1112530c0fd027d))) (q (q (w 0x120c2344a63867a 0xf24014889694cb 0x28fe0298a3e94cf 0x1a2e233868b0981) (w 0x18562ec86150281 0xdac2f986610cf1 0x12ac34f4a698006 0x14341ef856a8957)) (q (w 0x13144b383b294d7 0x29be45c813e94db 0xab2538c06b1175 0xf4c2b5494d929a) (w 0x29d61e884c494e7 0x29ba53bc483118d 0x1a642604a79821e 0x173c34cc6f10de6))))) (q (q (q (q (w 0x1bf42ec4a7b8906 0x29fe24988c694fb 0x2a063ba8a790f7d 0x12ae26084ab0ad5) (w 0x176437886f30df9 0xc7237ec5cf0de3 0x12e4540466f8cde 0x22dc2354a818eea)) (q (w 0x1044345848114d2 0xc2f986610d12 0x1ccc54080d501a2 0x14cc3c987c30896) (w 0x1dd408784b1084e 0xe41d5830b0f7e 0x1f3415a8a268d17 0xad434587c8856b))) (q (q (w 0x166c13e827b0022 0xc942c08795086e 0x13044618644856b 0x1f02322c0d7055a) (w 0x120c322868b923a 0x1ccc16184b104be 0x10dc2cd87bd0896 0x230e17d87c08c8b)) (q (w 0x1f5a540c3010f81 0x1f1c15a84490c8a 0xad44d887c8856b 0x1b3a15ac3250f9a) (w 0x29da322c56b14ae 0x1f344d887c9096e 0x1a5c2614a83864a 0x1f22542c6f90df6)))) (q (q (q (w 0x80c47f4a8788b2 0x2a2e17e87c09513 0x1f1c15a8a830f89 0xa040058204856b) (w 0xb7c2fe87049507 0x276c2ea4a8d8bb2 0x48c3df82f505b6 0x3ec12f80c10022)) (q (w 0x166c3ca89270eaa 0x11ec239847d0872 0x1f4a15ac54b056a 0x1bcc53e492791b2) (w 0x2a4621b8596951f 0x15aa15ac2b50a7e 0x193a452c8ad114a 0xab4382864f8cc6))) (q (q (w 0x29dc3e44a938bb2 0x12c419287cd1362 0xc943e689b10f92 0xf1c01583c2952b) (w 0x2a661e6895c952f 0xf2a54aca950f8d 0x2a6e2fc833f004e 0x141718a810249)) (q (w 0xbd416d4a81800e 0x10e4540859a953b 0xad423d8473093e 0x2a2c1404a81952a) (w 0x23bc2d8879505c6 0x2a0429f85970b3a 0xad615a8007152a 0x2a42173c2e70409)))))) (q (q (q (q (q (w 0x193c15848ef89b2 0x1f5c2ef8a869503 0x130a15ac2b50bb6 0x17744634a8787a6) (w 0x17744ae4a8b8fa6 0x2a563e283d30fa6 0x155c24184b11515 0x2a2e3e682b50652)) (q (w 0x2a7e0268a890409 0x12e43ba891d02f9 0x1b2c380856d0bb2 0x1aac35886fb0da2) (w 0x113c3eb850b09ee 0x1e5454f8549099e 0x1f5a0bec7cf0fa6 0x167c267844f119a))) (q (q (w 0xcac0be859b0b3a 0x17741e183c7152e 0x1f020bec7cf0fa6 0x1c42355c77502c2) (w 0x15ac1eb87c102ea 0x176437c86fb0d96 0x113c3eb850b1543 0x12dc3e787d30bba)) (q (w 0x2a2c3e4817d0f8a 0xe742ab83a30ab6 0x152c15a87cd0652 0xb9e02882e682fb) (w 0xe740be84730f8d 0x1f3415a8329074a 0x6e45448a8282fb 0x149428085030062)))) (q (q (q (w 0x152414d81a10b6a 0x5f426c85970b3a 0xad4194839d0ab6 0x130a0bec7cd0f2a) (w 0x1bec388869707ca 0x176400886f900fe 0x1e541e38a970842 0x5f454a87d30bca)) (q (w 0x12c41d184830fa6 0x1f240be87cd1462 0x1b4434e84c4856b 0x1a761e6856b0d9e) (w 0x155c367c4150651 0x5f43e682b51507 0xad41ce86ce856b 0x1f1a15ac17d0f9a))) (q (q (w 0xad60be82b5083a 0x10f41e14a8b889e 0x1f1425b8aa0952b 0x142c20e87c7152a) (w 0xe741d187cf0fa6 0x176c15a817d0a96 0x1f343678a8b0fae 0x5f43e68a8302fa)) (q (w 0x2a2e28584f6856b 0x16bc194855b0341 0x6e42814aa18866 0x9d42cc4aa38a4a) (w 0x12c453d4aa58b5e 0x108c4b1847894f7 0x15240dd8a7b0f8e 0x14941ce83a50a06))))) (q (q (q (q (w 0x167c2198aa10652 0x5f42a587cd0f2a 0x14020ddc2b509b2 0xf4c2558509087a) (w 0xe741d189370f8a 0x13642a587cd0652 0x120c20a817d056a 0x258e3e9817d0962)) (q (w 0x156c2a482e708f1 0x1064194839d074a 0x258c2cc87c709b2 0x5f415a84d90376) (w 0x1f220ddc7950f9a 0x6ee0dd82e7889e 0x2572334c6690639 0xd04283496387a6))) (q (q (w 0x140446e850694f7 0x195e547865691bb 0x10f40be4a8f85ba 0xad43e684d911ba) (w 0x5f43e68a830376 0x1f242ab89fe82fb 0x1f5c2ee85df0fa6 0x5f63e6817d0bb6)) (q (w 0x1f0416181730e65 0x43c34541bb8f7a 0x712541c2df056b 0xc0c15c8205032a) (w 0x9f4073859b0b86 0x2a862588a76838b 0x1ef44a780d70e65 0x1dd450081c508ae)))) (q (q (q (w 0x28fc2a389430022 0x71625e87951536 0x78c17289b30f7d 0x1a7c350865d0a8e) (w 0x1f143d083d3097e 0x12841d08755038a 0xdd407d847308fa 0x12f455087c71356)) (q (w 0x1f4c3e6832902fa 0x43c16f41c585ce 0x250e1ba8a4885cf 0x17740e2494f8f8e) (w 0x43c23441c58fa6 0xf0c1f5889c9367 0x1abc27b832b11c6 0x1f342ec86ff0dca))) (q (q (w 0x37c230489d9536 0x1abc27b832b088a 0x22742ec86ff0dca 0xdc42a184cf0a8e) (w 0x12c40be87cd0652 0x1f243eb850b0bc2 0x166c0cd85b481bf 0x4409080c1040a)) (q (w 0x37c3e389ab00a2 0x1e541b88a9b0a8e 0x37e3e6832902fa 0xcb4336c66d0639) (w 0x133c30f84f70d2a 0x16ac0e88597031e 0x16fc2b8859f0b52 0x1b9c35986d3115a))))))) (q (q (q (q (q (q (w 0x12fc2aa869f0d42 0xf4c28585e10956 0x12fe1ba84728957 0x12ac23e84830f8e) (w 0x1f2406f87c50f42 0x1f3c3e587930f86 0x1f4c3e68329071a 0x176206fc1c50fae)) (q (w 0x29243e344ab8972 0x1b44380868b0956 0x133c19584f70d62 0xdc41f385430786) (w 0x1f3c3e9850b0bc2 0x12ac46285be8b57 0x133c2cb469f8586 0x22b427b859f0d63))) (q (q (w 0x1bec37286df0d5e 0x142c2f086f90dfe 0x167414d85b48da3 0x1b442ec46d38b2e) (w 0x1f3c3e987d70bc2 0xc7449986268da3 0x13e42d482c50362 0x1b7c35788ad0b7e)) (q (w 0x1be437f86fb0dca 0x1f0c3ba869f0956 0x142c2f087cb0f26 0x1f3436984cf0fae) (w 0xb1645f85be8363 0x6c407587bd0586 0xcac196832f088a 0x142c2f084b70da2)))) (q (q (q (w 0x253c3e787d30fae 0x16ac3e284510e66 0xca41c6817d01be 0x37e0e287d70f9a) (w 0x68454f85af0b35 0x15d42bd85290422 0xfa42a383c7152e 0x12dc46340eb86e2)) (q (w 0x6c624185df0f8a 0x13dc27e81cf0a35 0x37c07581b0838b 0x1e543e6817d0652) (w 0x6c618987c081d7 0x1a7e1fc85ab8af6 0xca40be80eb0f92 0x38a075c0df0f9a))) (q (q (w 0x37c0be87cd1532 0x1f2425884830f92 0x1abe07587d70bb6 0x1abc368c3f901c5) (w 0x1f34194817d01d6 0x8442bd40eb81be 0xb9402883a1040a 0x151c3ca89ab08e6)) (q (w 0x284c18e46af86ea 0x3ac35787c68dcf 0x5f43e6832901be 0xb8454187be81bf) (w 0x1a3a075c25f03c6 0x112406f46af8d42 0x1c0621a84728dff 0x19f244ec12308f5))))) (q (q (q (q (w 0x249c3e7467d94ae 0x249e07187d2918b 0x37a499c8db0f8d 0x29dc499494f886e) (w 0xf341e989269267 0x1be437d8697098a 0x1f2449987c50bb2 0x10d437f87cd088e)) (q (w 0xb6a37cc17d01be 0x66c14046578cae 0x30409282050616 0x151c23d82e100a2) (w 0x1bee46d837b093e 0x1a2a3d0c4470f41 0x1e8437d87c70972 0x1e544a7859b0df2))) (q (q (w 0x1f2206fc0df02fa 0x1541c246f9918e 0x12aa37dc5450a86 0x37a255c483150a) (w 0x37e37f87d70bb6 0x1b4a24cc49911b5 0x13643e68a91089e 0xad453246ff81be)) (q (w 0x1efc32e86a10d1e 0x1f1c25882e101d6 0x1a3e47780de856b 0xad2350c9db0ba5) (w 0x1f24347832906ea 0x150c1b087cd0dfe 0x37c4b284d90b3a 0x14742ba40df82fa)))) (q (q (q (w 0x1a3e0358140856b 0x1c14331865f01d5 0x5f42ca85450bb2 0x136e0c684da81d7) (w 0x16ca0e1c1870385 0x63426f459589de 0xa160c5828489bf 0x71a102c1890409)) (q (w 0x62c14341c7830e 0xa0e0c58282850f 0x16d2140c18b0501 0x13ac29644ef89de) (w 0x14c627585308a5b 0x14ba2b0c4ed0ac1 0x62c14c452f89d6 0x16ce0458a168533))) (q (q (w 0x22b20fac18103e9 0x138c28c45b58bc2 0xcce18a83328a33 0xdaa1b6c31706d9) (w 0xc5c1b4436b862e 0x7de0c081f686d3 0x9ca28dc4e30a35 0x60c13842738306)) (q (w 0x9be0c1826e84e3 0x1042207c319081d 0x6040f944118632 0x6d60bf81b483e7) (w 0xcc20d9c17f0365 0x61426a4331862a 0x134e0c284d289ab 0x243a26bc18509ad)))))) (q (q (q (q (q (w 0x178c4eb465f896a 0x1e5625c889a8dff 0x23d23d0c4b114c9 0x1784481489b8bca) (w 0x23362f088cc915b 0x272a31ec1830c79 0x179452748ef8312 0x240e18b8a6891eb)) (q (w 0x26da263c5e3098d 0x12cc536490f8302 0x24ce25d8a5e924f 0xa255c4b50955) (w 0x17cc00145f18be2 0x17ae2f580028be7 0xa2f6c5ed0005 0x180401140038bde))) (q (q (w 0x17be30c818e8047 0x63a300c61b031d 0x187c0c746198c3a 0xa5e3218296831f) (w 0xc7230dc6670639 0x1c142ec431d8cd6 0xa5e37982968bb3 0x8a303c6e50c0d)) (q (w 0x198c30440238dca 0x187637586a48c13 0x17aa30fc6eb0c51 0x1bb430045eb8dda) (w 0x186e376861a8c03 0x18622f6c6dd0bd9 0x1b7433446198dba 0xe36480028c53)))) (q (q (q (w 0x1a1a18ec6c90639 0x1a542f846438d2a 0x198e34a866c8be3 0x18b2313c6610c4d) (w 0x19842f9462d8cc2 0x61e0c380108be7 0x420c9c1930021 0x624008418d831a)) (q (w 0x62e0c580108313 0x420c8c1910021 0x1ebc00846618ee6 0x19a63db80108ccf) (w 0x42335c7bb0021 0x1c3c008466d8f66 0x2600481a08023 0x682006c00d0341))) (q (q (w 0xc6c26a400f801e 0x134e18d84d28343 0x68226ac31b09ad 0x138426941a189c2) (w 0x135627084d489a7 0x23d226bc4e909bd 0x12e44e744df8966 0x1a562ef8aa08d0f)) (q (w 0x37a255c5df0955 0x37a352c7cd0d9e 0xae43de40eb81d6 0x16fc0d182bb0586) (w 0x1b443e942b989f2 0x28d445182b90a16 0x10fc3eb87331272 0x1f3c3e6844f08a2))))) (q (q (q (q (w 0x1a940be8599099e 0x1f5a075c0eb01be 0xe6422780e3118a 0x1f342cf858f0a86) (w 0x3ac06f86a502fa 0xdc42d983c681d7 0x12e43e2877507ce 0xcac1e142b9896e)) (q (w 0x108415c80ea8b1f 0x1f4a075c6a501be 0x5f407585dd0d3e 0x37c20e87c70d4a) (w 0xae60e0828081d7 0xd0c10285070336 0x1a7e062818b05c2 0x113c21e85ab11b9))) (q (q (w 0x1f3406f8a310732 0x3ac0be84d90a86 0x3141a1818a81bf 0x654297857c81d7) (w 0x38c0bec9af042e 0x1a960828a9c8b57 0x1b2606f84db0b2d 0x10543e68329086e)) (q (w 0x62a367c7cd0652 0x1aaa368c00d0012 0x1ef40dd8a9301ae 0xd941e287c48dbb) (w 0x504235806106c2 0x1efc35586e5821e 0x17ec35786dd04f6 0xf22355c25f116a)))) (q (q (q (w 0x1f1436ec7750b66 0x1ccc35584b70972 0x31421e8451099a 0x37c3e884db0b32) (w 0x1f5c364840b0f8e 0x1b261b284648d57 0x15ea355c44f0d55 0x113c3eb46eb874a)) (q (w 0x1aae35586ed8bb6 0xc94379c7cd0da5 0x1c1606f86cf09b6 0xf9c46284b70f89) (w 0x144c468470f87f2 0x113c38247738a22 0x16f425c88be8e0b 0xc0c18381bb0eea))) (q (q (w 0x1f1c355859f0fae 0x1b9418587748f5f 0x17ec2de81bb087a 0x29f445a86df12d2) (w 0x6ee3eb840b117a 0x1f14210843d0db9 0x1efc0dd84b70972 0x1b3c3eb870f0f5e)) (q (w 0x167c06f87d10f8e 0x6ee22786ab0e0a 0x1902355c5db0fad 0x1bb40dd46dd8be2) (w 0x136c22786f28377 0xddc23c46e5864a 0x1c1607e82da8de7 0x6ec06f841d0dc9))))))))) (q (q (q (q (q (q (q (q (w 0x17743e940df8d9e 0x193c15641bb87f2 0x1b9621888e48d9f 0x1c3e2cc84330b39) (w 0xee43d7c96f0281 0x1ede0a087748f67 0xf0c1c4c04f0711 0x1f3451247bb8792)) (q (w 0x15f410b89ae917f 0x281c52a48e58aea 0x23d63e887d314a2 0x296a4a7c16d0f81) (w 0x102c358496f8912 0x22de45b8a5a8d63 0x15f24dbc4cf14a1 0x29e20d8c51d0362))) (q (q (w 0xbec3de87bf01ae 0x1ccc3e0891d05fa 0x102c2cd49cb88a2 0xf5c3d783b4939f) (w 0x276c16e47af80d6 0x284e28e8a5c93af 0x1f1c24d839911bd 0x15ea50bc8bf1396)) (q (w 0x1f143d787d30626 0x3ec1b0836f073a 0x1dd420e89ab08e6 0x126c0ba81610e22) (w 0x11141a1897e8f5f 0x1f020a2c1450236 0x22fc4e587c70f5e 0x102c23b47af942e)))) (q (q (q (w 0x285e1cc84729397 0x16cc07284210889 0x1dd41f3833d0792 0x1f1c25b84b90f8a) (w 0x28c61a18444944b 0xddc1b7814512e9 0x126c20e89ab08e6 0x37c45f87af144a)) (q (w 0xca422c86aa828b 0x512355c1450f9a 0x6c43e947af8bba 0x37c2ed87d70f5e) (w 0x37e0a286ab0376 0x119a0a2c0cf14dd 0x6c62e986a50b06 0x15240ddc2150ac1))) (q (q (w 0x1852355c5430b07 0x2664528461580d6 0x1ebe2d084d10b6a 0x25fa4ccc32b13c9) (w 0x28962388a3f152e 0x1d543ba80fd0d1d 0x5d40b681610e22 0x29262ec86170f82)) (q (w 0x154e2aa855311a1 0x1aaa352c5fd0d49 0x4140d848d186f6 0xac22241b18912) (w 0x295e3388332949f 0x1462232c36108c9 0x234c2dc851983aa 0x29962a685ce94bf))))) (q (q (q (q (w 0x29a619c851f0a01 0x1042536c3390a01 0x96c3e044118d0a 0x2a1612d857c9507) (w 0x150a548c4d90da5 0x58c3994a9989b2 0x24e44518a5e953b 0x16f235cc61b0d72)) (q (w 0x1f0228cc5b90a32 0xf4c46447c182d2 0x161c05b840e94bf 0xdd42a14a9f8b12) (w 0x45c4bf4aa18aae 0x2a9e2398479083e 0x1d541ea87c10e21 0xfc1b647c18926))) (q (q (w 0x13cc26883b70766 0x19dc34187c1153e 0x16e4288862912b2 0x1b6c3e187cb0b42) (w 0x22d433f89391146 0x2a72279c48b091e 0x4fc03885f301a2 0x1f2c1e8866f0282)) (q (w 0x122c24787930f86 0x131400984930eaa 0x1dd44bf89330e22 0x3ec0898053022a) (w 0x11f420e847308ee 0x1ae2314c4930eaa 0x1f2c1e883d309e6 0x1684245848f0f86)))) (q (q (q (w 0x1f5c31487d5098a 0x176430b8a770f8e 0x1312279c8b5123e 0x3b451846b987a6) (w 0x29de20f897e8f83 0x231a54ec5f50d79 0x45c25744f389e6 0x1a6634c85d29553)) (q (w 0x29924f1c26913c5 0xd542814a658b42 0xa742774aab8a0e 0x2ab624984c0853b) (w 0x1bea02fc16900bd 0x2abe26c8a990736 0x1f22492c925027d 0x2392279c4f31492))) (q (q (w 0x13cc3df4a4986b6 0x166c07d894889e7 0x230c27947bf88ee 0xc7c28f88e489e7) (w 0x252626985869187 0x2ac6250849f0651 0x150c2a483a50375 0x2ace22983288377)) (q (w 0x14da55aca5f0fa5 0x10f423a4ab78b8e 0x140401881c29573 0xc453b4abb8a06) (w 0x15d253bc5010a06 0xe0453b853f1236 0x14743e6847708f2 0x11cc1ba832894ef)))))) (q (q (q (q (q (w 0x14041a9843d0892 0x14fc5418576957b 0x155c1fe85749507 0x11cc2178ab2957f) (w 0x24cc3888abf1506 0x147453b8abd01f6 0x1c463e484f30f9a 0x1c44499c6b90fa5)) (q (w 0x1c4645a891f0f92 0xca253bc5570a85 0x11241944a838a4e 0x1f345508ab388a6) (w 0x247c388893309ba 0x1a2c3e484f3116a 0x144102468b8f8e 0x156e2a185490ab6))) (q (q (w 0x29b2388c5230a01 0x116c19449338a46 0xe84446445b88be 0x223648f84c088bf) (w 0x1f24536c47d118d 0x45423b468b8d16 0xddc4bf841f157b 0x231c2498755154e)) (q (w 0x135c28e85010686 0x13cc3e68ab309e6 0x9942c44ab5956a 0x18b42fa81f30b4e) (w 0x173a316c7930f96 0x18b4337848b0b4a 0x15ac2b782090a1e 0xd9c1b18a6b0a72)))) (q (q (q (w 0x1f4c47a83d30a9a 0x1b2c26887c30f96 0x24e436d88bd0dde 0xd8e3e88a7d141e) (w 0x7141d68ab7153d 0x256435d86830c5b 0xf441e7848b0cc6 0x1a5c26884c5118e)) (q (w 0x24e436d8a35117a 0xd8c2b18a7d141e 0x1f0c3e58ab50f9e 0x1f1c3ea84f30b6e) (w 0x29b434587d10f92 0x187c0f943638f92 0x1b6c2c341f38bde 0x113c27946839272))) (q (q (w 0x142427d436386c6 0x1e4e108825c8d17 0x22fe1908325117d 0xd8e3e4869506c5) (w 0xd8a55ac6950f91 0x15ea1b1c4f3089e 0x108c2ce4ab7879a 0x2b0606b813e957f)) (q (w 0x2b0e1d2839d08e5 0xca2562c0cf0889 0x18a44634ac78742 0x22f445a86970bf6) (w 0xd8c55a87c70f92 0x133c46a84f68c53 0xd8c22e80de956b 0x163a1b1c4f30c52))))) (q (q (q (q (w 0xbd40d8445d86c2 0x13ce2ab83288363 0x28522c7c33d0a01 0x10bc46d4629808a) (w 0x1842d987b6942b 0x2b2610a82048f6f 0x19d64ac867506d5 0x10ce21c843311b5)) (q (w 0x11e2565c0fb0f6d 0x98c2c44acd9562 0x1341e34acf8b4e 0x2b4e1bf854915a3) (w 0xf0a50ac4351429 0xdc453b4ad5866e 0x11e420f8aca94ef 0x2892565c37b11b6))) (q (q (w 0xdec46d84790186 0x104c0738a62944b 0xa4194897f0386 0xf241ad836f06fa) (w 0x76c19e87cd126e 0x2b661dd847295af 0x19c234dc69b0981 0x6a427c461b8c36)) (q (w 0xa942dd4adb8a26 0x2b761b083c6854b 0x28b256fc0290385 0x1841e34ae18736) (w 0x2b961bf83c695c7 0x2b9e20a85ad0b2d 0x15d244fc371113d 0x147449b8ae9873a)))) (q (q (q (w 0xdc41e14aeb87d2 0x27361f489cc95db 0xca41f7852711c9 0x28a61f78a2895df) (w 0xcf449b83890791 0x5f61ce817c8713 0x38a574cae911c9 0x1484525417d82fa)) (q (w 0x9be31f826e9497 0x141c284869d15ad 0x18a231fc33d0b1e 0x283c4c9853914d6) (w 0x134453e8a5511ea 0x15341b187c30f96 0x163a314c7d10fa6 0x1424472469d8a3a))) (q (q (w 0xcac1b784f711eb 0x11d2578c3c9078e 0x1b8a579c4450782 0x2b2a371c5b9079a) (w 0xcfc35183cb0c2e 0xdec1e68aa7098a 0x124c3aa847d144a 0x1f2437c84830f8e)) (q (w 0x1f3a553c3630f8a 0x135c314854d0c7e 0xd8c3e28aa70fa2 0x120c3e3848f0916) (w 0x1f4c3ea87c90df2 0xd061a083ca8c53 0xfa41f784130651 0x11f43e68a2511b6))))))) (q (q (q (q (q (q (w 0x1f2437c84830f8e 0x1b8a31fc3630f8a 0x14243eb8ad70b42 0xcf42c7869d0a0e) (w 0xdbc2098aee8d3b 0x50407d847908ee 0x1b9a371caf100c2 0x16842dc8a9f069a)) (q (w 0x13141e686e30fae 0x1b7c2fd89bb146a 0x22d453e89390d2e 0x1a743e784d1117a) (w 0x11f43e187cb0f9a 0x120c3e3848f0916 0x1f143e887c90df2 0x18a431f84d706c6))) (q (q (w 0x7c429e463f8faa 0x16cc1f7896c8d3b 0x18a4209841f0652 0x11e41b784770f9a) (w 0x1d5431f87750226 0xd8c3e2847d0926 0x1f2437c84830f8e 0x25fc0a285f88b67)) (q (w 0x3ec08981150eea 0x11f420e897708ee 0xd8c3e284930eaa 0x1be424187c70b66) (w 0x70453d41458f92 0x18a62118abc8b67 0x298a31fc42f0849 0x2372371c0c30176)))) (q (q (q (w 0x16e2373c50106b6 0xcdc38846f98dbe 0x50408d87748e23 0x1ede03080fb0f6e) (w 0xca23e5c1d70385 0x22e43db47cf8746 0x1f462d088c48f6f 0x135a3e9c94f0289)) (q (w 0xc7c46e83c306e2 0x1f5c07187d09173 0x22fc093844f067a 0x1f341b187c5028a) (w 0x231419e88b88fa3 0x1f140a288bf024e 0x22e63eb87cd06c6 0x294533814b14c5))) (q (q (w 0x11942bd85070816 0xdc41ce817d09ae 0x1bf2052c3c90786 0x22e405287d10a96) (w 0x11344d887d70b42 0x51445f8127089e 0x16043e683630f8a 0x1f4c3aa87c70912)) (q (w 0x52e49482dc814b 0xf1c21e87b708e9 0x26c424d836f0786 0x1f140a288bf024e) (w 0x29605287cd06c6 0x2943ea844d01bd 0x35c52340a5828a 0xd8e32782ae828b))))) (q (q (q (q (w 0x292232c5df0149 0x29623287c90dda 0x1196194842f1489 0x13e22cac4370b29) (w 0x41423346ed899e 0x1ede26c88dc8eab 0x1f16277819b0ac1 0x17523e4c4d90a91)) (q (w 0x10bc47147cd85ea 0x154a3e8c5f9067e 0x17ca28bc5150a2e 0x17c22a9c1070216) (w 0xca23e9c109021a 0x1e623eac4a50946 0x1f5e3f3800f001a 0x8ce01482330f95))) (q (q (w 0x165a3e5c0090fad 0x22e621b87d7885e 0x2341e548bf89b2 0x24a61d18546918b) (w 0x11ca4a7caa10375 0x2ada4bfc4790186 0x1f9c3e54a258a96 0x16fc46584fa8f97)) (q (w 0x2a6426c85829197 0x291e1ad83288b07 0x299e3cc88ff157d 0x2a9e13b85af0b31) (w 0x8a2358c6b114a1 0x12e40a04ab7848e 0x92c2bd4abd81fe 0x151c0cd885b040a)))) (q (q (q (w 0x136c2cf84ef119a 0x217c2ce859b099e 0x21742d089e29597 0x11f452182f51596) (w 0xdbc561885f12fe 0x175c455844b08ae 0x30407d800b1312 0x111419586e31302)) (q (w 0x1d8c20f80bb13de 0x23e409087fb022a 0x17ec571813a93c7 0x4ee4f782db0cba) (w 0x151c2e981e313ad 0x166c4ebc4db0b3e 0x4ec134885d0b3a 0x25fc23e8a4305ea))) (q (q (w 0x26242eb836f1586 0x107c37180c101f6 0x4543b1878313de 0x4ee47c81210ff6) (w 0x261c50582ff1401 0x25fc502859b06c2 0xca421a8a15086e 0x278c4f980d70276)) (q (w 0x3ec4c48783005e 0x1b8c4c080c10242 0x107c05d8445066a 0x4ee4fa89ef11f2) (w 0xcac50681ad1239 0x49401780bb088a 0x27bc1be84b50256 0x281426888f908e2)))))) (q (q (q (q (q (w 0x4ae13482d113e2 0x17e406789b90c8d 0x4ac3a881150f5a 0xb0c238837d04d2) (w 0x22ac4f98ab30f22 0x262447c89ef06de 0x27c450284d1096a 0x124c4d684c68257)) (q (w 0x17e401387911372 0x280c3a887ad067e 0xdf409587790232 0x27cc559847108de) (w 0x23e44f7836f1156 0x1b3a095c4b51312 0x1bfc2fc86e9019e 0x97c060859f0f5a))) (q (q (w 0x4ac3c7859d0b2e 0xdf44f884f109b6 0x2acc3c882c308e2 0x27bc1b788ab13e6) (w 0x4ae25a898911f2 0x10dc2df85e90b35 0x141447184d70a12 0x1eb451580270a0e)) (q (w 0x298c371833d019e 0x27cc161812b0f12 0x11c455988ab0f22 0x175c4f8836f06fa) (w 0x12d447c89ef1312 0x1e340f189ea8257 0x14241f483a30a8e 0x1c2c500832909ae)))) (q (q (q (w 0x104c1ab85070a0a 0xa40428093083a 0x18402587ad1536 0x1b8c49b833d0796) (w 0x12d447c89ef1312 0x150c1ab87ce88df 0xc0c4fa44c79276 0x23f411581ad0bd3)) (q (w 0xfa43c682470c8f 0x24c194870b1402 0xf2c1ab8061010a 0x131c5028981152e) (w 0x104c237841d09ba 0x23e425a833f0bf2 0x288a367c98913de 0x131c50285d70daa))) (q (q (w 0x1e3426e8953048e 0x28041f4846f0d9e 0x24c19484790e16 0xf341ab8a43010a) (w 0x10742098a970796 0x27bc4c4833f0bf2 0x2b62367c78311f2 0x27724f1c4451486)) (q (w 0x27762cd85d504be 0x23e419484130e01 0x3b44fa49eb9312 0x282e05d812b0f5a) (w 0x27ac1be8a4308ee 0x104c3c189ef13c6 0xfc447c89890652 0x1eb21f8c9ef07d6))))) (q (q (q (q (w 0x283623a89eb8176 0x1e4426889b91199 0x23e438083289597 0x11cc47c47019312) (w 0x199617a866495af 0xcfc2fc80270789 0x16744c3866495b3 0x23e409080c10ef2)) (q (w 0x2872571c53301f6 0x1de417a899f13b6 0x136c57187ad0246 0x23e42eb85330a9a) (w 0x1a824edc0fb1302 0x166c17a82dd0b3e 0x62409080c10ef2 0x151c51f84dd03c6))) (q (q (w 0x3ec4ed8a050376 0x2ac41d2875108f6 0x22845008ad708fa 0x23e44c485d70e02) (w 0xfc456c878d126e 0x27ac23d46a193de 0xcd422283c500fe 0x23e44f78ad90d42)) (q (w 0x1fc1e346a187e2 0xf12380c3f113de 0x23e24edc33f010a 0x14242bc49eb88f6) (w 0x261c11484f7047a 0x196c2ce893d11aa 0x14cc0f6899f09b6 0x1bbc4ea45799302)))) (q (q (q (w 0x166c16e859f0caa 0x19562a384dd03c6 0xe942bc8a050ab6 0xbd423984350652) (w 0x30408a87790ea2 0x28044f580fb0242 0xcac19a80610112 0x107c35083c3078e)) (q (w 0x24dc3c188f91312 0x1eb232dc3f113de 0x27bc4ed865b0e02 0x2141e4465b87e2) (w 0xbf40bc46a1867e 0x1e0c08a812b13ea 0xf2419a83290896 0x1a843d6898906de))) (q (q (w 0x23e432d837d07e2 0xdbc4fc412b93de 0xf2419a812b0e03 0xfc435087ad083e) (w 0x23e44f7865b06fa 0x65c277412b9312 0x141426b81c30b36 0x1b7c37f49d58a02)) (q (w 0x1e3c4a289b913b7 0x136c0d6859d055e 0xc841ad89d51302 0x28044f887830e02) (w 0x2f405d80cf0112 0x27cc55987910586 0x27d44c4836f1156 0x4ac1e0844501ce)))))))) (q (q (q (q (q (q (q (w 0xfc435087ad083e 0x27bc47c865b06fa 0x39c07687ac8257 0xdf450584448783) (w 0x28021f8c9ef11f2 0x2b2c3c7465b8612 0x107c060859d1566 0x1b0c51a84f88e03)) (q (w 0x266e1f2899a93ab 0x2acc505ca4902f9 0x29264f783c31312 0x23e44f78a9b1419) (w 0x28341f88476941b 0x266c3c68a491486 0x23e41e089f50586 0x2814095870b0f06))) (q (q (w 0x2acc3c8844509e2 0x266e4c488ab13e6 0xf2c521804b08e9 0x2aa2524c37d0786) (w 0xdf4239847b086a 0x266e47c89ef1336 0x2924506ca431419 0x11144cd836f0786)) (q (w 0x266e47c89ef1312 0x1a4e1f286931439 0x1a4c3c682350af5 0x175c090877905ea) (w 0x1d44521847d140a 0x27bc4cd83351562 0x1c2c3c1898911f2 0x25c1d2847b0256)))) (q (q (q (w 0x290c21a83c70652 0x4ac47c898915ae 0x266c19f87ad066a 0x290c51f423593de) (w 0x8d44f7898913d6 0x23e44f7823512ee 0xcd41b78a2c846b 0x266c47c82351312)) (q (w 0x2acc0be49eb93de 0x27ac23b87010f1a 0xcac27884db140a 0x262419a836f0776) (w 0x23e411a837d0f5a 0x8d64f7899b067e 0x15aa1ddc2690b11 0x26e428585871352))) (q (q (w 0x1eb2380c5d70f22 0x191a4cdc08d0126 0x8f427b86b512a6 0x280452e857b0a12) (w 0x11e4030808d074a 0xca41b98a3f078e 0xcfc19a87ad1216 0x281427889890656)) (q (w 0x10744c38413083e 0x191e4f788f9046a 0xf0c1b78aef1415 0x27344f788f91312) (w 0x13c44f789890c8e 0x191e47c82350826 0x1a4a485c0270d9d 0x1de43a882f50926))))) (q (q (q (q (w 0x1b3c3d68123022e 0xdbc1d08479087e 0x27bc4c485d71566 0x107c095870b0f06) (w 0xf0a349c78d11f2 0x2acc47c89ef06de 0xf9438089890d26 0x15343c1812b0e16)) (q (w 0x261c323878d140a 0x102c47c841d0f1e 0x8d611a843d046a 0x1eb419483a315a5) (w 0x150c4c4833f066a 0xca2323c9f113de 0x24ec1d189971452 0x150c2a482150c8e))) (q (q (w 0x107c20e841309ba 0x27c447c89ef1312 0x236c521893a8c8f 0x152c17a89dc8d27) (w 0x15242a3877909ba 0x1eb421980510246 0x278c1d080bb0652 0x3ec23e8a9b0bae)) (q (w 0x2ac43a889f108f6 0x27bc46d8693066a 0x150a367c98911f2 0xbd41948ac30caa) (w 0x4840608779086a 0x1d443678a3f0f5a 0x3ec34983351562 0x191c46d8a9b08f6)))) (q (q (q (w 0x27bc4c4823513e2 0x8d6278878311f2 0xda414786190ced 0x18662a5856e851f) (w 0x1b9a32ac2fb005d 0x135c559832914d2 0xcf44c489f106de 0x10744f782350f12)) (q (w 0x1862367c8f90826 0x135c31785470d96 0x1e342c782470456 0x1ba416183628c33) (w 0x33c1e085b913ea 0x298c3c889b913e6 0x68c3678ab31156 0x135c28085070a12))) (q (q (w 0xcf44c485d70f1e 0xdbc4f882350f12 0xd8e4f788f906fa 0x166c4a2859f13b5) (w 0x1eb40d180bd055e 0xb0c1ad80270a0a 0x10d44fa832911c6 0x33c1e0879113e6)) (q (w 0xfc455988ab08ee 0xdf41b1841d14c6 0x1e0c47c898906de 0x27bc11a8789067a) (w 0x1eb420f847486c7 0x23e44c480291486 0x27bc19e83cb126e 0x8d43c4836308de)))))) (q (q (q (q (q (w 0x107c3d643f18f06 0x141c26b86931216 0xcf41e5898907e2 0x1e242378a2f13de) (w 0x23e41b18783046a 0xe9455884ae87e3 0x1a4c2a384790826 0x262450f850709ae)) (q (w 0x1e0c2378a2f126e 0xf2c1f8804d11f2 0x8d43c4833d06c6 0xd6430c46cf93de) (w 0x11e41d083291452 0xf2c0308937079a 0x26242eb8a2f067a 0x1e0c237812b0e16))) (q (q (w 0x234500804d11f2 0xcf41b183cb07e2 0x68c4f782350f12 0x104c524404d8d9e) (w 0x1e2419e83f1009a 0x23e44f78989046a 0x14240d189c6809b 0x286a095c5010a0e)) (q (w 0x28ac4a285050dbe 0x97c05e818b055a 0xb0c09584d70b36 0x10dc22489f310be) (w 0x33c34985d70896 0xcf452483c113ea 0x262447c804d096a 0x251a095c9ef14c6)))) (q (q (q (w 0x141416185bd0346 0xca4559835b10be 0x28bc2cd836f0b3e 0xf044fa80cf0bae) (w 0x3744f980bd0dc6 0x4ac47180270f5a 0x13425a833d1492 0x27bc531898911f2)) (q (w 0xdbc5068936846b 0x135c280835b0652 0x1a4c524812b046a 0x27bc4c4833d14c6) (w 0x28341e1412b91f2 0x27bc47c8a49088a 0xc143fd42359312 0xab40d682691402))) (q (q (w 0x33c0958981055e 0x27d4559885f0586 0x27cc2228a490782 0x27bc11a836f1156) (w 0x13425a898911f2 0xd8c2eb85fe86c7 0x27d4559885f0586 0x27cc2228a490782)) (q (w 0x217411a836f1156 0x27bc47c804d096a 0x9c0c542359312 0x22e42ce88e3017a) (w 0x111426d8a49046a 0x23e44f789890d26 0xbd44eb42358256 0x3043fd859d0b36))))) (q (q (q (q (w 0x28fc3b187ad0242 0x3ec23e83a11562 0xdbc4d58ac308e6 0x13425a89890bae) (w 0x8d419a833f0256 0x23e21b1c8f913de 0xcd41b18329142a 0xf064c489ef046a)) (q (w 0xca41e084db1171 0xcd4095898906c6 0xba1b1c9ef046a 0x11dc09d83c185fa) (w 0x13425a88f9086a 0x27bc11a833f0f5a 0x174c17a876287e3 0x1d8a237c47d093e))) (q (q (w 0x3ec07e8475093e 0x99428989fc8bff 0xb6c27b8a9f03d2 0x17f444a86d705ba) (w 0x1d8c37b86ef05ea 0x118c2eb849f08de 0x12d43d5885311f2 0x25dc2d08427009a)) (q (w 0x1fec2ff844910be 0x261c1f8837d113a 0x4ac4c088f9140a 0x21744f782350656) (w 0x285402684b506c6 0x236a1f8c9ef11f2 0x196a213c36f129e 0x109c502832b0af2)))) (q (q (q (w 0x2b0c095836309ba 0x184558876301f6 0x1fec09d80c1078e 0xe8451f87ad0242) (w 0xdbc23d833f08e6 0x8d419a83f10652 0x27bc02684b51312 0x199432d446f91f2)) (q (w 0x1fec237885b0a9a 0x1d8c3d681210276 0x3ec1d08ab1147e 0x281419f847b08e6) (w 0xca41b78427130e 0x262411a833507e2 0x23e426e804d096a 0x4ac4c0836313de))) (q (q (w 0x16d44de85868257 0x7bc0f3828e8277 0x29442c68587034e 0x1afc36b822b0452) (w 0x288c36a86cb12a6 0x13742638a05130e 0x118c1d585d709e2 0x217420587ab10a6)) (q (w 0xe341e68061083a 0x11c41e183570652 0x24c04288871402 0x238c20f804b0f5a) (w 0x10f44c488f90826 0x13425a89ef0256 0x78c4a98228834f 0x135c2b885470daa))))))) (q (q (q (q (w 0x215c28285070a12 0xe8c5008887034e 0xca40498029010a 0x12c1e683570f5a) (w 0x11c447183c300c2 0x12d44f789890bae 0x104c20e841f009a 0x69e095843d11f2)) (q (w 0x8d647c89f108f1 0x175c0a6c14d0455 0x2802147c21d110e 0xfac1e6828f011a) (w 0x2acc3d6836f0786 0x1b9c28481a30052 0x238c03085010a0e 0x13425a89ef1312))) (q (q (w 0x10f447c8413083e 0x238a147c5630256 0x107c4f789891336 0x4ac21e88f90826) (w 0x23e431089ee86c7 0x238423c43f1834e 0x23e409584131312 0xfd42f44427834e)) (q (w 0x2acc0f6885f0ff6 0xf0c1b0836f0c62 0x10f44f78989084e 0x26044c38a051402) (w 0x4ac20e84d7051e 0x221c0d3823511f2 0xfd602684b506c6 0x18c40f686550ff5)))) (q (q (q (w 0xfd41e683c306c2 0xfc43d68085110e 0x280421e841f13de 0x26044c38a0506c6) (w 0x13425a84d7051e 0x8d447c812b083a 0x27521b1c061034e 0x153401985370346)) (q (w 0x2acc3d6835d1132 0xd841b7837d0652 0x26044c3836308f2 0x8d450284d7051e) (w 0x12d44f78989034e 0x104c20e841f009a 0x4ac21f843d11f2 0x8d63608536834f))) (q (q (w 0x1b0c36d85a10b0d 0x2acc42f885d0816 0xca45348981130e 0x262420989ef06de) (w 0x12d426b81a710b6 0x23e4095841d009a 0x26044c3823513e2 0x135c1948a6906b6)) (w 0x27c41b788e1140a 0x69c42d841d06c2 0x27bc4c488f90826 0x8d6095804d096a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,127242025229758921382625287),(23,1572959),(38,123155906289694),(47,7527140871369311494282),(74,12886204462),(82,11677712430),(95,31435871654542306642804758),(111,1094498417932353582),(113,74962293209726508034818248),(117,1040447525755445386),(147,1026944424327389391),(148,316946806196318497931247566862),(149,123159396466783),(157,36574286205943719618429010),(162,28411823044005510452027406),(163,1085491219147604166),(165,1562782060006162458),(166,316946806048744545341571121166),(167,1053968769527734371),(187,105563585749051),(190,614091105900292577526392905928),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,95117554827398),(201,99515601338502),(208,194621209362531),(211,1008927273414172767),(216,7708172398800219968447085843800093),(217,10847144907794660253702),(218,10847144912192706764806),(221,1080993118353596618),(225,819750800968704134),(226,7302553858654636807934968194465862),(227,1035927981128999046),(228,4722911481651979026482),(249,2028384577127457100133599765872650),(250,10994736874783114616842),(251,10994736881380184383498),(258,837765199746654346),(281,100067437764751),(282,1008927276434440287),(311,14757656497436332810258),(312,11289920813158069854226),(313,11289920815357093109778),(320,837769598330101906),(321,1089973376620331187),(322,1089971177462849682),(323,1089973376620322962),(331,126034796609696959604080660),(332,837771247731761298),(334,136355885252797),(338,930969599633468175430514532391),(346,1121528814205984976),(348,69822329082286605218234503),(354,576527279736995896),(371,11584965138294637936671),(398,14794739153262386675778),(408,1468216364308684806),(409,1468229558448218118),(416,1040445326933213319),(436,12175256455500821782538),(437,12175328513094859710474),(438,12175328519691929477130),(452,8634116677870720508108),(453,2028448957264014187361744988487686),(477,13651113095330338922551),(480,1499231),(502,16616688732438838669006218255830958086),(519,1522266157712302098),(520,1801502528748806162),(523,125359426871515),(537,1103511116020621519),(557,136904500150425),(558,114363101438023),(559,125359158362321),(562,70730573153665746646696136),(587,2028478672963555933725056765018140),(588,8670983144970466771151),(596,123160135155868),(597,53332421509151),(607,1058466873409683661),(617,194620672491619),(618,194621209395299),(619,16242262243),(621,15705358563),(622,16242229475),(623,4169401060405050687502),(631,136355885252788),(633,8892398125847609508040),(651,2454451369437833468400015279292450),(652,931039717589282765553613455432),(653,13282196226605859799080),(662,1080992019110232232),(663,1117020816129196200),(664,1117024664621220008),(681,123615100291544634567647238),(685,71032730754029767500349595),(687,1067481769849888940),(688,131957301805228),(705,8966198612941531087050),(711,127558852821199),(714,16443654324),(725,614091105900292577526392914120),(729,1040455772629557383),(730,1693419988130340967),(748,28992077918),(755,14351864145614343323654),(757,14499438098204019736582),(758,14647012050793696149510),(759,14315123789751604543522),(760,14942159955973048975366),(761,15089733908562725388294),(762,15089887040847405711394),(763,3449143),(764,115462613680263),(765,3514655),(766,3547451),(768,14499591230488700059682),(770,3514641),(771,3449113),(772,3547417),(774,3383583),(778,4722789864667407925265),(779,3547423),(781,12064621030353373036610),(782,3187043),(783,3186987),(787,3350823),(788,1094495670428213395),(790,1247046469598402444110914919839952431605977935049799202810015844524104),(791,3383599),(794,20335034462),(796,1085492869623087313),(798,282280554095039643588122443794),(799,133055538421906),(801,3318099),(802,4722875449008146071632),(803,8671005665717248049247),(804,1400645325454360590),(807,3547447),(810,1531999),(811,4722789854223926706202),(812,3039547),(815,10551974489564368805902),(816,711649014735487006),(817,14942313105852063088706),(819,1035908187906162790),(820,1080944184179867760),(821,1116972981198831736),(822,1053922586415644778),(823,15052993570294320398402),(826,2150183031385254387290908018622474),(829,3383631),(830,22482518110),(831,3514703),(833,4722888963654916227154),(835,3394610777814538117142),(837,1612416766616059942),(838,2842911),(839,10551960991959626235921),(842,794715),(844,4722888953759043125308),(845,1697927434773184604),(846,13355924648406880313355),(847,69823804961424090900816010),(848,114363102011527),(850,1950108670390321181),(853,1080993118353457354),(855,3514715),(856,109416789780668749611425866),(860,12987084350772745060431),(863,3383659),(866,1085497267669557424),(868,38689574254288856049926223),(872,8412526043962317013138),(873,9150679560628882538706),(875,3383667),(876,3039535),(877,3449203),(878,11326598117525976858630),(881,127007485812883),(882,133605831188693),(883,9150666051479402201286),(885,1085489020191482032),(886,1612413468148555814),(888,25569525854),(889,990912328303329419),(892,1855553423341944936),(893,8707921672962785788108),(894,576524531226361948),(895,13872496542762679066649),(897,16174882992),(898,11584825526706189361181),(903,133605831123122),(904,1121523315976560841),(938,104575551798932480008347677),(953,20106703344301110340738612848971055138),(969,7084346957107501006992),(970,1288079525166702614),(972,819735405792378934),(974,837749804301860922),(976,1558298803491651610),(978,927821796849270862),(980,981864992377716826),(982,8264852994036614611039),(983,4464630041924447559754),(985,28412671679812289127727118),(987,614091710584585833374241325254),(989,8634058125577939419334),(991,777500098112323837167787278395),(992,127007687368839),(994,9150688574425945243852),(996,1094503917571096746),(997,819754099772031030),(998,14020102016151365050397),(999,1067478470241165512),(1000,1026934524561440903),(1001,122407096840658888262115334),(1002,1026944424931295389),(1003,134156727894229),(1091,8264925050529462878257),(1092,864786795631353905),(1093,12322934001327489499206),(1094,1932114615396450396),(1095,113813011112078),(1096,1612398074985767010),(1097,11142049619144025038865),(1098,3383655),(1099,62871780463815627174445190),(1101,1585329197751713809),(1102,986403780672577675),(1103,1058459725644046478),(1104,932357836364963985),(1105,3449209),(1106,316949224343254284145827569744),(1107,8264979067335235330075),(1108,1094503917638443206),(1109,15302492313),(1110,13577348635934796931113),(1111,8486484160886587252763),(1112,2892063),(1113,1589822347588845582),(1114,28723642462),(1115,316944992291134308760793899037),(1116,16309305557),(1117,576512431430483982),(1118,27717009502),(1119,133606435250389),(1120,3088695),(1121,1085496168560591049),(1122,932356186829086859),(1123,70375254507612),(1124,70375254507600),(1125,38690090808164962095530022),(1126,4464634545523806453830),(1127,8855148803293056737310),(1128,8855495625552529318092),(1129,576527280542302264),(1130,3481959),(1131,1914086473058533414),(1132,4722911482203815600222),(1133,1058466873409683663),(1134,74962256293719262832951494),(1135,133605428519114),(1136,125358554357963),(1137,1026937277166174350),(1138,1085496168627699916),(1139,1026937277300465809),(1140,8412670174545636294795),(1141,4722789871266356781070),(1142,11142297321521979711530),(1143,66196326350660617758793871),(1144,2482463),(1145,114363101986887),(1146,1085496167017054313),(1147,10551960998558575091726),(1148,123159933337695),(1149,11142315338119512449038),(1150,747772005199160331514836926478),(1151,1094477525801844870),(1152,1711434386102509621),(1153,262466865186225991416331452422),(1154,38690090848699559979712560),(1155,4464621031426389114928),(1156,8892357580805304344776),(1158,1364642366220353550),(1159,2170465435547780508135207559380998),(1160,10537345120),(1161,28411527860064937010446350),(1162,123705528360988),(1163,1085497268139466959),(1164,123705258901528),(1165,125358487249099),(1166,12952387614),(1167,3514721),(1168,3481935),(1169,2744623),(1170,316941969976585266137321914390),(1171,4722803376019267469382),(1172,1058460825156141226),(1173,3416379),(1174,2580767),(1175,105562915291270),(1176,1008886590141939808),(1177,136904701657289),(1178,8412728729038447321295),(1179,127007553347786),(1180,28186771550),(1181,1058466322915647686),(1182,3481903),(1183,14094508182),(1184,6715398548333900587023),(1185,1058469622188753101),(1188,111838699131638170830815314),(1189,1292563883072208918),(1190,1292563883072307222),(1192,4722789847626051534862),(1193,3547439),(1194,3416445),(1195,11548112178695171801122),(1196,14315123807345938333762),(1197,16309330098),(1198,576514084926357584),(1199,12886204470),(1200,1062978718233223343),(1201,4722875442960161013839),(1202,1094504467595583658),(1203,2892111),(1204,3416411),(1205,16644571265),(1206,114363102470286),(1207,104576031423285595509874717),(1208,16644833409),(1209,1117015863494451230),(1210,927837191353917486),(1211,990912328639307915),(1212,1117012564959494239),(1213,13208413754460270542886),(1214,1117005967889727583),(1215,120960977551507),(1216,1035951070201561183),(1217,8633787858466026315806),(1218,8929278060856559296542),(1219,73148646171804746002489439),(1220,125909115060319),(1221,16309330130),(1222,596757225119620152176533700742),(1223,74962293209726508034556072),(1224,8486340030308973068315),(1225,3481969),(1226,1008926173768187997),(1227,131957301846188),(1228,1058466322848006215),(1230,1040445877024571527),(1231,11585037195888474431514),(1232,316946806196426584322304425998),(1233,132506721845357),(1234,1026944424931451080),(1235,8486484158686758821927),(1237,120410617782426),(1238,113812742193233),(1239,130307833036972),(1240,15302664396),(1241,104575551798932479471476767),(1242,2028404384168011861222355525255174),(1243,1630427867262050378),(1244,1116979576859156510),(1245,3416435),(1247,8707872123468460720224),(1248,11142315338119445266446),(1249,8264825958692135837751),(1250,1666398390298755122),(1252,9150422825756194070571),(1253,120960977158227),(1254,1085492868750647503),(1255,134156727500883),(1256,11585073224686030372890),(1257,14020102023299734405180),(1260,13208332681418425950255),(1263,576527280475193400),(1264,129207784136843),(1266,1058466322848465038),(1267,129207784038539),(1268,111225898279992692725637137),(1270,13872496541113814605880),(1271,123159128031327),(1274,1008906382693097526),(1275,13651108582383788974135),(1276,8412701701392362438810),(1277,120410080764051),(1279,136904500322508),(1280,1008901984646586414),(1281,990912328639144083),(1283,3481963),(1284,53332421525578),(1287,3416427),(1288,1950091627960090666),(1289,75264524655623515829674192),(1290,129207314849999),(1291,990912328639324365),(1292,1058466323049865370),(1296,1116998264529805337),(1297,13577380161132121686064),(1298,132502963200081),(1299,8412728722990328021142),(1300,132505044336841),(1303,133605361270938),(1304,127007687098503),(1305,1026944423991804054),(1306,3449191),(1307,127007486197902),(1308,1013426478418231374),(1309,1013430326440575130),(1310,1026944424797135051),(1312,1292566082363932698),(1313,15302631633),(1314,8634067138824709456076),(1315,128108407193804),(1316,8412701701392563749003),(1317,1085497268072095913),(1318,864793390217551915),(1319,115458788417671),(1320,1630365194696540234),(1321,1121528813870252208),(1322,28455207006),(1323,1765467133854670854),(1324,132505111232617),(1325,856686849419560108616812060701),(1326,8892384613399460028624),(1327,576522881220722767),(1328,10551960980964509982742),(1329,127007687565462),(1330,114852675774871425656905820),(1331,601707171482019217629267410998),(1333,111225898279994892151955529),(1334,121504625598558),(1335,576512431430516758),(1336,4722789864667407892497),(1337,111225898279994892219064399),(1338,12987084341976450588745),(1339,1085496717980852429),(1340,4722789871266356781078),(1341,1040455772629418119),(1342,27918336094),(1343,70375254507549),(1344,1950088878576943126),(1345,9187564044325960188108),(1346,1085495067505336465),(1347,106390195001530327535157327),(1348,8966176068551625236614),(1349,13208413754460270772294),(1350,4722789853673566847002),(1351,4722789854223926640666),(1352,74962366992199753001500882),(1353,4722789852024635015190),(1354,116012437070026),(1355,114363102478471),(1356,1094504467595583690),(1357,115462614106247),(1358,13318999609771288756258),(1359,111838108835827811588194388),(1360,1085496717980950733),(1361,1121523315976364201),(1362,1121529913046130869),(1363,1121529913046163637),(1365,127008761258150),(1366,1585337444088922141),(1367,73450951463264434129682638),(1368,1026942225773822109),(1369,16711975116),(1370,1914154643182379078),(1371,11142342353119804006414),(1372,990912328102371482),(1373,8560329705972183711912),(1374,1288079523287638030),(1375,1094498968963268755),(1376,10551960978765486702617),(1377,130306826453197),(1378,14094483479),(1379,1026942225304133832),(1380,1067455377946534026),(1382,8412701696994047139994),(1383,1666395090622799925),(1384,936862535503929483),(1385,1058470171206344843),(1386,1040445877025063113),(1389,13208413748962376736809),(1390,114363101986891),(1391,819750800968704143),(1392,125359158288584),(1394,1058460275534053515),(1395,136905506963669),(1396,1085496168627699915),(1397,1121528813870244045),(1398,1058460275534569670),(1399,75264524655621865488376012),(1400,7261699395936474623288240319029346),(1401,66499000698578620929720463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3e1e18a291211 0x10f40d3885b046a 0x13425a89ef1312 0x69e47c812b0826) (w 0x8ac11e8887137d 0x6b427e86b512a6 0x1fc1948a01074a 0xcac19a8061011a)) (q (w 0x2a5c1e183c70f5a 0x107c02684b51312 0x27bc49b89810826 0x23e409581a708da) (w 0x1341e089f4809b 0x260420e8647130e 0x69c23689ef126e 0x117a026c8f90256))) (q (q (w 0x69c02689890826 0x26ba026c8f90256 0xe64203412b842a 0x8d64d589f8834f) (w 0x2b1a1aec0bd0315 0xd8e23d84790862 0xa6c140435186a2 0xf221f8c59d0b2e)) (q (w 0x15442e843f59236 0xd161a98344884f 0x10742ce443f888a 0x165c14d859c88bf) (w 0xa042ce446d883a 0x70a237c41d08da 0x11c6280850703b6 0x14f2263c42f0bf1)))) (q (q (q (w 0x2b242a14579899e 0xd6c28245e98a92 0x186649f82348bff 0x13f2310c33d0a0d) (w 0xd441e346318656 0xce419443518796 0x196e19e84708c8f 0x162a332c4d10b0d)) (q (w 0x152c2a346598cb2 0xc04017469386c2 0x187c2f7404d809a 0xc5430d83308c3f) (w 0x10261d084088c37 0x89a2c5c9bb0b15 0x9a415546c192a6 0x13ac2c788628d9f))) (q (q (w 0xfd453146f789d2 0x238a1fac33d146e 0x26d2380c42f087a 0x14123d6c31b09c2) (w 0x283c3564887867a 0x111401583448d5b 0xa40158506868b 0x111419c82349133)) (q (w 0x23e61e68adc846b 0xf22484c1ad10ad 0xd561f788e506aa 0x29621f7c51d0a05) (w 0xbbc16c490b879a 0x2444ce42ef84c2 0xcde19b85fe9237 0x26d2279c70309e5))))) (q (q (q (q (w 0x162202cc05900b6 0x291c2e2405b89a2 0x17fe1408299033e 0x6540ee857d0ac1) (w 0x23841ad85c5059e 0x1524276845b0652 0xb8455382fb0a8a 0x16642cb80c50bfe)) (q (w 0xe742a441dd9172 0x10f423842cf8a8a 0x141a22dc0050402 0x8140c481bf01d6) (w 0x31417082810336 0xc7c2ab852d08b6 0xb3c1708281032e 0x141c29640eb818a))) (q (q (w 0x10f411782370af6 0x150c1bc8399040a 0x65c0cd85c501d6 0xb3c17082810532) (w 0x165c06281dd063e 0x1ec38540eb8b32 0x1a438d41dd80da 0x15c214cc1dd0efe)) (q (w 0x18d4116437987ae 0x14b603d88ba88b7 0x203a2ffc1ad12a1 0x24243f149458d2a) (w 0x251e1ba8a3a9213 0x1d7a35cc5e50d71 0x253e3fb877f01fa 0x20143c680fd0ed5)))) (q (q (q (w 0x26062ac854492a3 0xed24c3cae70651 0xf4c406498987a6 0x29ca4d4c56b1337) (w 0x28442ec49b58bca 0x203403d877a937b 0x240068660937f 0x271e3c3800f0f0e)) (q (w 0x24006800f125d 0xe8c4d749d5902a 0x16f24ebc5770afa 0x1364283469b8d36) (w 0x277626c850293b7 0x278e1ea83e51079 0x263e0ce8559131d 0xed24f5c6390af9))) (q (q (w 0x1aa40d0467b8cf6 0x108421f49ef8bea 0x11ec4d58386887f 0x120c2498760870f) (w 0x27ce2d0883e93e3 0x28ba4fac4d10fd1 0x167c4e749f9809e 0xc7c19084ac939f)) (q (w 0x26564f8899493fb 0xca24f8c54d0f15 0x19821fdc3fb0802 0x15b2042c07f010a) (w 0x9644e344018a16 0x18e44614a0184a6 0x14742bb48c38642 0x282e0298124940b)))))) (q (q (q (q (q (w 0x1dea506c6db0b19 0xd942344a1185f6 0x100e20183289437 0x19162ee854d0c89) (w 0x14e250ec39d1565 0xbf43bd4a1f83da 0x28b624187809457 0x28ee1ad83531151)) (q (w 0x6dc140800b0bd1 0x2a244e38a3f8372 0x13642cb859d0b5e 0x1d441758134948f) (w 0x148451f850294b3 0x160c10a8a89138e 0x28fe26c8a990a92 0x8d41c283250da5))) (q (q (w 0x1e1c06280c1017a 0x29a602a833d09b2 0x29a4539c3430cc1 0x10843304a6980aa) (w 0x1674563c3431553 0x29a626c805514d2 0x29cc06080bd0469 0xca438783810832)) (q (w 0x1e1c53482cf0672 0x122452c423589b2 0x22f437785cf0ba2 0x165c2cf843b0bb6) (w 0x12dc0248053082a 0x1b9411a8781070a 0xb3c2a583390652 0x13643c38a690a8a)))) (q (q (q (w 0x8d63c8833d0efe 0x10542cb85b1147d 0x10ee26c83250e1e 0x65c2988a2b1575) (w 0x28ae51582808b9f 0x155c2e784ef0b32 0x804101843b0652 0x2a643c380050016)) (q (w 0x173e26c82350a92 0xd0c563843b0da5 0x173c11a84d90f0e 0xa6411e80a6846b) (w 0x1e3221dc22d044e 0x7741db83d70afa 0x8d20eec0a70e16 0xc452342358672))) (q (q (w 0x8544e385250a06 0x173e11a84d91532 0xc40db8a890409 0x13644e385250a06) (w 0x1a943404031846a 0x1e0c09a888b0ea2 0x198422780c10172 0x2e612f877f0656)) (q (w 0x1de405c80071455 0x1e34018821303f6 0xe741cf8781056a 0xd841ba83990736) (w 0x1e1c19482cf0b9e 0x8d42d785ad067a 0x2b1c19c84d90b3a 0x166413a80ea8063))))) (q (q (q (q (w 0xc456385968173 0x1e1c50e403189b2 0xc40fe85450a92 0xca20dbc4d9046a) (w 0x6dc4e3421386a6 0x136411a82751546 0x2a241678212836f 0x1e1c2d685af0502)) (q (w 0xc4005800509b2 0x6dc07581b7046a 0x10ea0dbc23509b2 0x75c0ec81dd1246) (w 0x11c4e389970eea 0x1dfc0f182150402 0xb3c32341d98346 0x13640db870f0f0e))) (q (q (w 0x84e227804c83bb 0x279c19e832b03b2 0x149428180551532 0xc40ee81fd138e) (w 0x8d40db85990b5e 0x140c0eb84f309b2 0x7f454c89c70a4a 0x1c3c2d781dd00aa)) (q (w 0x8d401881b70b32 0xca2018c4d90f0e 0x160a0dbc5570a3e 0x16bc0db8531063e) (w 0x271c13a85990e1e 0x8040fe8a9908e2 0x76c3c3800500aa 0xc445484d90a0e)))) (q (q (q (w 0x3140df866083b3 0x2a9c2cb8599040a 0x6fc10241dd8b5e 0x166406282770cc2) (w 0x284410242358b2e 0x2aa213bc1d90336 0x16c43698277037e 0x1e1c0cd81dd046a)) (q (w 0x76401884d90a0e 0x8d615c866083bb 0x17042774277818a 0x76413b85990e1e) (w 0x76c0ee89c703f6 0xc445484d90a0e 0x1c13e847084ef 0x167211ac507046a))) (q (q (w 0x7e40fd823504ee 0x76c0ec81dd138e 0xc445484d90a0e 0x6f4182828083b3) (w 0x91c4d041dd8336 0xdfc053870b0532 0x22a4284823513ce 0x152401885070346)) (q (w 0x13640ec85450a96 0xb0430f41f98eea 0xaac01e81f7057e 0x254c32782270456) (w 0x1c2c123856d0daa 0x1ddc2388899014e 0x1dd40fc82d104f6 0x13bc2cc825f03ba))))))) (q (q (q (q (q (q (w 0x14c4190835906be 0x14cc3c287710f22 0x141c0ed81a30a12 0x17742a580311152) (w 0x85c103819b0f1a 0x151416785610436 0x261a0eec4d903b2 0x22a43c381dd0a46)) (q (w 0x13640ec82cf0062 0x271c2d887d683bb 0x1e1c0ee8981036e 0xc4454850703b6) (w 0x77626c81d90a8a 0x6dc4e382790e1d 0x141c0ed87871302 0x7642a280311152))) (q (q (w 0x1eda0fcc1dd09b2 0xca211ac3210b5a 0x165c11a86d30a46 0xc44548787018a) (w 0x77426c81d9059e 0x148c3e241dd83f2 0x7742cc870f0652 0x7642a282cf03f2)) (q (w 0x1e1c26c80311152 0x7661bd83c68063 0x29520eec5df1021 0x14c20fcc4d111ae) (w 0x9444e3423586b2 0x101414c427784ae 0xc43c7427b87e6 0x171421b84f28573)))) (q (q (q (w 0xc7c1aa433993ae 0xd6629489d686ab 0x93e12782550f95 0x13212ac07b0fbd) (w 0x13b42af439f82c2 0x21604380848877 0x288a279c4b91365 0x3c368451f8bba)) (q (w 0x14962ed89d28a47 0x1a3a2afc4b714b5 0x12dc4b745b18976 0x187e25c88f68b9f) (w 0x1eb2323c04d0149 0x1794543468f830a 0x6de27681b68d4b 0x19d2368c98b0da5))) (q (q (w 0x6544c74675862e 0xd660ca83588da7 0x277a36ac5e111b1 0x17944b147ad8bb6) (w 0x145e27185168f8b 0x1dca3e5c5e51351 0x12cc35c477389c6 0x264002809a8d73)) (q (w 0x26e2f28a6a8133 0x1a923ebc4b31311 0x178453246a58966 0x1f1625987c491af) (w 0x1f2364c4b70d91 0x166203ec5ed0c06 0x293a277c70f09de 0x1c0924027804e))))) (q (q (q (q (w 0x142c3f64603800a 0x23de26884f891b3 0x1bea491c37b06a1 0x13a4193896f89da) (w 0x13ac2768576930f 0x140c55585309313 0x1e0c0ba870a931f 0x26861e983d7132f)) (q (w 0x19463008651058d 0x15142a180550409 0x15410882049353 0x28a4d9c9651532) (w 0xf5c419406780ce 0xb3c2b040a38e3e 0x142c44249d38a8a 0x3c33549df90ee))) (q (q (w 0x19ae4388009001a 0x3ba508c36508d5 0xd7c01b40ef8176 0xd7e25289b0806f) (w 0x21b21bcc50b06f1 0x63250ec8710b42 0x13a4004800d001e 0x7ce10581f29447)) (q (w 0x16ea515c5a10fe1 0x24c1a04a3f8a16 0x291e20e85968683 0x147a44ec3811139) (w 0x15742bd4a4f87ae 0x296e123870a94b3 0x1bc62ed86f10a49 0x1bbc23389cf0ba5)))) (q (q (q (w 0x119e45a88bd0d5e 0x1e2a362c2570d89 0xab2018c78f0062 0x15451749cf84d2) (w 0x196416f4a6580a2 0x11e423980fb0816 0x23ae03588ea8cb3 0x29a600780090311)) (q (w 0x29ae41c81ad0fbd 0x187c539c0fd0ec1 0x147455d4a878282 0x162436c82269513) (w 0x20cc1b288428db3 0x29ce0878a72954f 0x1faa05fc1ad017d 0x231a554c7d903da))) (q (q (w 0x2aae02687fb0bc6 0x3400780091261 0x2b262f188c8958f 0x2b2e082810f0ea1) (w 0x2b5e25b84b90efd 0x187a56cc0ff0eb1 0x42571c22911e2 0x21545634011801a)) (q (w 0x3c0048666958f 0x1d22573c863001a 0x5cc3a64af582e6 0x2be61b0853a95ef) (w 0x1762571c06915c5 0x2bee0d686c18d82 0x15f257ec0690c3d 0x107430c4aff87ee)))))) (q (q (q (q (q (w 0x28bc1ad8ae09603 0x22ca570c41d08ee 0x1eca459c6a500f6 0x177452a47b38976) (w 0x2c1607e8ac09607 0x20ca583c1e3044d 0x1ec0a14b0980f6 0x2226444881a9617)) (q (w 0xa02586c54d143d 0x52c2344b0f8016 0x43c03481408297 0x2c4e24586629623) (w 0x19ba103c20713a5 0x2c4a58ac48f0916 0x1a9c0d04b13891e 0x29ee0df8a7a962f))) (q (q (w 0x17d258cc01d0365 0xafc2fa4b1b83ca 0x18456e4b1d8582 0x2c7e503853895bb) (w 0x25fa590c4830985 0xdec54b4b2386f6 0x1fc1be83c6964b 0x2ca608585e6964f)) (q (w 0x2c0a595c51d0b89 0x15ea596c54d163e 0x14244d14b2f880a 0x155c1b885469347) (w 0x155c1ba85469663 0x16602c80a09667 0x2862ea853508d1 0x14d62ee83e51641)))) (q (q (q (w 0x1972590c0db0bcd 0x3f424982db111a 0x22362ef84b505ea 0x12d408784831249) (w 0x12143aa49258bbe 0x2cd613486568eab 0xf1a59bc2f10bdd 0x28fa204c88f0812)) (q (w 0x185c2d84b398bc2 0x2cf6242895c9677 0x146a59fc32b0d15 0x2d0627c84fd0696) (w 0x15ec38183a50651 0x2d0e12d8afe8e07 0x2d1616081a50555 0x2d1e11681390561))) (q (q (w 0x17bc594c1071651 0x2d1c17981ab034a 0x254c54682d905de 0x2d262ec85fd0c9e) (w 0x2c825a5c2c10d1d 0x6941f64b2181b2 0x2d360f281eb0356 0x134a4dec1ed1379)) (q (w 0x16225a7c5ef0c3a 0x1a9c0c784d30b46 0x1d403785f08b47 0x2d4e062828096a3) (w 0x15f2381c4350e05 0x23c41144b5587e6 0x279c028835096af 0x85c2a34b598a92))))) (q (q (q (q (w 0x157454142178422 0x100a2aec57b0afa 0x2a0e2ae840387fa 0xeca5adc1ed05b1) (w 0x19bc1b6832d07a2 0xd841e2432d8cf2 0x2d7635e8b408767 0xca25afc07b0c3d)) (q (w 0x9f455f452b8a56 0x2b7656e853a957f 0x9ca19cc3390aed 0x120c42842738dba) (w 0x17b430581108dbb 0x50c478822c8223 0x60c05982728c17 0x2d8619583c484e7))) (q (q (w 0x22ea09ac0470269 0x2d8e3bd80a5137e 0x1c9a5b2c0690e11 0x278e4f1871b07a6) (w 0x15f25b3c5dd10b5 0x14a61fb852904b2 0x1ce212ac2550eed 0x7ec4c04a219442)) (q (w 0x29a60068a6883f7 0x1c725b4c98b10d9 0x12343374b6b8906 0x185c55e448d8922) (w 0x14b44a78a6e8923 0x2db612f8656957b 0x2dbe27384e30b71 0x25744b4838f08d1)))) (q (q (q (w 0x421c7c48114fa 0x1f62004c009001e 0x4543d2400f821e 0x272443f4011822e) (w 0x192632482b09393 0x20f2553caa710b1 0x212a5b8c83b0a9a 0x69c15a4b738906)) (q (w 0xb264ab82c8834f 0xb9a4abc5af0b89 0x84453442e783da 0x6b447b4b7583be) (w 0x2de60b2876896ef 0x1a425bdc1650ec5 0x2c4439244918922 0x288a588c8030f16))) (q (q (w 0x70c4c74a2384a2 0x296e52d878c96fb 0x1dbc3c880fd133d 0x12442e74b7f9012) (w 0x1fdc03d87788923 0x2e0607e85b08b9f 0x4a25c1c4ed1351 0x212a094c1e30a96)) (q (w 0x43c4044b119622 0x1c840044b8590a2 0x2e1e0a987168013 0x1f263e482151531) (w 0x1c725c4c0690e29 0x124c3af4b8b82d2 0x20c4036871c971b 0x2e3c123822a971f)))))))) (q (q (q (q (q (q (q (w 0xa625c7c84d0e3a 0xdec2f44b9182d2 0x2e4e45c86d08bd3 0x1a438e810f0e29) (w 0x11825cac143027e 0x3b40c64b97864a 0x2dfc43f4b9981ce 0xcf437b86e696ff)) (q (w 0x13ac2804b9b89e2 0x1a5c1ea867a8a03 0x2e7610185488cf7 0x1ec2e7810f1061) (w 0xb125cfc143027e 0xcf44714ba18a16 0x95c29089d69747 0xe743dd49d7832a))) (q (q (w 0x2e9619e89370af6 0x2e9e3ac80ff0ff1 0x15c24f4c50b13d1 0x5bc38a45718d96) (w 0x29843ca87609753 0x2eae2a686fc8ec3 0x77e0dc81df0a05 0x8a25d6c1890a91)) (q (w 0xf943b5490d921a 0x2aac4044baf8e12 0x4744c58b009557 0x78401b4bb1883a) (w 0x222610e8888806f 0x230a570c4eb15c1 0x12c43aa48c38646 0x12d625a8a608eab)))) (q (q (q (w 0x100253ac4b314e9 0x12c429a44018bc2 0x14d62f089e88963 0x2d320f9c18103e5) (w 0x26244c649e98306 0x22ce25988b2931b 0x15721f6c18307d9 0x674541455d833a)) (q (w 0x14b625d852c9507 0x231a30ac4bb0c29 0x262419c4b4d8bbe 0x2bc60ec8af08673) (w 0x286a53ac5e314e9 0x26243814a1b896e 0x2a0e1298a828e07 0xcb225bc4b711d5))) (q (q (w 0xf541da432d8966 0x85610a8a688967 0x1c543fb806d0965 0x1a40b4871e8967) (w 0x240427089ee91d7 0x22b62a68b0d115a 0x9ba09dc4d10275 0xf8c331426f8006)) (q (w 0x27be339833087c7 0xf1a1f1c3dd07c5 0x26c2118c5470462 0x2ece20e8a699286) (w 0x6d2382c2f50e09 0x180431e86230002 0x139450f40018306 0xa340e5800109c2))))) (q (q (q (q (w 0xb9c16e822d041a 0x283c49e81ed11f6 0x43c30786131256 0xb9e47e878a8003) (w 0x18065658a730f01 0x2d8231ec18913a5 0x10e42cd48fd879a 0x2d8608b8acc93a7)) (q (w 0x203203fc07f15c9 0x284640c880f1422 0x2b960c181850b19 0x2062568c05515a1) (w 0x2ed640b881d03f2 0x6340c9818b09dd 0xc9c1ce80e28327 0x1eee3dd83c3063e))) (q (q (w 0x2ede34a82fd101d 0x20641c0841f125d 0x11e4205868309a2 0x1684463847d08ee) (w 0xbf45db8817103a 0x2ee420e84769773 0x1d6a536ca6d176e 0x45c5dcc8c70926)) (q (w 0x24bc08a8bb89777 0x29b417e8bb71776 0x304061859c94db 0xef61de8384976f) (w 0x2ee63c58a1b0efd 0x2c9a5ddc6e5094d 0xdbc4ff4b2787ee 0xdec1b1893a93ff)))) (q (q (q (w 0x1e0425d8830977b 0x12ec41b4ad795ae 0x12ec41c4bbf8f0e 0x296c4824bc18f12) (w 0x175c3c6878b0eea 0x1e3425d883c920b 0x2f160f6887c9787 0x2f1e39784bb0e79)) (q (w 0x2f2642484b90f11 0x1e1e3c384b9108d 0x1c26384250bf1 0x13a40ce8b82884b) (w 0x198425d87a4908f 0x198425c87a88f4b 0x213425c878c8cc3 0x1f1c25c87749707))) (q (q (w 0x2f2e02783c88eeb 0x1cba5e6c44f0da1 0x289a5e7c73f0972 0x10561f38127082a) (w 0x289e13e84210b39 0x1e243c787af0f19 0x1bd445185b897a3 0x213a37ac50b0bae)) (q (w 0x2f243d78bd10972 0x12e43c54bd19706 0x12e438e4bd39096 0x1bd637a88d697ab) (w 0x20fa5ebc37708e5 0x26142688bd98976 0x15ac36586bf14a2 0x20ea4c2c5d70a9a)))))) (q (q (q (q (q (w 0x1e3a5edc78b0976 0x102c3324bd997b2 0xd8436584730dae 0x142c2d089850ad6) (w 0x2f645ed854d0bae 0x25f42d0813a930b 0x1bd209dc04d089e 0x91c5ea46f58b42)) (q (w 0x2f4c5c18907120a 0x12e43c749058eea 0x11744664907909e 0x287426887af08bb) (w 0x2292466c86d10ce 0x175c4338a1d0a9a 0x132402648a58a16 0x51c21e8472943b))) (q (q (w 0x13ac5744bd5809a 0x13ac2d5417d82fa 0x13b42ba45ab91ca 0x47437948e589d6) (w 0xddc09184788de7 0x140628086e686ef 0xddc3d2841f1405 0x10f426b88dc86ef)) (q (w 0x12ec3bc46e7883a 0x2f5c5224a038fee 0x1c6c25d870a97af 0x29141c0847297bb) (w 0x3ec4e887568703 0xe742e8847505ea 0x23ec11e857b0a96 0x1b844a985fd12aa)))) (q (q (q (w 0x7b428485b90dd2 0x175c4ba8abb0532 0xbc0ba816d0782 0x134227897d0b42) (w 0x1ddc25d87de88eb 0x275c23a44bb8782 0x2714017840b05fe 0x2f6c5df89b104d2)) (q (w 0x16842de86df0dae 0x12ec2288bc70586 0x134227897d0bae 0x11d432a8a0288eb) (w 0x1d4223ac4d717b2 0x4544e782f501ae 0x2f5c1bb87a51406 0x237437383431356))) (q (q (w 0x193c5df89b1089a 0x1b844aa85d10dd2 0x11445e382c30b7a 0x2f6c2a684bb009a) (w 0x25f42d085d71786 0x113c5ec84d708ea 0x2a842804377809a 0x1b7c36b8587099e)) (q (w 0x102c21e85a10b7a 0x2f642eb83771286 0x2f1c1618bbf1362 0x134227897d08a2) (w 0x5f423943778976 0x1b7c36b86650816 0x11342eb85a10b7a 0x25f42288bc70586))))) (q (q (q (q (w 0x2f6c25d804d089e 0x186a23acbc117b2 0xd241d68429106a 0x261437a813b0f5e) (w 0x845df89b1071a 0x1b7c44a84f91516 0x11445e382c313da 0x134428584bb009a)) (q (w 0x11d45e18bd917b6 0x2f04026844f12fa 0xb94167402186ee 0x1b5c4e282691406) (w 0x102c5e189ed0dbe 0x844a189471542 0xb0c1bb8bc109ba 0x2efc22889b1178e))) (q (q (w 0x113c4be84bb17b2 0x102c0e44021809a 0x2f1c47082c308e6 0x113c228844712fa) (w 0x2f645df804d0bae 0x285c52241c98976 0x10f42808bc086ef 0x102c026844f0276)) (q (w 0x135c5ed8bd91786 0x2efc1bb84130c72 0x2ada09dc04d0042 0x1ba44ba89530532) (w 0x280c2de81e303fe 0xb0c5e18bdd0a8e 0xfec1d182690b42 0x23844be8bc70c72)))) (q (q (q (w 0x114422389b10392 0x2efc02685d7089e 0x4ec01084bb17b2 0x4ee0f185468043) (w 0x72643188a510d5 0x1345ea88e51479 0x21ac466887083ff 0x2e6c0268a3d10c6)) (q (w 0x2a5423943ad89ae 0x7fc026844f075a 0x10f446d41ff8042 0x840ff83ad9276) (w 0x23445cd81c883ff 0x113c4d884e910e2 0xf341f983e7009a 0x86026802103fe))) (q (q (w 0xe241ce82330af5 0x72649b86211746 0xf043bb84b90fc1 0x138c0d681f283ff) (w 0x13f42e88537008a 0x14e4134826309ee 0x16c195854b15b6 0x2f243dd80e309a2)) (q (w 0x1afc36b89550392 0x16f436f86e1112a 0x111c2268bcf0586 0xf0402685d708a2) (w 0x16840ff878715ae 0x845e9890712f2 0x11745e841c989ae 0x13445c185a115ae))))))) (q (q (q (q (q (q (w 0x7245cd89071792 0x845e9897915ae 0xa9402d41c989ae 0x225436b88a309f2) (w 0x13442b586cb0d9a 0x2e6c2a68bc90a16 0x7241e683f31706 0x1342eb8bd309ae)) (q (w 0x25e42d081ff15ae 0x26c202dc021120e 0x155c4d841c986e2 0x11340e4893701c6) (w 0x1340e4893683e7 0x8e611c8548854b 0x25ec0d68775078e 0xf0c36f832b112a))) (q (q (w 0x1e1c02681c90b6a 0x2f2426e8ad703fe 0x1340f98b83054a 0x25e42d0878715ae) (w 0x16e010805b120e 0xa963c389b10099 0xbfc01743898042 0x16c1f383888783)) (q (w 0x113c0108ad7009a 0xc4c0174021809a 0x33c518405b8af6 0x97c06082ad0f4a) (w 0x228c2de859f0b36 0x175c36386c30c9e 0x1342288bc70586 0x16c5e143898976)))) (q (q (q (w 0x14c1b0838914a2 0x8420e847708e6 0x2b0c36884cf09b6 0x2f6c4be8a45064a) (w 0x13451e8021083a 0x8420e84731316 0xe2451e83768713 0x13420e898b08e6)) (q (w 0x29a2109c2130042 0x84026841d1316 0xe7402d42138426 0x10f45e6405b926e) (w 0x113c02d84db0f76 0x16e02689b1088e 0xabc21080cf14c5 0x14140d18029030e))) (q (q (w 0x193c45185bf0a12 0xcf42eb86c70d86 0xd841b984cf14a2 0x24dc19e8ba30a02) (w 0x26c4223802115ae 0x11445e782c30f0e 0x1340ff844f12f2 0x37a1bbc2131706)) (q (w 0xcac4bd81ad0782 0x11340108ad70786 0xb0c4f686df112a 0x113c4bc8451179e) (w 0xe2610981ff009a 0x198435080931209 0x111c36884210e02 0x2f2426d838906e6))))) (q (q (q (q (w 0x16c5c18bd306ee 0x7fc2288bcf0586 0x26c4010844f12f2 0x84c56b8787009a) (w 0x841f389b08043 0x84c3c38ad7009a 0x1dd426782388043 0x232c44a81ad1516)) (q (w 0xcac4f6850b0dbe 0xf1c1e182c31792 0x11440e48bcf126e 0x2e0c4bc81ff0bae) (w 0x1e1c227802103e6 0x86109804d15ae 0x2b5c01083e70549 0xe7c50e804d0426))) (q (q (w 0x10645224021805e 0x64431e402f864a 0x267c3ec404d831a 0xd6202dc7eb0eae) (w 0x2a2428e850303ae 0x75e4d2802e8323 0x3260648261052d 0x150a0ffc9cb1389)) (q (w 0x28843ed42138746 0xa5e1cd83828473 0xa962ed85dd1105 0x247c1b9c0211169) (w 0x41417a814a86ef 0x1a420a5c3650042 0x13cc087871f1676 0x231a1c1c78302d2)))) (q (q (q (w 0x2db423343898042 0x1b94256439f8042 0xf0655784d9074a 0x25ba1cfc105073d) (w 0xc8425343fb89d2 0x19ec261445d863e 0x119e01083d500da 0x11d60f1823d15f5)) (q (w 0x116e01081ad08b5 0x2abc26c83a51775 0x187c1d784f28973 0x29f4255861712d2) (w 0x1baa255c0210bb2 0xe9407144bb8742 0xbd41cf44f38742 0x140e3e28842873f))) (q (q (w 0x1e322b5c0d71165 0x185438f45b593e2 0x11f40b4810f0956 0x175e010895c8957) (w 0x77423e83891021 0x210a30dc4c90c2b 0x5541c1463d918e 0x20cc42c836508fa)) (q (w 0x11f45a684a91086 0xe0e010861b0992 0x2b8a255c4ab0f05 0x151c11e80a503c6) (w 0x5a438182ff0e3e 0x1e0c25585dd10b6 0xe6c421883302aa 0x129c1d083a50706)))))) (q (q (q (q (q (w 0x186c21a84c90952 0x177c1c443838042 0x11f45a683828957 0xd9452843838042) (w 0x210c5af87828993 0x195601088bc8c37 0x2aea330c0210c79 0x1996274819909d6)) (q (w 0x19ee010894b027d 0x15e2348c92d05bd 0x84260457983da 0x1f6c06b8b628983) (w 0x1afe39c80210ef6 0x25ac1838303060a 0x1dea361c3830fe6 0x203440c875b116e))) (q (q (w 0x5744b5847d0042 0x1ac2361c4a90d86 0x2eac3648a0f0b3e 0x26c2358c36514fa) (w 0x1fca279c98709e6 0xde440b46cd8706 0x203440f881b0e2e 0x222401088bd0d96)) (q (w 0x25ac35f437982be 0x222409d82288d7f 0x254c35f81710532 0xe6c4b0896b0bb2) (w 0xde41818021074a 0xe6c4b080df12d6 0x12a44fe84ad074a 0xf0422386cd09e6)))) (q (q (q (w 0x203c4fe84a90d86 0xde60b087788277 0x11f453e89690abe 0x1d6440187f70ff2) (w 0x157e01084a90706 0x157a358c0210d61 0x4ec1c188090bb6 0x1cda2afc13b05f6)) (q (w 0x176430b8ac108a2 0x1f640b0877901fe 0x8415282fd0eb2 0x1fc407f8ac08d7f) (w 0x843a7876f0f22 0xe0c17d86be8d87 0x4ec25489fd09e6 0x15c235fc55f0782))) (q (q (w 0x1c7431783d7048e 0x5d44268831171e 0x258428580df035a 0x2144424884d0fc2) (w 0xe941cd86bf0ff2 0x111c15284ad05fa 0x4ec2af83c109e6 0x4ee25489fd0706)) (q (w 0x1c4a1e0c3050fe5 0x1f6a256c723035a 0x13ce4df881708b6 0x4ee254844f0275) (w 0x230c26588e50651 0x119a251c4a3094a 0x29438a87fb06ca 0x119e01087f71006))))) (q (q (q (q (w 0x284a254c30d060e 0x10d423084a7064e 0x12a4330445d88ba 0x7741c1847d02a6) (w 0x2aaa230c13b0946 0xe0c251847d060a 0x12ec095857a8953 0x10c44e9412b8f26)) (q (w 0xc9c50984a88863 0x128c21a84a70742 0x8431a44a98276 0x23fc1a180328997) (w 0x4ac0d182e900ae 0x297411e85210456 0x132c01080a50e06 0x18f40ee847d08ce))) (q (q (w 0x12a404c80a50532 0x11740b180f901ee 0x10d425383270742 0x4cc14b838308fa) (w 0x128c0ee8131025e 0xce01084610276 0x25ac40686c91031 0x11f426d86d10816)) (q (w 0xce01984db0dca 0xcc02bc44f0c29 0x19f42594033901e 0x5b43fd85df02d2) (w 0x1fdc40180a506ca 0x177c41940998042 0xbfc17d80988257 0x266019813b0706)))) (q (q (q (w 0xe0c04c82fb0ff1 0x20541af40338066 0x2164358885a8133 0x25ac23e880d118e) (w 0x8409d80330132 0xd0c0df85068133 0x203c02b8098825f 0x200c358880480af)) (q (w 0xcc17d82a50fee 0x26602b847d0706 0x20c4426816d0a05 0xcc09d847d0132) (w 0x173c26f409980ae 0xbfc32381550fee 0x200c40287fb06ca 0x113c23e82fb0fee))) (q (q (w 0x15ac0aa87808263 0xc0c39f87c70fc2 0x2134421816505fe 0x113c09888310ff2) (w 0xe0c23e80570132 0x2582019c0330276 0xd7a02bc3a50736 0x4ec252803307f6)) (q (w 0x4c634a87e28133 0x2012099c3030d99 0x8bc25d813b8d4a 0xe6c1d2847d0a8e) (w 0x151c11e8b06845f 0x4ec1cd83a50976 0x11f411780a5035a 0x8440087fb0fee))))))))) (q (q (q (q (q (q (q (q (w 0x176445e89530d2e 0x10d425383830fb2 0x2640ee80330972 0x774279413b8042) (w 0x2942a3830703c6 0x15c1cd83a50042 0x12e421a84a70276 0x29202bc0330132)) (q (w 0xbfc25d854708ea 0x4ee010839b074a 0x177c09d89631009 0x1fdc40087d90ff6) (w 0x10d4253838308fa 0xcc02b80990972 0x177c5b340338042 0x15c17d80328133))) (q (q (w 0xcc17e81330067 0x15e01089388067 0x4ce1eb806d0299 0x4ee40d87171112) (w 0x1a6a0a6c9f31081 0x8409f422f8042 0x50e0108142827f 0x50214bc0210989)) (q (w 0x8409e41418042 0xd7e010889a827b 0x130a1b2c02108d1 0x8423543838042) (w 0xe9601083b48737 0xee21dac021076d 0x8445d43b78042 0xf5e01089128773)))) (q (q (q (w 0x29821fdc0210f59 0x8454944358042 0x118601088d288bb 0x29f2233c0210bb1) (w 0x8452a44698042 0x11d60108a8c88d7 0x6c2251c02114dd 0x8405241b18042)) (q (w 0x129601088c8814b 0x7e2253c0210c89 0x8434141f98042 0x12ce01086d48953) (w 0x1bf225cc0211581 0x8454344c38042 0x132e01086f0898b 0x2c1226fc0210cad))) (q (q (w 0x8456444f38042 0x141e0108b028a07 0x282290c0211659 0x844de40a18042) (w 0x15ae0108b488abf 0x1b022b8c0211679 0x842ff45d98042 0x18be0108b628bff)) (q (w 0x2a3a1c7c021071d 0x8453846358042 0x51601081448c7b 0x2c42322c0211669) (w 0x8448646478042 0x19860108ba08caf 0x1d82305c0210c15 0x845ca467d8042))))) (q (q (q (q (w 0x1a6e0108aac8d07 0x2af2162c0210589 0x845cf46b18042 0x1b060108a7e8d7f) (w 0x2ed2364c02114d9 0x8450846cd8042 0x1a6601086988dab 0x29e236bc02114bd)) (q (w 0x8458546e18042 0x16562ca8b2a8043 0x18e2373c16d0ed9 0x6b432446eb89d2) (w 0x1576128855c8c93 0x85e2ac82170af5 0x2d6a378c30d0149 0x20643ad87f305ea))) (q (q (w 0x4fc3ca8ad88deb 0x1c0e17f80a48dfb 0x50a3b0c06b0285 0xdbc49b477580d2) (w 0x1e4e18480a48f0f 0x1b2c1c183970add 0xe0a1ecc3d90d2e 0x5023d2c3cf0902)) (q (w 0x10c2f947ad81fa 0x1ebe1c183a5162a 0x1a43ddcb570285 0x183434b82968f8b) (w 0x10a405a838a8f8f 0x10b4055838a816b 0x10b620f8a628717 0x4fa431c9670705)))) (q (q (q (w 0x2ac09f48718bf6 0x119a055c0d101e6 0x4f609e88958c2e 0x11a244dc9e9055d) (w 0x65c29848a592aa 0x22d60f684749167 0xf4c14b89670769 0xef61cc83bc876b)) (q (w 0x22de1ab83531275 0x17d2449c2471125 0xfcc57848bb841a 0x231e364881e917b) (w 0x232607480e5125d 0xe6a465c16b0e2d 0x232c3ad468d8d1a 0x774227896a919b))) (q (q (w 0x1a0430b814083bb 0x6b413486d891a7 0x23760b887388db3 0xac2482c1710e2d) (w 0x134436c490784d2 0x243631c85748db3 0x15f2469c8d30749 0x3ec0a045278a4e)) (q (w 0x24e613481449227 0x1a36087868d0c3d 0x1fe24a3c0690281 0x1bea33ec67d0dfa) (w 0x15a37dc5430732 0xe0a37ec5890db6 0x12241cf494b88fa 0x1936438864c873f)))))) (q (q (q (q (q (w 0x502438c8a50ba1 0x1ec452c3730bf6 0x162e2c5846892ab 0x11aa4aec1750e29) (w 0xfdc2bd49619242 0x259e18280a492c7 0x11aa4abc2cb12ad 0x1774438496b940e)) (q (w 0x5840ee48718a9a 0x25d6242836492df 0x11824bcc5850735 0x21c1e4497d8586) (w 0x261617d81dc810f 0xb8e2c982e308ed 0x1e422c9c3610749 0x2e043ab49878bb6))) (q (q (w 0x5d40b687770e26 0x17941da498b82c2 0x26f65148acc876b 0x272e2ef84930bad) (w 0x130a4bac10512e9 0xffc4d244c38b42 0xf6c1f0895893a3 0x11cc505847687b7)) (q (w 0x39c076866893a7 0x27c60ee846893db 0x201229ec96b0a79 0x11d24b5c84d021e) (w 0x24b438249f384d2 0x27f613484f3125b 0xfae43683eb1565 0xc3a501c2ff1039)))) (q (q (q (w 0x29c01b815902de 0x7742ec415995fe 0x6b40ac823d04b6 0x2072505c0a50fde) (w 0x1245058a1185fa 0x21dc501833f078e 0x17a024c3c9067a 0x258c0ac839d0436)) (q (w 0xf1c508881d04b6 0x17e1e48a03067e 0x17c5698bc50091 0x201c1e4833d09ba) (w 0xe22024ca03014a 0x1db442e85e5090a 0xdbc427816902ea 0x28d44bd88851566))) (q (q (w 0x6b4195886d00ae 0x220440e82fd0fde 0x280c05283c70092 0x17e1e4833d10ee) (w 0x1794442844f10b9 0x124440805f0bc2 0x1a412385fe8093 0xc043f780a50f1e)) (q (w 0x17e40e82fd05fe 0x1ca4227885d0bca 0xf2419e88770092 0x22142f0805e82b3) (w 0xcf4394887702b2 0x207202fc3c90092 0x248c42741598602 0x1e3c43680fb021e))))) (q (q (q (q (w 0x225430f448582b2 0x21b406783f49407 0x176c22788849417 0x28460b2876c910b) (w 0x185c3a6814101fa 0x177c296846701ae 0x1e3c03d82fd0fde 0x284e17f80a502b2)) (q (w 0x221429680d715ed 0x5643c78a1310ba 0xbfc05282fd0fde 0x1a40b887289427) (w 0x3f427981410e9a 0x1fbc40381590f1e 0x207417f80a505fa 0x207437384670c2e))) (q (q (w 0x28443a646e7910a 0x1e3c0a0865f01fa 0x185c17e87ef02b2 0x2be2442c5df08ce) (w 0x21f41a881ed0a9a 0x3ec0878485109e 0x12160ac878f10da 0x13e41e684a709a9)) (q (w 0xfac4ef86a7035a 0x282c5a8887700be 0x1ca424284a301b2 0x28d4442806100d2) (w 0x22042348057141e 0x5643c787b9105a 0xbfc05282fd0fde 0x177c4038a13107e)))) (q (q (q (w 0x17e40e86e710ba 0x1a439483f70091 0x2940ac878f00c2 0x201c509883f05fe) (w 0x22aa024c05f103a 0x35c3a689bd06de 0x3f4427876d0772 0x1e3c43680fb021e)) (q (w 0x17c02488a502b2 0x20fc373885d0bbe 0x207417e87ef1426 0x12640381590f1e) (w 0x1b8202fc37b16b1 0x1a432b415981ae 0xef602783bc87d7 0xf5a242c07b076d))) (q (q (w 0x134437e46e780d2 0x1ca61cc89288dfb 0x1e0a3a6c1dd06e5 0x28c42d476d945a) (w 0x1db42eb40a393c6 0x1e3e06783b88edb 0x1a3a117c5e3045d 0x5bc3a347b983aa)) (q (w 0x43c00081408fdf 0x201e1b08a508003 0xf22416c0c10311 0x10d21ccc3cb0732) (w 0x176c3354435925a 0xfae07e83ea8cd7 0x207241fc5db1081 0x77440c88170dfa))))))) (q (q (q (q (q (q (w 0x14ae29589ea8dfb 0x24c19f836f0795 0x8562768214867f 0x1a6a024c2fb0091) (w 0x126c379469b8bbe 0x1b262f186c88937 0xe02379c97717ad 0x12240a5438192ee)) (q (w 0x213e18f88aa8297 0x29721ecc5e507b1 0x2394071485d91ca 0x1afe09b86be90db) (w 0x7ca34cc5df0d31 0xbb406441f387e6 0x21de0ee88c68193 0x2d2360c5df0d81))) (q (q (w 0x177c3d740b58632 0x213e191884e8f5f 0x1b32330c5e10cc1 0xaf406446cd83ba) (w 0x16560cd85948193 0x1b5a261c5db0985 0x77431745e58bca 0x46c1a1818c8c5f)) (q (w 0x10745d88b01088a 0x21f647386a08daf 0x2e8a117c2c3045d 0xf1a440c65b1132) (w 0x109a3e7c88f0f9e 0x3f4520442785e6 0x176c39548858f5a 0x2403589c6918f)))) (q (q (q (w 0x24b62ed88089253 0xd8e025804f06c5 0x25ce3c189730981 0x1bec2bd8b750ae9) (w 0x1e0a4bbc2cf0aae 0x1f824dec7810d2a 0x11724efc73f01ae 0x1d0442f82c301ae)) (q (w 0x824f1c7e30f06 0x43c3fb49eb81ae 0x812505c77f1062 0x2e9c0a04a11961e) (w 0x9fc2ce44c5898a 0x177c553427f8842 0x285e2ef87829427 0x1f8c3a080d70945))) (q (q (w 0x28861ea85d6943b 0x195e14c88890cad 0x1e0a3e3c7c70281 0x12dc3f9476d8eda) (w 0x774407880d0e2e 0x1e0a516c77b096f 0x1ec41e4a319612 0x7741bb4a558f1a)) (q (w 0x31e06e80c686ef 0x152252ec9110eb5 0x2d8252fc543042a 0xcac27d4a6186fa) (w 0x1842b483c514d3 0xf3422d88ed035a 0x15a6226886c878b 0x29b608e811b125d))))) (q (q (q (q (w 0x20124cdc99b1035 0x16bc05c4a6f87a6 0xa5c1e88b148173 0x2f2c5144a718982) (w 0x125a53cc335139a 0x2b2c3ac4497872e 0x3fe53987f901fe 0x7723acc1ed0c69)) (q (w 0x3c3f04a7382da 0x16fe2ed85be801f 0x29f63ab82fd0eb5 0x22245274a7f8586) (w 0xca527c81b0e2e 0x1c21f4033945e 0x29fe53f872c887f 0x1ce0f5807308b5))) (q (q (w 0x2a1e0ea81cd09f1 0x2a2650283a314a5 0x149e19489cd0a4d 0x25da545c4d9176d) (w 0x275c51149779542 0x200c26888009447 0x27d64fa87ea951b 0xca2547c1ed11d9)) (q (w 0xf0245bca15116e 0x77423386170f2a 0x2a4e39c87db01ae 0x273c00c803b0221) (w 0x197c09f80ab055e 0x1ba430b86090c9e 0x7742d0869b0b7a 0x2ae06b879f1016)))) (q (q (q (w 0x35c32789cf0781 0xf0435180aa8783 0x8e43ed881f1526 0x77423340ab8e72) (w 0xd3e1a7838a8783 0x3cc157801900de 0x193c32f813f01ea 0xe541e086170c12)) (q (w 0x204c0ee82970982 0xddc06b879f1016 0x1f6c39c80ab014a 0xfa457640ab8472) (w 0x374070892e86ef 0x20544648b008717 0x10740138a6d13f2 0x204422785688c13))) (q (q (w 0xef41c28a09073a 0x20421dec80f06c2 0x155c4d8865f928a 0x78c44483bd0a8e) (w 0x774030845b0bfe 0x276c40b8005102a 0x20404780a50052 0x102c01580910c12)) (q (w 0x7da040c95f004e 0x1f4c087808f8c56 0x17fc09e8209021a 0x280c3f943bd88b6) (w 0x12da34dc7db0606 0x1dec0418093060a 0x35c1de40838102 0x203c3cf880b03ba)))))) (q (q (q (q (q (w 0x20c052869b0e72 0x4c0ee853300c2 0x203c040877b102e 0xa401589db08a2) (w 0x1074013402b8cbe 0x454497402b8056 0x2a2c58040818096 0x279c22f892f017a)) (q (w 0x20e015881509b2 0x774030878f1601 0xef6304877b102a 0x11f440882f50d31) (w 0x167c45b88db1286 0x2ec3f9859b068a 0x24bc3ad81210182 0x20541de804b0102))) (q (q (w 0xae041841d0056 0x2062a181290a91 0x20e45f8a3b0651 0x2042094c3d50949) (w 0x2ac446d434591ba 0xc8449184190c06 0x12de2d0881e877b 0x147a301c5091121)) (q (w 0x5ea28fc81b1112 0x1f4435084570122 0x113c17e88e501da 0xbf440a8ab282f7) (w 0xf020bdc17b07d2 0xf9425243c185fa 0x3b4263887d0e2e 0x77440a881b1022)))) (q (q (q (w 0x5ee0bd844f05fa 0x204438b835f1035 0x3b607685f886bf 0x131e1bf8ad10a8d) (w 0x1a5c1c185650985 0x5bc3ad45658caa 0x22ea304c563175e 0x1a662e8856f0522)) (q (w 0x145c34dc28b0b45 0x182434c854d0aaa 0x75428a8b151626 0x1d4c3b284b30b72) (w 0x29fc24585a10eba 0x195437786df0d96 0x18262f080570db6 0x1dbc30483fb0edd))) (q (q (w 0x159437c46098ec6 0x17843b186090caa 0x24542b2c76f0b42 0x68c443875e8c13) (w 0x1c2406b82af0ec2 0x1d6c0b081750ea2 0x119c32783730bf6 0x16ec2848a3f0ece)) (q (w 0x16842f086550dbe 0x1dbc3048a7f0e5a 0x2c5a2b2ca7d0aca 0x7b447d88ed16a2) (w 0x2d4422d81a08c13 0x9142f7818f0c3a 0x7b458686090482 0x46c08f846e8c13))))) (q (q (q (q (w 0xfc234ccb010dae 0x1baa221c4710886 0x2a24559445988b2 0xb43e846a19312) (w 0x1a8e310865b15be 0x81236bc3990651 0x155c10b857b0462 0x85e1f48b3106e2)) (q (w 0x298a118c0d70f29 0x22c0c6842101ca 0x2462748ba30122 0x1b5e19e86f70dad) (w 0x166c27f80bd0889 0x19a374c5c10b2e 0xb0c4a64067806a 0x1b9a375c0d70972))) (q (q (w 0x17c2f446e781ae 0xee45038adc8bd3 0xf4433746f988d6 0x1e941c484a508fe) (w 0x20721c4c373123e 0x2c41cd40498092 0xdcc35781090946 0x19be0f187ba8213)) (q (w 0xd8423e88630749 0x11ca384c47b08ee 0x18341b086971296 0x1c2407d814111a6) (w 0x1d4e1b087a08e13 0x16221f3c3e715d9 0x4143ad475d8b92 0x1d9e2d084b28ecb)))) (q (q (q (w 0x2ad4235478f8e9e 0x142c3c780490da2 0x24dc195843d0e8e 0x1d144d8837115da) (w 0x113c3a785e1088e 0x87c3c9478f8e7a 0xd240ba897b0472 0x63c1f186630e0e)) (q (w 0xa4c2d481d10412 0x1984253856d0a76 0x1cc4285854d0966 0x1b2c1c687430e76) (w 0x11ac50388d50caa 0x113c3a787490bb6 0x87e3a289b106c2 0xe7410f886d0e95))) (q (q (w 0x49c4d8844d089e 0x1d1c22387450e7a 0x111c21e86d0843f 0x49c10f83c3089e) (w 0x136c22387450e7a 0xa441058772843f 0x281c2dc85d10a72 0x11ac21486df0dde)) (q (w 0xfec26184a90caa 0x21b42a585a10bb6 0x1d3c1c6873b0e62 0x1d2a1f1c74709a2) (w 0x87c02483e30ece 0x113c3a7844d0e8e 0x1d1439e81271362 0x1ce210fc749088e)))))))) (q (q (q (q (q (q (q (w 0xdbc5d283e38626 0x111c093821f126e 0x16a63a289b10e7a 0x16a43a589b70a01) (w 0x1d24227846b140e 0x87c49b8361067a 0x1d1439e8447024e 0x16a62ed874e843f)) (q (w 0x1d2a10fc44f043e 0x49c10f81f30f1e 0x111c3a2844f0e7a 0x6b4123813283e7) (w 0x5d439a80df0e0e 0x113439c82fd05fe 0x1d3c28585e103e6 0x12206fc747089e))) (q (q (w 0x1d1c06f874f0ece 0x155c2b440df889e 0x113c06f874b0c72 0x37e22387451362) (w 0x26c42ab83e30af5 0x4ce3a284470c72 0x17bc206861d1291 0x83e2d0820f0a2e)) (q (w 0x83c26184891231 0x1d0c39d87310522 0x7542f080570db6 0x145c331869a841f) (w 0x174c2e884870aaa 0x1d0c39d8731041e 0x1b6c32a86ef0b42 0x14540ea85e100ae)))) (q (q (q (w 0x161c2678500841f 0x1cfc4a1840b087a 0x1b7c36d85b9041e 0x16841fd865500ae) (w 0x1d144d8838d0092 0x178406f84f10a66 0x4cc3a5844f0e9e 0x1edc21e8a90841f)) (q (w 0x11342278745041e 0x37e09980df088e 0x1efa099c2fb0e71 0x152c486420f883a) (w 0x21c42e885090e96 0x12210fc7450b72 0x167c2d0820f841e 0x113c3a78447043e))) (q (q (w 0x11343a289a50e6e 0x1bbc36f84670bfa 0x37c3a481330caa 0x87c17a8918843f) (w 0x1d3c2ed81330e6e 0x1b42484133889e 0x1c1c396872f0e66 0x5d40b6816105fe)) (q (w 0x37c3a481f30e72 0x132a06fc1330e7e 0x1684438413385ea 0x87e1908a7883e7) (w 0x137a1f1c4d10991 0x122226c5dd05ea 0x12044ac448793b6 0x7b42b5448188fe))))) (q (q (q (q (w 0x98413386088923 0x12444a98a0704d2 0x122264c46708d6 0x1ac3ef450188be) (w 0x140c3c145158e26 0x177c3a045558f22 0xa8616582a08ba7 0x2e22165c5e3052d)) (q (w 0x2d9425183b901fa 0x226c37545e18772 0x21622f1c0fd0586 0x178a304c5df089e) (w 0x13cc06b86110bee 0x5b40b087690f16 0x21940ee82fd0fd6 0x2bd42ef88591052))) (q (q (w 0x77440186091392 0x26142ef8859043a 0x18262ef87fa8bc7 0x1c9a330c5e303da) (w 0x177c563469b8bba 0x17762ee878c8dd7 0x7b4330844f1259 0x177c42b45e38bc6)) (q (w 0x25c40b985a88cc3 0xbec2f1472d83ba 0x177c38f45e383ba 0x1cee2ef88588e67) (w 0x77417e85df0fc5 0x1841e482988e7f 0x1d162ed87f08e87 0x261c46387c501ae)))) (q (q (q (w 0xbf40b0844f0e5a 0x35c06f478f83ba 0x1e9618981dc8f2b 0xbec07f86910989) (w 0x1d1207fc1dd0602 0x231c3968069028a 0x5d40b082fd130e 0xcac1d9469183ba)) (q (w 0x152c33080bf0a76 0x258c5038a530a12 0x1ccc32583f71686 0x1ec03482ad0256) (w 0x7740a280d700c2 0x174c39f89710132 0x97c2f182bb059a 0xc0450b89710e76))) (q (q (w 0x135a05fc7a503ba 0x5160c88b2b0b22 0x192406b84570ba5 0xbf405f81450cc2) (w 0x26412f85e3043a 0xc0450b873f12e2 0x1ab429d40bf83ba 0xcac1b081ad09f6)) (q (w 0xf1c2a585090cc2 0x258c5a18a530792 0x1a4095873307ee 0x285c05f806100f6) (w 0x26439d89710e7e 0x77418087a50bc6 0xd540be83c6817f 0x113c4c3807b107e)))))) (q (q (q (q (q (w 0x1a6a0a2c06104f6 0x7742ee806902ea 0x1a40ba88c6859b 0x9ec0a28a53130e) (w 0x1a8a0a2c1dd059a 0xa02166c1dd05fa 0x225c4d780070336 0x13fc0a38175073a)) (q (w 0xc0417d82fd059a 0x275c2be857b1312 0x1f5407f42cd83ba 0xa1a2c8c9a50767) (w 0x2b0c1ce80c511be 0x16440b680ff08ca 0x97c17e88c3059a 0x24b418089871312))) (q (q (w 0xb362bd81dd05f6 0x3fc0cb897f0501 0xd6c0b6852f02fa 0xc044c3825f05fa) (w 0xd6e0ee82fb125a 0xa0c14080c50da1 0x10ec2c8819b0642 0x15f416684db06b6)) (q (w 0x262412f82fd0af6 0xbec4968301130e 0x27441d9428383ba 0xbec4968301130e) (w 0xa1a166c3ff03ba 0x3fc522802f018a 0xfcc31c82cd14e6 0x261c496828307f2)))) (q (q (q (w 0xc0417d825f05fa 0x3fe227898903ba 0x3fc141c44f0549 0x1e9418080bf028a) (w 0x2fe2f1821d03ba 0x3fe0ee82fd0e89 0x14a44b182190dd5 0x1a4095873304b6)) (q (w 0x7744b88a1700f6 0xb3618081dc850f 0x14740c8895709ad 0x2d1c16f432185fa) (w 0xd6e4a9864f0bfa 0x1b1c47b89a30a71 0x1824134835b0d6a 0x77402484d105f6))) (q (q (w 0xb3450b873b0bc6 0x284a1adc73f035a 0x1a409583a508be 0x157439983cd139a) (w 0xd642d786eb1506 0x7744ad85990e1e 0xb3450b8971017e 0x1cca1d9c4f109b6)) (q (w 0x1bac1168a8300d2 0xd6434085af12a6 0x178c1d985990e1e 0xb3450b8971017e) (w 0x13c426d873f035a 0x177c3b1435986b6 0x174c06b83d686b7 0x16bc36c80488767))))) (q (q (q (q (w 0xecc06682a10b3e 0x261430483eb06b6 0x94439986eb00d2 0xd6411e825704b6) (w 0x2fc2f181dd035a 0x285c39f89710e76 0x288c35040bf859a 0x77417e81910642)) (q (w 0x6b4143860a819b 0x25c40668661017e 0x174c06b821d0bc6 0xa1e1668a170e7e) (w 0xd6c07e8a4109e5 0x77417b82f90c12 0x174c14382eb0e7e 0x285c0668661017e))) (q (q (w 0x8742f18971059a 0x21e205fc97108ae 0x176c5bf40cd8bb6 0x35c0a1860f1256) (w 0x113c39680ff130e 0x2fc0a282fb02da 0xf1a0a2c1dd0602 0x1674024428787e6)) (q (w 0x8f412d878e8543 0x178c0ee80bf028a 0x5162848b42817f 0xb363c08acb1771) (w 0xb620ebc1d70091 0x5843bb42eb87da 0x2fc141809885ef 0xbb413282da817f)))) (q (q (q (w 0x96c37388c68507 0x3fc15281dd047a 0x33419589da85f3 0xd427c81c30046) (w 0xfb402484d50026 0x261449681eb04d2 0x1aa4266857d0a12 0xb0c417886f0bea)) (q (w 0x17dc51a82b1055e 0x8fc30586110302 0x35c17c81430486 0x231c4c386e700d2) (w 0x3fc2d4817502c2 0x8740ee82fd054a 0xa2422780bf0a66 0x24b449c89868047))) (q (q (w 0x3fc0ee82fb0602 0x16a407f82c3006b 0x90e024823f889e 0xbe611282230f1d) (w 0xd6617d84d91351 0x3fc0d680cd0486 0x87405f819b089e 0x96c597424383ba)) (q (w 0xbe4121435b83ba 0x5d43c7424386b6 0x88e112822303ba 0x277426c870f036d) (w 0x1a4412f80350092 0x6b406681a3017e 0xb0c121822301fe 0x113c01180ff0b52))))))) (q (q (q (q (q (q (w 0x27f417d892c806b 0x5b40b0876f130e 0xd407f85a903ba 0x22e40db4223889e) (w 0x88c02489dd09b2 0x6b406681a3017e 0x88e227802301fe 0x10d2121c2fb1351)) (q (w 0x1a443b78987054e 0x3fc0ee816d02c2 0x124496826905f3 0x3fc0d680cd06b2) (w 0x8c0ee821d0336 0xd422780bf0446 0x113c15281dd05f6 0x8fc17c822c8047))) (q (q (w 0x151c02481e304d2 0x24841d283610f92 0x261c4f58613127a 0x1b4c2d480ff12de) (w 0x1b41e682fb125a 0x9442bd83f3107e 0x15641ad88c703ba 0xa9405f80230cd6)) (q (w 0x164c2a34023889e 0x182c30981e31242 0x231c1e681ad0ec2 0x15ec41f8299019a) (w 0x2fc3628a4b06b6 0x8c0ee82a504ae 0x16a407f898701ae 0x111c2954035889e)))) (q (q (q (w 0x95c4b780350aae 0x2fc22781dd054a 0x7740b980230332 0x4aa01ac0990047) (w 0x1a403d873307ee 0x1bb44c040998046 0x192432581e311aa 0x3360d680bf0562)) (q (w 0x2fc42385571565 0x77401a82fb043a 0x4ae12d896281ff 0x10740ee86830d7e) (w 0x193c158825f0b36 0x142427c86b50c2e 0xc0450b80d705f6 0x133c07f84570ba6))) (q (q (w 0x3ac26c8661035a 0xd439f80bf05fa 0x15da111c02303ba 0x8fe0ee85c50622) (w 0x84406680990af5 0x1242a2824304d2 0x1474111866109ba 0x87407f823f0a12)) (q (w 0x35c17d8609017e 0xd439f8301142e 0x8c22b85d303ba 0x2643378546819b) (w 0x15dc2ba823d11c2 0x2fc10e82fb108e 0x7741808a1701ae 0x26601185d30e7e))))) (q (q (q (q (w 0x68c0d685050cc1 0x15cc1a9874307ae 0xce4194823d04b6 0x170404c85590aae) (w 0x35c06685c3086e 0x174c01a8a170e7e 0xbec180884708ae 0x8c05f821d03ba)) (q (w 0x774381802312e2 0x119a01ac8950047 0x8c45240998046 0x33621f8048817f) (w 0x206a07fc0230771 0x25520eec81903e6 0x259402442238046 0x95e0b4875e847f))) (q (q (w 0x12205cc4d90171 0x9d402442a5883a 0x9e613c804884eb 0x12217cc5990091) (w 0x166c02443118b2e 0xece26c804886b7 0x135a1dcc8ff0091 0x160414243d78b02)) (q (w 0xa5e0118296850b 0x16f21f5c0230981 0x8c2dc43ff8046 0x10d601185ba883b) (w 0x12220cc4190091 0x108c024441b8836 0x108621080488847 0x175221dc0230add)))) (q (q (q (w 0x8c2b6443f8046 0x119601185d088bf 0x1221c1c0230705 0x9f402444678b5a) (w 0x1306517804884fb 0x122266c58109b9 0x8c49344d78da2 0x1176011845c89b3)) (q (w 0x12226eca910091 0x8c32a45059152 0x118601184608a57 0x15a28cc0230a31) (w 0x8c23440578046 0xdce011837288d3 0x11d2235c02308d5 0x1b9402444758046))) (q (q (w 0x157638780488a5f 0x6c2251c0230945 0x2a6402441b18046 0x15be3db80488adb) (w 0x1222bbc8b90091 0x18a40244591917e 0x11be23780488b27 0x122236c46d0091)) (q (w 0x8c25240eb81d6 0x160e2c18048894b 0x7e22cbca670091 0x8c25441f98046) (w 0x13be27780488953 0x175a2ccca470091 0xfc4024459b8046 0x1676532804887e3)))))) (q (q (q (q (w 0x12226fc02309bd 0x2c0402445a995c2 0x28601180a08b5b 0x1222afc0230abd) (w 0x2a9402445af9366 0x15ae011856a8b73 0x17622b8c0230ae1 0x8c5b745bb8046)) (q (w 0x170e01185fe8b7b 0xe3a296c0230a59 0x8c31a438f8046 0x1746011863c8b8b) (w 0x1222e9c0230c89 0x8c16245d59766 0x175e01187cc858b 0x1b322ecc0230d61))) (q (q (w 0x289c02445db8b02 0x177e55f80488bbb 0x1222f1c0230dc1 0x160421241938326) (w 0x105620a8048884b 0x116a2ffcbb70091 0xbc024445b8046 0x182646f8048805f)) (q (w 0xe7a09dc0230275 0x5321cfc0490046 0x16042ca414d8b02 0x182e01189f28b2b) (w 0x1220acc02302b1 0x255c024460f93ba 0x14f6011853c8c27 0x4f2171c2e30091)))) (q (q (q (w 0x160431f413d8046 0x16062c086fc8c53 0x1222c5c0230b15 0x8c213463592b6) (w 0x18e601187c6884f 0x1221e2c0230789 0x8c45a40338066 0x18fe011897c8c7b)) (q (w 0x280a322c02313c5 0x8c53846498046 0x1956011876c8c97 0x122330c0231439) (w 0x8c039427f84fe 0x19ae51d804880e7 0x122337c0230eb1 0x2a2c02446818d32))) (q (q (w 0x20e04180488d23 0x122048c0910091 0x8c510402b8056 0xe2601183888d33) (w 0x202221c4430091 0x2e4c02440818046 0x4a601181288d37 0x1221dec3bd0091)) (q (w 0x8c37c46ad8dd2 0x1afe01187088d63 0x122084c0230211 0x8c4b044318862) (w 0x124601184908d8b 0x1782264c0230991 0xd6402440238046 0x6b3)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135771150),(1,14794586003383372562438),(4,810742502202146832),(6,1026919682631073931),(7,8043618185727237677083),(8,8080601732130087682126),(16,1288072927291629590),(17,6862891436129814568982),(19,14094033031),(21,1058466321841381490),(23,8634067138824910782578),(24,1040418382992457758),(25,995408780903792754),(26,287),(27,128103306305670),(36,1982578),(38,1080993112984207494),(43,420),(44,24846642980786600741089406530492738447876611489798),(45,777497073694674804761036185626),(47,8670996659618042208395),(51,82209907568657337927475207),(57,3800385095994014294027),(62,1582191371073917348503010435743750),(63,1058460275534078091),(64,581900130225930512271197724686),(65,1058472921327566962),(66,932325396946477086),(67,936862535235395729),(71,14905446625006609326090),(72,8523418195731351330930),(74,12886204462),(76,432),(77,13577312604388663763017),(80,940939005888303287318314573850),(81,1080987069696835665),(82,1425454),(85,74960485185570016083058719),(90,2028471242300489109506482273075206),(92,1121529913650503861),(95,2080587790),(99,7748434236364347834515),(100,126034796605192810220724249),(102,1035941174060408946),(111,15100739608),(113,74962293209726508034818248),(117,9187577556224219463794),(118,115462613950599),(119,6715326496793754263686),(127,2080555022),(132,50032745373715),(136,1825580289944514897476308764278790),(147,1026944424327389391),(148,6510206993),(149,1085497266461483153),(151,127008761045127),(152,123157516869686),(153,544998783004925981),(154,66497856824778177679360139),(157,72542633375177581198172198),(158,17044175241230),(159,157232243359766),(160,157232243359758),(161,157232243326990),(162,1085481322602963049),(163,1085491219147604166),(165,3948013102774603825181),(166,1117005965138223182),(167,1053968769527734371),(172,409860005374976025),(187,105563585749051),(189,136903090692231),(190,74962293200719307437859016),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,75264524655623515695136942),(201,1116972981198831730),(208,194621209362531),(211,5050916749743348250800121921994896),(216,114860719424482289627127837),(217,10847144907794660253702),(218,10847144912192706764806),(219,8892398125847945208020),(221,1080993118353596618),(225,819750800968704134),(226,7302553858654636807934968194465862),(227,1035927981128999046),(228,1058471271858823371),(235,579424855459297241115255177330),(236,1058466322915647630),(238,8855491103254626852924),(239,1040455771018895529),(249,544998784414605372),(250,10994736874783114616842),(251,10994736881380184383498),(252,517972787932479526),(253,1085496717980688557),(255,111833755868118619773624370),(258,837765199746654346),(259,1080993118353178669),(263,94909679841768682671276091),(265,1058470171273437386),(266,130304208887976),(267,8892389103253648261258),(271,1085492868415037579),(273,43433863667738),(279,4464634536726974881817),(280,10551947470167238500377),(281,100067437764751),(282,1117024664621293736),(284,1116998272919207993),(287,1062978720179241074),(289,8707921672961107804332),(295,7121262966551994310710),(298,7600878300365559554063),(299,927847635841826844),(311,1338782651207984607975840436797446),(312,11289920813158069854226),(313,282270278373146871828672757766),(314,100617462112370),(315,8892199937224012447774),(316,99517816004722),(317,8892344068353730928655),(318,100617327632498),(319,124257364500594),(320,837769598330101906),(321,11585073224685896048666),(322,819754100241612915),(323,1085491219147604110),(327,8892357580805170086086),(331,23623114832),(332,927828394320977935),(334,136355885252797),(336,124258908258418),(338,14698569842),(346,1121528814205984976),(348,1058472916629209118),(354,8121024568),(356,297135834677144667480610062360),(357,193522167455824),(358,7018293144695921463864569297854494),(359,129207784546474),(369,9039895508444775866482),(371,747786512751789650465547075598),(373,427411269541433626037819477481425268195334),(375,1414162722278776874),(379,1013416031244697630),(380,134155586650226),(392,134155586912370),(398,14794739153262386675778),(400,75264524655623513480536238),(406,4549806655356813774617112663118893514687528970),(408,1468216364308684806),(409,1468229558448218118),(411,127007486189734),(412,9187564043773251289260),(415,986402131606364295),(416,1040445326933483655),(418,105562847838232),(423,136128400686889749762659555718424179056646),(424,8412701699742960402574),(426,1085496166949920910),(428,71335294367415393269940338),(429,134154512908402),(430,98416425255046),(431,1585399025263706256),(433,8412701700842337722507),(434,1558296054712582170),(436,12175256455500821782538),(437,12175328513094859710474),(438,12175328519691929477130),(441,428),(443,1085496716705767622),(444,1013416031513165854),(448,990912328639283339),(449,193520556802128),(451,8634062630277010899082),(452,15052993577442152669250),(453,105563385159818),(455,53332421484570),(460,113813212414094),(461,1558295504352788506),(463,62678270173213),(466,1504246261309063182),(470,1058466873409667279),(473,129208120270962),(474,508960089508986894),(475,1504245711217672206),(476,842271545871089778),(477,13651113095330338922551),(478,39050697307853656492086834695792287858),(480,3539127),(482,59489078611643519304379446552884011050),(491,15705333875),(492,1855545175393804336),(493,117269494288329120636485649),(497,109412029935226482185691215),(499,1058469621383405766),(501,23623114844),(502,2028404386284037923462673126735878),(503,1121528813870399654),(504,8338874179505261527154),(506,1040456872140914830),(509,8121114680),(511,206716307144760),(512,13577348635934797389872),(513,1085492868750647441),(516,72543814313632103021019278),(519,1522266157712302098),(520,1801502528748806162),(522,8412728722440571764850),(523,125359426871515),(524,120410819158130),(525,117112149532786),(526,206716307144808),(528,14161174642),(529,120410684416114),(530,981898528287678579),(531,1711431637256331309),(534,1040451924338589843),(536,121510330515570),(537,1103511116020621519),(538,1693419988130267192),(541,1657386792527724592),(543,208914457788476),(545,4685796223563058870448514441199730),(550,508939196841566234),(556,1121528813601956049),(557,463901001343385614),(558,30790016974870),(559,1657386792527921200),(560,8121122872),(562,208914994790460),(563,136905641074802),(564,416),(565,424),(566,124259512262770),(567,8338914711901907861618),(568,8523413684433464967302),(570,32438948806682),(576,117269494288334069109948482),(578,12322780866295170981919),(579,1058472919313989746),(582,123314123386407213708361757),(584,2170465435548038798584885272657951),(587,2211030263823540322784191168659484),(588,8670983144970466771151),(589,1013430326440222859),(593,2080587798),(594,794704),(595,62129588469840),(596,63779392733266),(597,794716),(598,8486322008206566809616),(600,1585329197751689233),(601,66528239034471),(602,10551974491763392094230),(603,136352327704691),(604,1288059732078313497),(605,132505983885488),(607,1058466873409683661),(608,120410080493682),(609,66528171884636),(610,10552519497145680912398),(611,1062978718636040331),(612,2292177234606626555610944575389727),(613,66528171753532),(614,15436898419),(617,194620672491619),(618,194621209395299),(619,1117016966630621298),(620,436893149622255686),(621,15705358563),(622,74962071826278524797993074),(623,32989308665882),(631,1117016964482875506),(633,10551803352778528759833),(640,124259512238194),(641,8120967248),(642,1058473471284658290),(643,3473521),(650,7600878292668978028559),(651,299615645683329272013247643682),(652,113652309244507547402813512),(653,13282196226605859799080),(655,111230030706471565131382831),(656,62129588420650),(657,1026919683100868776),(658,1711434386572542012),(659,75264524628591471295561904),(660,1121528812259319953),(661,413),(662,43433863667734),(663,124259646742642),(664,1117024664621220008),(666,111225640025575111036100625),(670,58830449360938),(681,123615100291544634567647238),(682,1117015863494049822),(685,71032730754029767500349595),(686,124259109585010),(687,481918149437308975),(688,131957301805228),(690,1116978477213294620),(692,9150670557827942850768),(693,2028404386284037918960722901221407),(694,1062978720179503218),(695,614090803705735665615608791154),(696,53332421509149),(699,15168348274),(700,13356465085309967097903),(704,8634112159971267207218),(705,8855495628300301713522),(709,63779392602162),(711,127558852821199),(712,129208120156274),(713,990912325082046578),(714,9187564043223495450739),(715,559615093345517799776568885302),(716,134155586986098),(717,6510313552),(718,120407999996018),(721,549957784193497929607120731413282958934050),(724,128107802738802),(725,74962293200719307437867208),(726,1026941121899708530),(727,71335294367411545180586098),(728,1288072926217846801),(729,1040455772629557383),(730,1080992564033462302),(732,1121520564311597170),(733,26391433527334),(734,25233924197),(735,206716307046456),(737,463901001410535438),(738,32989308600346),(743,7600896314764337471503),(744,43432789852177),(745,517946946456313882),(746,1058471271858921586),(747,1711427238203187229),(748,62266542610603328636444694),(749,8634112159971199729702),(750,124257096065138),(751,1017933924591100018),(753,50031738740758),(754,7584096335),(755,14351864145614343323654),(756,71032804635591001771557038),(757,14499438098204019736582),(758,14647012050793696149510),(759,14315123789751604543522),(760,14942159955973048975366),(761,15089733908562725388294),(762,15089887040847405711394),(763,3449143),(764,115462613680263),(765,3514655),(766,3547451),(767,124255217016946),(768,981871590654828571),(769,1612416773058781282),(770,3514641),(771,3449113),(772,120960977551474),(773,517946396431958042),(774,3383583),(775,1058473471284396146),(777,1121523863517569138),(778,15034196160),(779,3547423),(780,1026941125657837718),(781,708169410360627974136431861807),(782,3187043),(783,1288079525166702606),(784,127008761307302),(787,3350823),(788,119860928594035),(790,1247046469598402444110914919839952431605977935049799202810015844524104),(791,927847088032825366),(792,1612398074918617126),(794,15369388146),(796,436893146400636942),(798,481917599077490714),(799,66528238559257),(801,3318099),(802,74961665777194034512265266),(803,708172432675303145588157923375),(804,50031738740750),(805,15054128486197920129090),(806,170976138706966),(807,3547447),(808,247605237042488134778759692312),(810,1008926173902274590),(811,4868288394206855639594279035461658),(812,544759813427198308464242081834),(813,8523413689381267292294),(815,15034171584),(816,8264961083723386970138),(817,14942313105852063088706),(818,127008962429102),(819,1035908187906162790),(820,1080944184179867760),(821,129208120057970),(822,1053922586415644778),(823,481918149437284378),(826,262473514573395310948597170186),(829,2066283055127776673814),(830,10552519497145680912406),(831,3514703),(832,69823878784430831018623090),(833,86446239720610822038478870),(835,3394610777814538117142),(837,1612416766616059942),(838,3357676757270472679438),(839,29922832695026112912244742),(840,1058472916428152946),(841,129204025663563),(842,794715),(844,53332488609809),(845,136354610167922),(846,13355924648406880313355),(847,69823804961424090900816010),(848,136905372786864),(849,69823878815969773849264296),(850,1585329197751697487),(853,1080993118353457354),(854,9187528014428221104242),(855,3514715),(856,62871780058454819286016022),(860,193521630584911),(863,66196436693305054948745230),(864,794653),(865,708176662587380121594640662619),(866,335),(868,1035928528602734689),(871,11437499272096421175334),(874,104580717454789901032243226),(875,8523350638987691802726),(877,3449203),(878,1117012562409168989),(881,127007485812883),(888,1302574),(889,1053963273782313099),(890,94909310780768279790501935),(891,15369625702),(893,8707921672962785812686),(895,13872496542762679066649),(896,125358487232654),(897,1581102),(898,1414162721943052317),(904,1121523315976560841),(916,129206643695786),(934,3506368),(937,1558357078010716186),(938,12765583798204147130397),(942,13651108588432176685106),(944,1288072926217814033),(946,864776896469491739),(947,66528171925607),(953,2454431560583041301546289728946210),(954,1288055334031769617),(963,1040451924406165709),(969,1499182),(970,1013393482733314071),(972,819735405792378934),(974,837749804301860922),(976,1558298803491651610),(980,981864992377716826),(982,1288061931101593614),(983,32156760381857084095158364856459160759616114114566),(985,2914918868503522131982),(988,259997331267128355574866067462),(992,127007687368839),(997,111228776327857510518947937),(999,8744783628215493673102),(1000,1026934524561440903),(1001,122407096840658888262115334),(1003,12322934001327489499150),(1015,1035934026898915352),(1027,1630414673122517090),(1046,806238351946498182),(1063,1646745),(1070,1085496168627806416),(1078,9150670557827942711496),(1080,63779258589244),(1083,9150620994039631102049),(1086,1026937277165740167),(1088,69823878815972524306120878),(1090,2213875024314985848846),(1091,127558852665510),(1092,1080969473349263407),(1093,12322934001327489499206),(1094,436881602803654685),(1095,113813011112078),(1097,11142342353119804121105),(1100,127008760782983),(1102,1058466323049701515),(1103,1058459725644046478),(1104,932357836364963985),(1105,3449209),(1107,8264979067335235330075),(1109,15302492313),(1110,4237642543514947281423974719777342669803847714),(1111,8486484160886587252763),(1112,2892063),(1113,1117024664621220021),(1115,1058471271456170188),(1118,886437914210985293532225134690),(1120,3088695),(1121,1085496168560730313),(1122,932356186829086859),(1125,123707944312848),(1126,123707943256080),(1127,8855148803293056737310),(1128,8855495625552529318092),(1130,3481959),(1131,14020070494803673833564),(1132,8855256877040266960950),(1133,1058466873409683663),(1137,1026937277166174350),(1139,1026937277300465809),(1140,8412670174545636294795),(1141,67706967048749606880141327),(1142,11142297321521979711530),(1143,66196326350660617758793871),(1144,2482463),(1145,114363101986887),(1146,1085496167017054313),(1147,13208386729564038815782),(1148,113808983597131),(1149,11142315338119512449038),(1150,932356183070220359),(1152,1711434386102509621),(1153,262466865186225991416331452422),(1154,123707944280080),(1155,11437499272096353927190),(1156,8486511180284925698087),(1157,132502963167313),(1159,2170465435547780508135207559380998),(1160,10537345120),(1161,157240564899854),(1163,1085497268139466959),(1165,1040445877024710791),(1166,12952387614),(1167,3514721),(1168,3481935),(1169,8670996655768945770638),(1170,3579078221850168516630),(1172,54408008319311277428695055),(1173,3416379),(1175,105562915291270),(1176,1008886590141939808),(1177,136904701657289),(1178,8412728729038447321295),(1179,127007553347786),(1181,1058466322915647686),(1182,3481903),(1183,14094508182),(1184,6715398548333900587023),(1185,1058469622188753101),(1186,14631305313),(1187,1288055334031802385),(1191,7600896314770914394139),(1192,8855274911783164182555),(1193,3547439),(1196,14315123807345938333762),(1198,1013416031513165840),(1199,12886204470),(1201,1085497266461343889),(1203,1531950),(1204,3416411),(1205,8855419042361449373723),(1206,114363102470286),(1209,12987624843755018485790),(1210,12765583798203610259485),(1211,72846451628441024945823924),(1212,104576326593708772664172570),(1213,13208413754460270542886),(1215,120960977551507),(1217,8633787858466026315806),(1220,16175112368),(1221,86446498006573944232435766),(1222,72846340956976084891861126),(1223,9150666051479267508390),(1224,8486340030308973068315),(1225,3481969),(1226,123159933321309),(1227,869281595943796752),(1228,1058466322848006215),(1229,1080977173152276561),(1230,1040445877024571527),(1231,11585037195888474431514),(1232,7121154843320854896670),(1234,1026944424931451080),(1235,8486484158686758821927),(1237,120410617782426),(1238,113812742193233),(1240,15302664396),(1242,13577312604388730871887),(1244,1116979576859156510),(1245,3416435),(1246,123159933337630),(1247,927847086958174223),(1248,11142315338119445266446),(1249,8264825958692135837751),(1250,1666398390298755122),(1251,810742502202261534),(1253,6510215197),(1254,1085492868750647503),(1255,11437499272096421175318),(1257,66499000698567076326113426),(1258,105565197271208),(1260,13208332681418425950255),(1263,8043600154838469697559),(1264,129207784136843),(1266,1058466322848465038),(1267,129207784038539),(1268,247607957310063223079140941863),(1269,10551893424772149927961),(1270,1080964526017429616),(1271,1837511533753065478),(1272,3408064),(1274,8634112154473641828406),(1275,13651108582383788974135),(1277,120410080764051),(1279,9187505493132153839819),(1280,8892141388778314014750),(1282,1121528814205984944),(1283,3481963),(1284,53332421525578),(1285,8043708259925788049435),(1286,1896078671618916402),(1287,3416427),(1288,56221766037669437796352171),(1290,129207314849999),(1292,1058466323049865370),(1293,12765628834750780792858),(1295,13355929156955920621615),(1297,72846414748464225292026033),(1298,132502963200081),(1300,132505044336841),(1301,1116992770998689846),(1302,8043708263226202636432),(1304,8265069173412978876431),(1305,1026944423991804054),(1306,3449191),(1307,127007486197902),(1308,1013426478418231374),(1310,1026944424797135051),(1312,1292566082363932698),(1313,15302631633),(1316,8412701701392563749003),(1318,864793390217551915),(1319,111230030706471565131374639),(1320,1630365194696540234),(1322,8855364983772758269967),(1323,1765467133854670854),(1324,1085481873164337325),(1325,8855148803289835233310),(1326,105563384709148),(1327,1058470170803470504),(1328,8412701699742826209419),(1329,127007687565462),(1332,1612398074985766950),(1333,8486430115490425069607),(1334,986393882181984390),(1335,8855274878243026100282),(1338,1585333595798102089),(1339,1085496717980852429),(1341,1040455772629491847),(1344,1950088878576943126),(1346,1085495067505336465),(1347,1612345298024603689),(1348,1121528813870227632),(1350,8634112156672665083962),(1351,91277847448039477437923375),(1355,114363102478471),(1357,115462614106247),(1358,13318999609771288756258),(1359,111838108835827811588194388),(1360,1085496717980950733),(1361,1121523315976364201),(1364,8633913996085943459883),(1368,1026942225773822109),(1369,16711975116),(1372,990912328102371482),(1373,8560329705972183711912),(1377,130306826453197),(1378,14094483479),(1381,711654509138894875),(1382,8412701696994047139994),(1383,1666395090622799925),(1385,1058470171206344843),(1386,1040445877025063113),(1389,13208413748962376736809),(1394,203417369329699),(1395,1035926881885814886),(1396,1085496168627699915),(1397,1121528813870244045),(1398,1058460275534569670),(1399,75264524655621865488376012),(1400,886437913989574825051809439842),(1401,66499000698578620929720463),(1406,10551947470166701629457),(1407,1085495067438088337),(1414,13355951674954057474095),(1417,14942313113000029519938),(1418,15052993577442286829634),(1420,10847144907794660253719),(1421,1012665177457881444316610887714),(1422,123617129618052973334986786),(1423,1914089222441812010),(1424,117570471175457090184601610),(1425,1058466873409659027),(1426,1058466322915647623),(1427,1085487920612253835),(1428,117570471193471488694116358),(1429,1121530463808970936),(1433,1085496717511073962),(1435,960671695881713977011655163933),(1436,13872496542763753201720),(1439,1612416773058781222),(1440,891425031574052344718489354278),(1441,1085495067438227601),(1442,11437526291494759424041),(1443,6288294709540321106910483858055195),(1445,2454416691398852932159992309563398),(1447,262474119626695491017844785186),(1448,122406174417886809864421391),(1449,950361788171845811),(1450,1085495068646301872),(1454,1010267275345448851108805279782),(1455,10551947481162623344671),(1460,15369650290),(1461,981863890114289680),(1464,1080992567254687822),(1465,1053962166686457949),(1467,108203104088588605979025455),(1468,1053948425945301020),(1469,1008912429671514140),(1470,614090803558139169737283010694),(1474,9150566947541339070491),(1475,105563787862032),(1477,981890832175677456),(1478,927827291655610446),(1480,7600927839968372842511),(1483,1117015866649149592),(1484,124806851911818),(1485,1117024664487215311),(1486,1058470170803527819),(1489,1040456872476926094),(1492,869296992932020240),(1494,8670987639219748421766),(1502,71032804604059206840533146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1a024c0b90091 0x28416e40b9854a 0x286082848905ea 0x2c7a082c0510269) (w 0x1d6a09ac46b09a2 0x52e40c880d0296 0xb7640181f91001 0x1e343c188cf0875)) (q (w 0x1e2c4c18a1e870f 0x14ac36545e18f12 0x1b360b987948d8f 0x26b2368c50b11ed) (w 0x2ddc3ec46d380c2 0x160236cc8031002 0x1f6a370c7db04d2 0x1b9640b881916ee))) (q (q (w 0x1f7a373c1690ead 0x9a431e46e98bca 0x1bb62a584648dd7 0x250237cc2fb0fb5) (w 0x5843bb87ad05fe 0x1d5c1b985fb02ea 0x1be63ed86f90fb2 0x1f8a37ec31f172d)) (q (w 0x1be63ab86f90d82 0x1be20aec15d0471 0x125c232470982ce 0x8e224bc5a10a4a) (w 0x16dc1fd870902da 0x113c3f847098df2 0x8e41fd47098e12 0x3041ad470f8fe2)))) (q (q (q (w 0x1cce12f835a8e5b 0x166a39dc06101fd 0x171c2cd473f8906 0x1d1646a846a8e87) (w 0x203a3acc0690b85 0x2c6415547658eca 0x384498476d855a 0x17fc05e85ac8edf)) (q (w 0x135a237c46f0a02 0x17fe2bb82a5089e 0x11bc28082e30b31 0x26ac55942e38fce) (w 0x5e22ccc7e7054a 0x9428a80a7049e 0x33c03084450bf2 0x18343bb813f0282))) (q (q (w 0x115c1f58697023e 0x12bc2cb83a1074e 0x166407d81190246 0x11bc23682a509ae) (w 0x14bc23e84bd0fce 0x9617185ff0fc6 0xf341e980e30fd9 0x14fc3f18ab309b2)) (q (w 0x1f7c26d85d506ea 0x17e4195833b0686 0x9415287e7088a 0x1dda012c60906c2) (w 0x9406780e90946 0x96152847701f6 0x9543de82ff0fb5 0xca41b787df0f66))))) (q (q (q (q (w 0xd6c1958353086e 0x2ec0608777088a 0x14c01287990236 0x182423b836101f6) (w 0x1cca012c2a50fce 0x11f425540538b3e 0x9420b87e301c7 0x25fc3cc40258fce)) (q (w 0x3a654b87e714c2 0xdbc37c84a1063e 0xdbc1f480e8823f 0x3a637c831f0942) (w 0x1fc451588f50839 0x15c45187e71566 0x1f9c0748179916e 0x198c35d851881d3))) (q (q (w 0x122c451841d069a 0x12ac02b84a5072a 0x13c40c887f11456 0x1c243f187dd0fca) (w 0x1292127c3d70fda 0x1fb407482e3879a 0x1f8a074c7090fc6 0x2aca19dc70905c6)) (q (w 0xa4416343538fce 0x194c35d851903e6 0x10741a681d50cc6 0x1f942458a2b07f6) (w 0xe5438487e30fba 0x1c2409841d58fe2 0x5e43ef41f38fc2 0x1c4c1f283d50fda)))) (q (q (q (w 0x1f9c455870f02d2 0xd4c19d81f30df2 0x5e638487e3094a 0x1c2437e81630df1) (w 0x13440ea41f382f2 0x1a1454f86fd01e2 0x228c20e834d063a 0xe343f284a50fe2)) (q (w 0x122c02b86db0fba 0x1f8c34a8a2b0956 0x2362078c70902f2 0x3c43f584d31542) (w 0x1a9c3428a9f099e 0x10741a68b13063a 0x1f8424588a30db6 0x1a542558057094a))) (q (q (w 0x1f743f287f11456 0x5e41c687090fc6 0x5e408f86e881e3 0x12941e686950fc2) (w 0x27d208fc7090fc6 0x5e42678aa1049e 0x1c243f186950fc2 0x1fa20eac11f0fda)) (q (w 0x16dc3f5824f0c5a 0x15c36d8a3501e2 0x1aec0ea8469141e 0xf4418e86851626) (w 0x1f8408f80e90fbe 0x122c3f284a50d2a 0xe3438487e30956 0xea2078c7dd02f2)))))) (q (q (q (q (q (w 0x17407883750aae 0x3a43ef83d50e26 0x11f41e6811f0fda 0x1a5425584a50fc2) (w 0x5e438487e30df2 0x3a61268a8880bb 0x1c4a078c30500b9 0x1e6208fc3d502c6)) (q (w 0x12920eac115022e 0x14f43f5411f823e 0xb7c1cd889f0b0a 0xf401f87130fbe) (w 0x24ac087806300e2 0x1924030846912d2 0xe241ed807c80c7 0x34403185f30bce))) (q (q (w 0x19242f1847f01aa 0x1e5c3f284ab094a 0x5e438487e30fba 0x1f643bb805d043a) (w 0x1f622b873501e2 0x1f7c03885f30c95 0x4fc009833f01a2 0x1f9407d81d50282)) (q (w 0x5e437c87dd0f2e 0x115c39a877700ba 0x1c243f1807d0fc2 0xdcc2fd852b0d2e) (w 0x15ec1ce8acc849f 0x2282163c31f049a 0x1fb42f287df06de 0xf0a163c7e7058e)))) (q (q (q (w 0xf543ef836f1572 0xf3412782c70e26 0x1f43f084a1094a 0x5e438487e30df2) (w 0x10f4579407d80ba 0xcfc1e183c703aa 0x47c3ef80f706de 0x5e437e805d0df2)) (q (w 0x12941e684ab08fa 0x3de38487e300fa 0xf340f983c70a29 0x1ddc3248061094a) (w 0x3dc3f080f10fb2 0x47e03e87090fc6 0xd841ed81090bcd 0x5c0f9811f0e26))) (q (q (w 0x19242f1806308fe 0x12ac25280f70fc2 0x1ddc07887d900fa 0x1f8c3ee87970fca) (w 0x172031c1790e12 0xfea02ec063061a 0x1b6c02b40638586 0x3c636e885e80fb)) (q (w 0x1fc207bc1dd103d 0x228c2fb8435055e 0x5e62a68134823f 0x75627684eb122d) (w 0x6740cf819913a9 0x7ce1e6873e83bb 0x67c31a8b5316d1 0xb1e17d81dc849f))))) (q (q (q (q (w 0x1bdc2688b0d0e05 0x1ffc2838a07049e 0x77417e82c710d6 0x93c35c8836849f) (w 0x93e4358373123e 0x67427482ff0485 0x93c43381dd09da 0x262412d84068487)) (q (w 0x13ac19383230aea 0x77412184bd09da 0xc040ee424f8756 0xb1c3ac89c6858f) (w 0x92c0528abb15ce 0x2d0c4c48721047a 0x67c121824f106e 0x13ac0ce819909d2))) (q (q (w 0x90e0ee82fd0fce 0x22123c2470eb1 0x26573824702ea 0x1992125c2ff03b9) (w 0x29400481dd05fa 0x21ac17e87e70496 0x90c42a81dd03aa 0x67c0ce8199138e)) (q (w 0x774121885502c2 0x271c3ca80fe8013 0x6640cf816102e6 0x77417e87e7033a) (w 0x24a20eac24310aa 0x67c0ea816102ea 0x21540ee819d0332 0x2600488370486)))) (q (q (q (w 0x2410f88e9051d 0x67601a86828333 0x67e3c587750e49 0xe0a0bbc1770fe5) (w 0x166a0eac71f16d6 0x2ac3bd41dd88fa 0x15c1348a0c8157 0x19b4333879d09a2)) (q (w 0x110422588e2843f 0x6b448342438012 0x6743c487770ef2 0x20220cec0570bee) (w 0x244bb424b92f6 0x94452c424f94ee 0xb1e004832884a3 0x28ca16fc0091155))) (q (q (w 0x24093430d8012 0xc7600489b0824f 0x1372191c00911c5 0x2400643278012) (w 0xca60048aee801b 0x290a19dc0091565 0x2455843538012 0xe36004856e8713)) (q (w 0x29221cdc0090c31 0x243e843a78012 0xfd600483f48753 0x148a1a8c00906a1) (w 0x2438044078012 0x11b600489348883 0x16b2250c0091399 0x245d144d98012))))))) (q (q (q (q (q (q (w 0x13a600485d489bb 0xa3a275c0091599 0x2420a428f8012 0x13b600489fe882b) (w 0x28f228ac0091779 0x240e445238012 0x14be00489a48393 0x239a201c0090805)) (q (w 0x2402f456f8012 0x15d6004887c80bf 0x22021b1c00906c5 0x243e745858012) (w 0x149e00485268b2f 0x248a2ccc00914c1 0x2434045ad8012 0x20e00480828bab))) (q (q (w 0x17a22fcc0090d45 0x241de45e98012 0x17fe00488b6877b 0x11ba0ebc00903ad) (w 0x2420b446f8012 0x105e1d0885c8013 0x157c2f382ed166d 0x1bac13481030202)) (q (w 0x1482080c1a50356 0xa9c21a4619899e 0x18d60f185c48c5b 0x5bc3b180fd0cc1) (w 0x3d2329c2fd02d2 0x3ce1ca80f3069e 0x288a1a7c6c50909 0xc860c88a050642)))) (q (q (q (w 0x14f40f682fb0fe9 0x1f0a330c31b062e 0x14f2330c66105fe 0xc6c18b80a503da) (w 0x198440546638fea 0x1996575833a8cc3 0x27da333c2ff1015 0x20a336c3190636)) (q (w 0xa3a340c3b314ee 0x1f4336428f942a 0xecc550808280fb 0xc5c18a834e8cdb) (w 0xdec19e828e869f 0x20a41a78821051f 0x1a1633387c30cc2 0xc5c18e8a091049))) (q (q (w 0x20a419e83770632 0xdde34288230cc2 0x1f0c1bb834f1041 0xc0440543778cce) (w 0x208a1bbc3770efa 0x1f43fa46619412 0x6b43a284fc80fb 0xc5433387c30d0b)) (q (w 0xdde1bb88270636 0x209c18d83150d09 0xc6c18a89d88d0b 0x1c640af88248637) (w 0x1df41db888b00da 0x1b6235834f1242 0x1b21a7c2fb1015 0x20ac3e18317062a))))) (q (q (q (q (w 0xd3c03e406d86ee 0xecc223858480fb 0x20843e182a30d0a 0x198c414807d00da) (w 0x17a43304315869e 0x28d418d88270766 0x1f0c18c831700ae 0x20a403e806d1042)) (q (w 0xc54412834f0cc6 0xf9c18e406d8cce 0x3be07789aa80fb 0xc561d9830508dd) (w 0x1b43ee82fd1015 0xc5e1a9893680db 0xc6619e84470645 0x267409384670469))) (q (q (w 0x8fc1678559070a 0xa6c170840714be 0x76c18882a107e2 0x226400380050a0a) (w 0x8d624381c10766 0x17ec1ff86c313bd 0x18cc31b88a3023e 0x5ac2cf82b9044e)) (q (w 0x97417c8239060e 0x84411e83130b5e 0x6dc2bd81e30d3e 0xb1c1c682cf07f2) (w 0x8d42c884510cd6 0x14140ed85090346 0x6fc05280050766 0x3aa08fc4870382)))) (q (q (q (w 0xecc08f80eb8b82 0x47e24381c10a0a 0x8dc0dfc2cf0105 0x47c1d98471090e) (w 0x8d61d981be8423 0x6dc298831f0b05 0x297c13a85b90aba 0xecc11a80550ada)) (q (w 0x844243850503b6 0x9f40cd84ee836f 0xecc1818187040a 0x121c10881bd023e) (w 0x170417c411f836e 0x121c08f83b30566 0xecc0df82110a0a 0x10f42278326823f))) (q (q (w 0x47e1d98577023e 0xecc0cb82751575 0x297c0dc8280836f 0x6de1d9860f036e) (w 0x6e6038810d0281 0xeac29981ed0295 0x1e0c06b84a28297 0x84c59241bd8e82)) (q (w 0x4920dfc8d106f6 0x1cf2092c47912fe 0x84638d820582de 0x1302109c84f058d) (w 0x5a4393423586f6 0x976520813e847f 0x203a073c0e70859 0xd6214dc8111412)))))) (q (q (q (q (q (w 0xd8414d855704a2 0xe342ab856d0df6 0xa94075811f0766 0x121c22281c10816) (w 0x164404184dd0a0a 0xd0c44c812f0cd6 0x15dc19340eb8766 0x6da0e0c3b30842)) (q (w 0x2df2128c2811166 0x80412884ef032e 0x20c18f82cf073a 0x3ac0e0804d0766) (w 0x155c026839d173a 0x3ac0e080830766 0xa64040896a84a3 0x29c05188890cae))) (q (q (w 0x340db81df03c2 0xecc4f3811f09de 0x20615c82fd014a 0x1ec11688f10989) (w 0xa7414f8105101a 0x9d44c782f90346 0xc2c15c8081032e 0x2942ab825105fa)) (q (w 0xe8c56980470066 0x8040fe82030ada 0x7040c4805100aa 0xb3c0f1832501d6) (w 0x32019c3b30106 0x361d98aa30b72 0x34238843d07e1 0x2c10081fd0406)))) (q (q (q (w 0xecc04182cf01d6 0x654508400d8066 0x183c13c82370386 0x9fc2ee86ad0542) (w 0xcc00681890842 0xecc04182cf01d6 0x13644168500801b 0x20c167800d0b3a)) (q (w 0x2c82006c3b301d6 0xce03682230082 0x1072023c0cf07e9 0x119c1ad40558a22) (w 0x6e459084808103 0x129425585fb07a2 0x295a051c06d06e6 0xe941db85eb07a2))) (q (q (w 0xdcc07f867f01b6 0x1934156410580da 0x1fe2b7807e836f 0x3ac0168343090d) (w 0x3ae17d881a805b 0x220a0dcc2fd1035 0x6a436782c108ae 0x36c01e85e70bde)) (q (w 0x12e43a584a30f5a 0x17ec2fb82f105da 0xdcc02b84df0c16 0x21a43da80a904d2) (w 0x201408d878d01f6 0x21d408a876b0242 0x2a603681b90fda 0x17fc46d83a103b1))))) (q (q (q (q (w 0x2ec28080cd09b6 0x2a403080c30182 0x46c3c680fb017e 0x1b8c52a87028153) (w 0x1e341b985fb0f5a 0x4543b58121100a 0x2a640d80a90236 0x24441822f10b5)) (q (w 0x10e4163847d08a6 0x2f43a5835b0b3e 0x11dc4d584d901ba 0x6e43f684230152) (w 0x2c1ae839a8177 0x2f606280a9000e 0x21a43da84910f19 0x206a060c06d100a))) (q (q (w 0x9a406080c38602 0x2ec05281b90fda 0x2a420f8a1910f6 0xbfc40d40bb900a) (w 0x14b205dc0eb0176 0x29420f839b019e 0x2a418383050f1a 0x21ea060c0bb107a)) (q (w 0x27b41cd40c589a2 0x46e20f80a90016 0x1d8440d823f0ed5 0x1e343a580d709e6) (w 0x4863f683730bf6 0x206c2d8816f0e4d 0x48406380cb12a2 0x2a41b985fb0236)))) (q (q (q (w 0x30440280bb107a 0x2a620f80bd0f1a 0x166036806700b1 0x32033c0c30151) (w 0x1b448740a981ca 0x30603685ec817b 0x17c2001c06d0005 0x1b42f940c380da)) (q (w 0x32e0368958818f 0x17aa072c06d0bcd 0x1b428b411b80da 0x6a603687d28243) (w 0x1dca0dcc06d0aa5 0x1b458941c180da 0x77e0368b148387 0x15aa0f0c06d0659))) (q (q (w 0x1b45a841fd80da 0x80e0368b208403 0x2ca2117c06d07d9 0x1b44f4423780da) (w 0x946036848c847f 0x9ca088c06d0221 0x1b43d7427380da 0x9e603683da84eb)) (q (w 0x9ba13fc06d0c95 0x1b4264426f80da 0xa7603682ea8537 0x125a14fc06d0921) (w 0x1b408042a180da 0x1b603680f28203 0x14e230805308b9 0x1762079c2fd1315)))))))) (q (q (q (q (q (q (q (w 0x18a453142ad826e 0x1d6c01a87ac8567 0xdf426040358fe6 0xbae1be835085c3) (w 0xb84025837d111d 0x247c1c188108623 0x3ec3f982db0cba 0xbf40bb852f08fa)) (q (w 0x10e41ad825f079a 0x12c1e383a1058e 0x45c4e9831106fa 0xa9418583030016) (w 0x10bc1d342db85c2 0x13da0ccc33d0332 0x264442e8509029e 0x1dec0a0859908f2))) (q (q (w 0xdcc02b85fb146a 0x184025808b077e 0x66451482db05fa 0x2042170c32b06fa) (w 0xbf41b9891f052e 0xa1c1e38311879a 0xc441e1431b86fa 0xdf418d82e1028e)) (q (w 0x66426641478606 0x17e16d814700be 0x152c1e682210875 0x17ec2a381d90f5a) (w 0x19bc1b989931032 0x1d6c17e85070b8a 0x29440d87f30ef6 0x5dc02f837d0612)))) (q (q (q (w 0x12c02880fb05fa 0xbf401a405f823a 0xbf4030808b0ef6 0x51e07e85c48117) (w 0x17e02f808b05d5 0x166419a83570785 0x17e181805f06fa 0x3ec3f985d30fb5)) (q (w 0x17c17f830502ee 0x15cc11d408b822e 0x65c0cd81c70ac2 0x12bc2a384310502) (w 0x11bc29783a109b6 0x14408b808b0c12 0xf1c447800b000a 0x2341be8a37060a))) (q (q (w 0x2341be835100be 0xf0c1ab8362800b 0x11ec21e82eb06fa 0x28542cb408b86fa) (w 0x12c028837d0a8e 0x272c3a840518116 0x7e4391408d8f06 0x2344a38725095a)) (q (w 0xf3423783730bf6 0xf2c14383c70656 0x3ec02f837d164e 0x474091804b022e) (w 0x29402884db0116 0x1bac38a4197800a 0x5044a389410e4a 0x66605283730bf6))))) (q (q (q (q (w 0x48c07d805f08de 0x1402884db0116 0x71e26d846e8337 0x17c045812300a2) (w 0x45c07d805a8477 0x22c09180990bfa 0x14052805100be 0x14344f781f880b7)) (q (w 0x1e6c36c81ad018e 0x45e37588051002 0x45c3a4816f1031 0x5c02d80d901ae) (w 0x128c2fd8a350282 0x66c11d837300ae 0x29407d80390756 0x48c0288197000a))) (q (q (w 0x11ba01cc05f0116 0x1ddc3c587790dd6 0x17c028803909b6 0x48c07d8005014a) (w 0x1712002c08b023a 0x2aa43ab87d905ea 0x28dc0024039814a 0x161be808b0096)) (q (w 0x6340028b231759 0x31a025c97f000a 0xa9423b405180e2 0x17e07280ca80b7) (w 0x85a045c0930751 0x24e1f48557098e 0x1a72065c16b0531 0x293440c411786ce)))) (q (q (q (w 0x2104161873c823b 0x65e07285ee8247 0x1afa0cdc37b0095 0x1bf42ff421787a6) (w 0xa0627a85888477 0xb6e28e85950671 0x166a170c1650ebd 0x19fc1e783a50722)) (q (w 0x34406142eb86e6 0x203c08787f281a3 0xc4611180a4860b 0x1dba18dc0d70a59) (w 0x37c3a0431f81ba 0x39427385ee81bf 0x9a40f281eb0b12 0x262072c68f0302))) (q (q (w 0x19c2191c9091502 0x33c15743278236 0x2d145a78588865b 0x90e12183f4866b) (w 0xb1a19cc4210e59 0x18042e9434f927e 0xd5e04480a486a7 0xd6628587cb1021)) (q (w 0x292066c0dd0199 0xa1417440dd849a 0xba62208444850b 0x17bc3158b4503e9) (w 0xf417882030186 0x36430585d30506 0x12d43d680fd01b6 0x1ec44018b7904d2)))))) (q (q (q (q (q (w 0x1e2c17e87eb10ca 0x17f4327861702b6 0xbec22b887f0132 0xa0e205858a83eb) (w 0x16a178c2fb1005 0x2dcc3b4846f0232 0x46625586c108fa 0xbec237816f0c8d)) (q (w 0xbfc05283730bf6 0x136c0fa815b05fa 0xd9e05185e286c7 0x1841b7861f1095) (w 0x20ec121893705be 0x1e2c25285e5079a 0x17ec401836302b6 0x13fc562437786e6))) (q (q (w 0x182407d8ae90946 0x4645b982a500b6 0x129425583cd08fa 0x7d40ad878b05fa) (w 0xbec1bb887b06c6 0x56e03b81b88233 0xb0c252890b0589 0xf343c38b7283eb)) (q (w 0x183434b83eb052e 0x2443c580d70286 0xe642c2806107ae 0x1fac19e833b0892) (w 0xbfc08c874905fa 0xa5e180878a8123 0x1d2417d880302b2 0xbf442587eb0232)))) (q (q (q (w 0x9a406b82b0858b 0xc04401846f0f16 0xb1404c864f05f6 0x24426d8873035a) (w 0x4643a482fd0fd6 0xa5a048c2ff014a 0x1fac1b985fb13d6 0x20ec08c874905fa)) (q (w 0x24617f80a50122 0x1a5c37f85cb07d5 0x1844306825d1146 0x6dc33d813f047e) (w 0x67a0dbc0d70586 0x54036419f82d2 0x3d415782cb07d6 0x183430385f70d2e))) (q (q (w 0x42c0cf82c30c22 0x29443287b1036e 0x1da4048887f05fe 0xbf43f5878b01ae) (w 0x55417881190e92 0x7e200ac6c10ed2 0x14f2036c0190036 0x2042048c0410086)) (q (w 0x22c41f540ab8156 0x466061862481eb 0x229c42141558366 0x1c4085813c833f) (w 0xb040d986230236 0x193c13489cf0562 0x3ec31c411b8132 0x16fc46086ce827b))))) (q (q (q (q (w 0x19c33441b38a12 0x6040bf822c80cf 0x8fe03084c4836f 0x1c5a12ec8cf0b35) (w 0xa4c23242978ba2 0x135406386a8858b 0xbc62de886e8597 0xd8e2cd83af06c9)) (q (w 0x1f621bbc3090621 0xdf63fd87fd0146 0xe21480030821 0x11a1c2c0cf0019) (w 0x11e2f1864900c2 0x9c613882010c81 0x132a1c6c1870c41 0x68c0d9439188fa))) (q (q (w 0x17ba0d9c6210b1e 0x18431c439b8406 0x28dc1bf8b98873b 0x1f21bfcb9b07ea) (w 0x18418c407d867a 0xd9c1a243a38c92 0x28b430b87db0462 0x4dc406809906ee)) (q (w 0xc1440788130f3e 0xe7412142318fe6 0x11e023880e868b 0x1fca1b3c2310fe6) (w 0x123c1c1439d8746 0x30c3154383879e 0x183c4f085a88747 0xb428082b706ba)))) (q (q (q (w 0x4f215bc3b3001a 0x115428a8061079a 0x8ec19e837f126e 0x38c23c413d86f6) (w 0x38e406822301f6 0x22343ad84550711 0x8ee3f987db04d2 0x19640f18b330425)) (q (w 0x8ec23984130b42 0x1f6c134881f06ce 0x38c3c980ab0fe6 0x38e4088367026e) (w 0x7c0dc86730665 0x19fc53a84850427 0x14b429583730d2e 0x8ee406879f0446))) (q (q (w 0x8ec3c982df0155 0x4dc071836106ea 0x207c3f9836709e2 0x38e1b3866d1022) (w 0x38c40d85e51021 0xadc1b340e3901a 0x2044147813c8477 0xd1209ec36701c6)) (q (w 0x115428a83cd01f6 0x2ac1bd833d126e 0x38c4088137027a 0x1a44497413d86ce) (w 0xac2f483510682 0xdec002813d0766 0x2b52071c36701c6 0x84a09ec52f08da))))))) (q (q (q (q (q (q (w 0xd841d284850692 0x3ec24e867f08f2 0x14b4111803506e6 0xd9c2788137137e) (w 0x20343f9879f01c6 0x12740bb8524806b 0x241439c421388fa 0x454097892e856f)) (q (w 0x133c4a184770702 0x1c142c4840b0eb6 0x17f410985a1138a 0x15c04c86ef0db6) (w 0x207c1b380e30a56 0x1e4c3f987db04d2 0x8ec01ac035014a 0xd9c01a83b308de))) (q (q (w 0x6d201ac0e300fa 0x760e5801d0232 0x38e27184e51369 0x41c47d801d1381) (w 0xddc4df852d0216 0x13c409b82a30f26 0x2644a9880d0f3e 0x1b3c0e7876c803b)) (q (w 0x9fc3138b1d086a 0x9a42d08427053e 0x15c2fb801d0fb6 0x14ac34b86df0dde) (w 0x1fcc40f8819101a 0x13c401a879f1026 0x39c0c341199022 0x39e2d980050c42)))) (q (q (q (w 0xf343c341b587ae 0x6cc11c84a505be 0x46401a83d706ce 0x1f6c408881f0fe6) (w 0x10b41c582388397 0x1f6c40f80050366 0x4640da81ca8367 0x29208cc03506ce)) (q (w 0x2e6453141b5853e 0x72e00282a501ce 0x11f402dc0fb00b5 0x33c0e7c4ab0946) (w 0x135a11dc2a514c6 0xbc2c986f3031a 0x33c07a8020805f 0xbc23e8389127e))) (q (q (w 0x50a017c2a50f82 0x133c17c40f581b6 0x109c2a8859f0a72 0x22143ad42f983d2) (w 0xd9c08c802f02ee 0x20643f981ed1022 0x4dc4df880d006a 0xd9c08c81cb0f26)) (q (w 0x3fc0ad84a2805f 0x36c06c80c682b7 0xd1613f833382b6 0x1e7c23784cf022e) (w 0x1f6c40c87f31026 0x1a5c40689f1141e 0xd41b381190a56 0x8ea017c02f1022))))) (q (q (q (q (w 0xd9c01788110232 0x50c06582ac805f 0x32e1b985fb026e 0xd43f9801d1031) (w 0xf5c0738366803b 0x177a08bc01d006a 0x72c00e41198c32 0xada00ec367022e)) (q (w 0x45e07e84f30b62 0x59c0b58795052d 0x1fcc01781170eb6 0xdcc2fd87db101a) (w 0x167c1074117803a 0x5dc2eb887108fa 0x72e2a687f30eb6 0x1aa423c81a1100d))) (q (q (w 0x56e251815b01f6 0x83e00485230c11 0x29453d81b3125d 0x141eb8269053e) (w 0x204c3cf8367022e 0x1f6c01a88190fe6 0xd9c08b820f003a 0x21142f7401d805e)) (q (w 0x17a2017c10f046e 0x16b208bc4cd0612 0x154429c41b381f6 0x26c0ef41e983d2) (w 0xa5e1b8830c8137 0x19420cdc49d0335 0xb5410584a30736 0x2a1c29b8135008a)))) (q (q (q (w 0xade1488057146a 0x128c0c780d501a1 0xadc02282d50416 0x28d45438537026a) (w 0x11d2068c29100ae 0x78c407830512f2 0x150c2a2836106f6 0xade1b986af0fe6)) (q (w 0x102c169839108ed 0x1b6c2d084a90b12 0x7fa186c0fb00ae 0x130c232847d05a6) (w 0x1f6a0ffc0fb0b42 0x31c199801310ee 0x152c15b880d04fe 0x42c083830d03fe))) (q (q (w 0x1fcc409879f099a 0x14ac3778697103e 0xc3600e80570db6 0x45c406805104fd) (w 0x162405882690fb6 0x1fcc409879f0952 0x1b6c29586970b42 0x1072028c01700ae)) (q (w 0x123c24582f30382 0x1e7c26184651202 0x1bbc36f85a10fe6 0x9b406341178a56) (w 0x203423a827f00e2 0x152c2a282b703c6 0x50400b8051022e 0x1a54407830d0946)))))) (q (q (q (q (q (w 0x1fcc409879f099a 0x14ac34b881f102e 0x14600e83730bf6 0x1ac1d283cd0ad1) (w 0x1c5c1b0837b101a 0x7fc0b584790a96 0xc1407e82130eb6 0x1bbc40f87f301f6)) (q (w 0x1b6c1b9867f0a56 0xf1a109c01d00ae 0x5ac51683f30392 0x4dc40781b10eb6) (w 0x1abc29586ef0fe6 0x50403080990bfa 0x1bb20e4c3730bf6 0x9340b5857b02ee))) (q (q (w 0x16c40528717080a 0x50409b880d137e 0x9b41f981d884db 0x84c0a080610392) (w 0x207c2d080511022 0xdcc2fd852b0dde 0x144259881a80a3 0x7440f85a1102e)) (q (w 0x107424581c080a3 0x1e7c08b854f07d6 0x109c36f8697102e 0x99429586ef0b42) (w 0x10a415041178fe6 0x43c07e82d30996 0xc2457e80a48383 0x2843ad816b0e2e)))) (q (q (q (w 0x72640c87f3101e 0x50409b89bf0f25 0x17f435781c9117a 0x50403088110132) (w 0x206437081170382 0x15c51a86df00aa 0x16040a784a9102e 0x14ac37785a100a2)) (q (w 0x17ec40987f3103e 0x34208bc01d06e6 0x206c07b8b390a9a 0x1440a78819022e) (w 0x14ac4f886df141e 0x205c3f988130f3e 0x14640f85a1003a 0x1362068c4a10791))) (q (q (w 0x25b41634117819e 0x227c3a3844b0ade 0x7063f4872301ae 0xa94076818b0a01) (w 0x217a076c5df000a 0xeb20c5c883042e 0x4c06341c9879a 0xf1a009c6c904fe)) (q (w 0x99620a8213852e 0x84e20a80610425 0xfcc1aa817d050d 0xdcc357836282fb) (w 0x1a1a136c80d0c92 0xa1e241892511f2 0x197c11880cf04c9 0x1442f1864900c2))))) (q (q (q (q (w 0xa118c80f0fe6 0x1b5450d80710162 0x2064182879f101a 0x203c2f18649002e) (w 0xe1b986af0fe6 0x1d6c200809f1195 0x142c050854d094e 0x2044001817d1036)) (q (w 0x1bbc35785fd128a 0xdcc04c80610d96 0x8c440c86490a56 0x207c3f98051101e) (w 0x1f6a001c01d102e 0x41c13f80130666 0x1fcc409879f0216 0x1f6a009c52b0d2e))) (q (q (w 0x2940388309068a 0x17ec00982230282 0x1e7c29583730d2e 0x7440f87f31026) (w 0x8c640688110027 0xef42198339125d 0x99601585ad000a 0x12842b784090c11)) (q (w 0x4dc1bd81d904ca 0x14411882978056 0x14427442318006 0x28e2118c2310006) (w 0xac1d581d904ca 0x3b6076846e84cb 0x1440018013101a 0x4e118801d09b6)))) (q (q (q (w 0x3f423b849d0eb5 0xa94237837701f6 0x2044076880d0fe6 0xc11884db0026) (w 0x10fa001c01d00a2 0x20a009c3650d26 0x1b1c071401d849e 0x20e39f87f880a3)) (q (w 0x3d2071ca6f0fed 0x155c19d407780ee 0x6e413f40ed8af6 0x3b620180ec81eb) (w 0x3b2118c0e30105 0x6ec23c40ed849a 0x1334550833a849b 0xade1b084848543))) (q (q (w 0x6040c285210f61 0x182407481a685a7 0xcec20b830f1586 0xecc22982a50a3a) (w 0x1b3433e40e988de 0x69e1b985fb02da 0x69c3ef80f30fb1 0x69e17e83730bf6)) (q (w 0x5560e6817f02a9 0x273c1588071020e 0x1b3406580ff0946 0x15c2fb826909e2) (w 0x32e1b985fb00ee 0x1b34251816d129d 0x2572065c0cb026e 0x1b343fb80ff00d6))))))))) (q (q (q (q (q (q (q (q (w 0x17ec079406b8196 0x1ac3ef87d906e6 0xa6405f406b85fa 0x2423b817501f6) (w 0xbfc0528137054a 0x1cda004c1a700d6 0x1d02035c0d708ae 0x2fe22b89df0d2a)) (q (w 0x20c4065c52d0e05 0x32c3fb40f38bc6 0x186c38140f381e6 0x2d7c5c584c4834f) (w 0x4a417f80a500f6 0xdcc2fd8137034e 0x20c434a8832834f 0x1fda0d3c009034e))) (q (q (w 0x69c3cd87f906fa 0x3ce00482fd01e6 0x69e06b82fd017d 0x21620e6c16f0e6d) (w 0xb7c25f82ff036a 0x102c3b1893f0712 0x214c3d589c50e0a 0x6d63fd80cf04d2)) (q (w 0x128c01081070235 0x1b6c2fe8077036a 0x15c04c86450bf6 0x1fec3d5826906e6) (w 0x13c409b82fd10be 0xa6a08dc0f30012 0x694106824900a2 0xdb42af89c111f6)))) (q (q (q (w 0x42c33c863b020a 0x88c17581b9046e 0x146381807b036e 0x9a404c812912a6) (w 0x36c06c846309e2 0x8b4284862c820b 0xf340718041150a 0x9fc2d08275018e)) (q (w 0x88c53a879b0ffa 0x1c5417f80a50b9e 0x1a5c36f867f12a6 0x14ac1b980990252) (w 0x202406d80d9026e 0x32c079811b020a 0x79410085a281c7 0x17ec30581410dd6))) (q (q (w 0x17dc5a286db06e6 0x253a082c26900ae 0xbfc052810502ca 0x4dc06c80d70e7a) (w 0x1fdc41a884109e2 0x48a082c0e30f46 0x128c22e894f02ca 0x38c3fb8269020a)) (q (w 0xbfc18840e3826e 0x38c07984d901f6 0x2e342554105819e 0x41441980110237) (w 0xa9426c84450686 0x3cc0718009019e 0x20ca082c0cb0023 0x38c0088105039e))))) (q (q (q (q (w 0x1d02008c0f30012 0x9a402840e388ae 0x2644a9846309e2 0x4a41b985fb00ee) (w 0x1445d4873680a3 0x36406b80e30252 0x14600880f30012 0x273c08381550561)) (q (w 0x144065407784d2 0x35c22b873c80a3 0x645c880768197 0x128c158803b129e) (w 0x1fdc13480cb01fe 0x4dc02b85f700a2 0x1d2a00cc01109e2 0xcac1908741076a))) (q (q (w 0xcec2228ac308ae 0x33c1c280d7054a 0x29403d82fd0012 0x6400880f305fe) (w 0xbfc052807b01fe 0x1465c882ac8033 0x29400c80cb01fe 0x4609b801105fe)) (q (w 0x29412a87ad0dcd 0x4dc094871305fe 0xbf41b985fb0fbe 0xbf400487e30fb2) (w 0x5944ef40098022 0xfd403082fd0c92 0xf8402f4011819e 0x1fe438a810d08fe)))) (q (q (q (w 0x36c06c80890022 0x102c02b86db15ca 0x1294255839514c6 0x504262816d033e) (w 0xfd403083730bf6 0x25a008c009019e 0xbc4262801102d2 0xdcc00586df0bf6)) (q (w 0x4dc15984250a56 0x2406783f500c2 0x460c6838c8017 0x494394819511dd) (w 0x17fc2988515062e 0xcdc147837b1276 0x226401483d7110e 0x2c002842d0022))) (q (q (w 0x4dc067833d07ea 0xb8c0cf400b8012 0x18419e83190792 0x2400cc0ff0946) (w 0xfdc5cd40298016 0xc641e4871f07ae 0xcf4030806913ca 0x1b4c252407781fe)) (q (w 0x29403b808981fe 0x1de004833d05fe 0xa204bc33d0111 0x1cda005c00b00ee) (w 0x115c03089df0c3e 0xa606780d707ea 0x17ec00482fd0032 0x1e1a03bc00b06e6)))))) (q (q (q (q (q (w 0x113c19d80e305c6 0x1dc005800901ae 0x13c422486d681c7 0x16b41eb871101e7) (w 0x3fc251806101f6 0x24005807701c6 0x1d5c07e80388017 0xbf4005805c8073)) (q (w 0xd0446280108017 0x1a340008361014a 0x1fac030840b0842 0x341fa8a630fc2) (w 0x13c4067833d004a 0xbf43ec800b0012 0x942f187e08003 0xbf43ec800b0002))) (q (q (w 0xc7c4e180528003 0x14000823b10be 0xa9453180cf041e 0x292008c0090016) (w 0x1ea404588990af2 0x10841b0804f0c92 0x298c00a893700c2 0x33c1c283cd07ea)) (q (w 0x11a404b84a5141e 0x13e00480110016 0x18422886491085 0x33c06b83f501be) (w 0x44000804f0032 0x1a543fc40198012 0x14e00c8011009f 0x1fec18c816d047d)))) (q (q (q (w 0x641b985fb00a6 0x3ba008c0090022 0x115c0798a63004e 0xbf4229833b054a) (w 0x440058009026e 0x3fc2fd80288017 0xcec1cc806106e6 0xbf4000800b067a)) (q (w 0x642000c0090022 0x2617e83d705fe 0x1fac3f68aa90a41 0x5442c400b93ea) (w 0x6b4430829e8023 0x9a43758b4702fe 0x17dc0f6800b002b 0xbf404c895300ae))) (q (q (w 0xe2005c0110002 0x1fb4449871302d2 0x254c052801103da 0xa6a00cc2fd0132) (w 0x904117402790c2 0x2c2374039848a 0x417e84db014a 0x1e9c422829a8017)) (q (w 0x13e2029c10f12d6 0x9c01c84e309c2 0x16ec0c18057146a 0x1a54426402783da) (w 0xaa4037802710b6 0x128c31e814101b6 0x641b985fb00a6 0x2c05280110002))))) (q (q (q (q (w 0x1624215840e8017 0x3c425540198b1a 0xa542f780bf15b6 0x7c42c4820309ce) (w 0x9a430584d10416 0x15c36d8a350ba6 0x2a013c4a301ae 0x1a54424400b85fe)) (q (w 0x1f5c22b874a80a7 0xbac0dc867906da 0x36c06b80cb036e 0x254c1b9867f0272) (w 0xac203bc10b0132 0x62a045c52d14d6 0xafc14988410506 0x1b3c0f281d10d1e))) (q (q (w 0x134c0d6845b0b86 0x1dc35486890032 0x41c09c81b70372 0x254c36d85330216) (w 0x22c06d84630132 0x9a400584cd0bd2 0xbfc05280570bee 0x84203bc2fd0002)) (q (w 0x35c03b8223128e 0x2c17e85e90116 0x17dc1b985fb014a 0x426682ff00ae) (w 0x5bc4ef407784d2 0x269c12382b10e3a 0xbf408788af12d6 0x402b85f7014a)))) (q (q (q (w 0x2d142f7409784d2 0x1e8205fc8351082 0x220c42883d906d6 0x37c5a280e481bf) (w 0x1b3c33b8291034e 0x79411282210182 0x36406d806f0302 0x128c0a085d30c16)) (q (w 0x9a403b80970446 0x14ac052800b0a66 0x17dc1b986af0bf6 0x1de17f80570db6) (w 0xe616b803911d9 0x22c41c8835107a 0x14b403080750b5a 0x3ec085811701fe))) (q (q (w 0x2644a980570bee 0x12fc16f873c812f 0xa94255847d11b6 0x25c11184a301ae) (w 0xafc22b8b84812f 0x79412282ab005e 0x277c22d85c305ae 0x15c2fb813901b6)) (q (w 0xbf400089a7115e 0xe2017c10f0f4e 0xbc07f82b100ea 0x22bc4b589a7108a) (w 0x17dc17e810f0216 0x404c895300ae 0xe634a8830805f 0xe2060c1850595))))))) (q (q (q (q (q (q (w 0x6b431840df8446 0x37c0e080e385d2 0x36c030806f0182 0x128c0a080cf01b2) (w 0x1dc04b802f128e 0x294005853305fa 0x15c51a83730bf6 0x1c7a005c00105fe)) (q (w 0x216c123802f8ca6 0x2c00080a510ae 0xbf402e400b85fe 0x1de012800e80bb) (w 0x1f8204bc2fd0049 0x25c06fc2fd0262 0x52005c00b00ba 0x254c02b85f703da))) (q (q (w 0x212200ac0010132 0x3ec09c811708b6 0x174237868280bb 0x7b426d82fd021e) (w 0x5400083730bf6 0x1a2c4c64097814a 0xea411e844b0656 0x1842dd870705d2)) (q (w 0x1c8c38d80cf01ae 0x251c25181410552 0x7b404b863d0446 0x15c51a83730bf6) (w 0x282a04bc0a50002 0x8409b82fd08de 0x43c02e83730bf6 0x8600081ed002a)))) (q (q (q (w 0xfdc4b1854b0d61 0x7b4087805d0042 0x8612d80150002 0x20c427d832b05d1) (w 0x9240e986951092 0x16ec237863b041a 0x33c030806f0406 0x128c0a081830552)) (q (w 0x8431e82230cde 0x28d400a8097013a 0xbf41b980570bf6 0x7b400084db0ac6) (w 0x5144a04021814a 0xbf44e088f704aa 0xda204bc0a5026e 0x42c0dc867904fe))) (q (q (w 0x1a5c3cb87e5021e 0x1fa409a83930a56 0x27600082fd03da 0x88c0cc812b0fbd) (w 0x254c04b81af013a 0x26429e854b146a 0x7b44fa813500ae 0x401087e9014a)) (q (w 0xbf403b409785fa 0x50203bc0970042 0x17ec057828d04e2 0xdcc31e866f0946) (w 0x1e5c04b8077013b 0x4417f80a50042 0x12aa010c00b05fa 0xa4c2c5840f0852))))) (q (q (q (q (w 0x1b3c0f281d1031e 0x134c0d6845b0b86 0x1aa4344801909c2 0x4e40db81b90186) (w 0x42c087826901b6 0x15c36d85f7020e 0x269a03bc09912a6 0x29404582b10bd2)) (q (w 0x43c02b85f700ee 0x9a426680a50a66 0x69c2f480ca80ef 0x133417e80770446) (w 0x401082ff014a 0x13ec3dc84fc8117 0x17a417480530656 0x8943678291017e))) (q (q (w 0x7940a0820300c2 0x17dc51a818103d6 0x15c30585d30bf6 0x88c13484cd06e6) (w 0x36c06c80cf014a 0x8417f80770116 0x1dc25182fd0002 0x417f802105fa)) (q (w 0x63c15f8b4080ef 0x17dc51a82ab150e 0xb5c0f286b700ae 0x17410180c30182) (w 0x269c3d38849108a 0x3ec087810b022e 0xe202ec0db01b2 0x28d4111805301c6)))) (q (q (q (w 0x17ec0a0806100ae 0x24c19d403986e6 0x29411180cb00a7 0x182429f886c8117) (w 0x12ac252847d079a 0x25e23782a5127e 0x1bc060808b0072 0xbf41b985fb0282)) (q (w 0x36c06c80cf0a66 0x17401cc0a50002 0x14cc2b1800105fa 0x51427c405d814a) (w 0x22bc50589a70e3a 0x4dc2d680508117 0x30404580ff00c2 0x3fc51a807500d2))) (q (q (w 0x409b82fd00ae 0x41c07d852d0a66 0x174052810f0216 0x2c01082ff00ee) (w 0x2c03b805d0946 0x150a028c2ff0042 0x6e42a5801f056e 0x1fc202ec27f03fe)) (q (w 0x1f7c296805d0542 0x1e5c3f2800f0bd2 0x133429586ef0d2e 0x15c36d83730cfe) (w 0x1d4c1e3400f814a 0x1842f483f70fc2 0x251c0a087df0e26 0x17ec357800f0446)))))) (q (q (q (q (q (w 0x3e05284cd06e6 0x144007802501bd 0xbf4000800b05fe 0x54052400b8042) (w 0xbf43f1801105fe 0x17bc2a582c4801f 0x79436781d10a8a 0x17dc2e181e305aa)) (q (w 0x28c410181fd0dde 0xc8c484852b00ae 0x67c17f80a50bd2 0x1eac42981370216) (w 0x9a400084cd10ae 0x2c00782fd0fc6 0x6f417a8b7a801f 0x4dc134800f09be))) (q (q (w 0x3e00582fd0fc6 0xbfc07f88eb0149 0x67c08b80fd0ec6 0x3e00580fb001e) (w 0x2942fd8947005d 0x3c00582ff06e6 0x36419383308017 0x98c05e400f81b6)) (q (w 0x3fc158807504d6 0x1ac00ac0570bee 0x1b44287880902f2 0x28d440187fd0db2) (w 0xbf43ec81ad00ae 0x732010c0011002 0x2004123871501ae 0x29417e87d90002)))) (q (q (q (w 0x96005880505fe 0x1bc017c28b04e5 0x3fc15882af00ea 0x6b401080250946) (w 0x1f6440082ff014a 0x417e80570bee 0x13a010c00b100a 0xbf43fd84db08de)) (q (w 0xaba027c00b0002 0x4340cc402f805e 0x1e6c1d58b43001e 0x1fda028c2fd0fb2) (w 0x1e6c3fe80510146 0x142410e80210ff6 0x1f640d682dd0696 0x15c51a86d91002))) (q (q (w 0x2c000804f05fa 0x3c048819880a3 0x200c3cd83ab1686 0xd2c284821d151a) (w 0x20043ec81ad05ba 0xbf402b8a350db2 0x94434c405d8002 0x444063863b0492)) (q (w 0x2440f3803303a6 0x173c111845b0b86 0xd2c028805d0fee 0x4dc0d686d905ba) (w 0x1fec400879b0ffa 0x158c02b8a351006 0x40278a8d0042 0x2c3ec80d901b6))))) (q (q (q (q (w 0x1c52019c70305fa 0x173c03485091686 0x409b82fd0db2 0x13c01980ff0e06) (w 0x840058057146a 0xcac22b824a8043 0x15d43ce4033888a 0xa94210823100fe)) (q (w 0x6b412387150066 0x15c51a88051002 0x1f6406b87370896 0x843fd8703019e) (w 0xce00082fd0016 0x6b403a802f0561 0xee381802f8076 0x17dc01984a301fe))) (q (q (w 0x1f64000880100ae 0x23a019c00b05fa 0x1fe402082090352 0x4e408b845b0b86) (w 0xbfc052803901f6 0x4400879b01b6 0x2c3fd82fd0fb2 0xce01980210a66)) (q (w 0x128c07f85f70075 0x1f64000880100ae 0xce01982fd0016 0x10410480c3011d) (w 0x36c09c845b0b86 0x10c3eb403981b2 0x67201dc0710282 0x19f417f80a502d2)))) (q (q (q (w 0xcc01081370b5a 0x18407d83730bf6 0xbf401284a301fe 0x173c38140438002) (w 0x4dc01280ff0086 0x1bc48140258016 0x1fe40a0838f0f42 0xbfc05285e90072)) (q (w 0x1fec400879b0756 0xcc26680210a66 0x41b986af0bf6 0x2c3ec80d901b6) (w 0xe4111403385fa 0xcc3fb82ff014a 0x1f6400088010f36 0x8429982fd0016))) (q (q (w 0x142453483c88043 0x1a438a8b4307ee 0xbfc05281ad0b9e 0x28d401080ff00c2) (w 0x4400813700ae 0x9417e800b0fb2 0x4fc01781428003 0x2005c6170c9e)) (q (w 0xbf43ec80218d9a 0xbe0b68000804b 0xbc00081750045 0x1d5c4a087ac8047) (w 0x5b401180250042 0xdcc2fd80a502ea 0x600082fd05fe 0x2141e681dd1645)))))))) (q (q (q (q (q (q (w 0x236a010c9e51276 0x13342c6840b062e 0x182c0f18549099e 0x1de402b86db04d2) (w 0x13443ae402386f6 0x2472012c7890bc2 0xbf40e3402f8002 0x2a3c04f845a8067)) (q (w 0x12c4402404383da 0x1e32027c7f90e2a 0x1463c0870b0962 0x1e1c1b783a10c11) (w 0x9a4012855e80bb 0x11a450780570db6 0x41808782804b 0x1e0c2f2878c80d7))) (q (q (w 0x31a038c0010efe 0xac44ec8267065e 0x25c23780cf099e 0x2643278073035a) (w 0x247413f8057146a 0x1dfc3bc87710f0a 0xdcc48f82b90f12 0x1de000830105fa)) (q (w 0xcec13b84bb097d 0x133c27c85090c26 0x28d403b846f054a 0x1e240d682fd00ae) (w 0x448e83010572 0x1dc34a878080ef 0x4180878300e2 0x11e407d802280ef)))) (q (q (q (w 0x1332011c37b0002 0xdec01181bb062e 0x114206867480ff 0x1d54305838f07be) (w 0x1d44565857112ea 0x1161b986af0f0a 0x247c022816900a1 0x1de429983ab06e6)) (q (w 0x43c0878d0f06 0x3ca022c30100fe 0x124c2eb407f88a6 0xe1c52d891c810b) (w 0x16d4042875102d2 0x1e0c29586cb0dde 0xc0402280010ef2 0x22e2a68084808b))) (q (q (w 0x116180804500e1 0x14423e837b0c11 0x1b043a8816904ba 0x247c022800100e2) (w 0x1c6035830106e6 0x1d440b4846f00a1 0xbf43bc878d0116 0x2c3448e40518002)) (q (w 0x1bbc5078051099e 0xdcc2958469123e 0xc04000878d0ef2 0x1ac0388011008a) (w 0x2345128084808b 0x1bbc12d81690ea2 0x18c3c840518a56 0x8c3bf40718e5e))))) (q (q (q (q (w 0x12ac094878108fa 0x14438580010d2a 0x8e00080450ef2 0x11f41e683ad0efd) (w 0x26f44b985550252 0x149a047c373123e 0xc4c03b80930892 0x1de4028870b011e)) (q (w 0x8e0118001008a 0x129423e81c91329 0x1461b9891f07d6 0x2472011c3010045) (w 0x10c48e4025804a 0x254c38580330caa 0x443bc80250132 0xce00080230f12))) (q (q (w 0x258c3a8854b0109 0x1bbc019825b02d2 0x11400087790a56 0x11bc32a40338602) (w 0xb32021c00105fa 0x5a43a8849308de 0x9402183d50e16 0x1de43bf83730d5e)) (q (w 0x136c008800105fa 0x9618080230066 0x96c0b781f50e5d 0xbc2e38a1e8067) (w 0x1cbc03881a10c7e 0x1d4413c81650c3a 0x1c2c249848b0aaa 0x443c880330956)))) (q (q (q (w 0x11a4507878509e2 0x43bc8023004a 0x1140128665008a 0xcc094870a805f) (w 0x9dc35040338f22 0xcc28e80090c26 0x94000802f0efe 0x2618080450046)) (q (w 0x168436782810869 0x24035402384d2 0xdec00281248013 0x260c4dc83ba804b) (w 0x1e02017c7790f12 0xb0c01184e9073e 0x5cc0b6872f0ea2 0x15c32786df0db6))) (q (q (w 0x1e243c880990a56 0x58400480010ef2 0x11bc3c040338012 0x136c0b687510142) (w 0x1e2c1b986af0ef2 0x14ac37780990bfa 0xbf402b86db005e 0x2401981610002)) (q (w 0x92017c009089e 0x10d2012c37b027a 0x32424a81ff0242 0x113436f86ef0db6) (w 0x14ac02b84690266 0x9a43c687711372 0x5b43a887790572 0x1e440b9872f0586)))))) (w 0x338002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953534495),(1,136352328269855),(2,14698537099),(4,123158255845431),(5,1072090532207288853196399960086),(6,129208119640178),(7,193140409412957761349448032266),(8,128657894416490),(9,940939010611021051510731014170),(10,19109822904840388723010964683852341270),(12,111838108831314865574789138),(14,8892389116449197031538),(16,71032472508617733046018078),(17,7627102180298314910977776543006775),(18,581901642232232709337057050780),(19,2497980218701654496353698385715209992006787098),(20,47524951741296243967051165669704065047),(21,1058466321841381490),(22,129208119517298),(23,126456790728759),(24,1040418382992457758),(25,41210936229538910693152467849474981943),(26,9150643533478849101855),(27,128103306305670),(28,2150190451166623591223145204506647),(29,100955857984391787460157451),(35,8523377660584918474783),(36,1121525515335147634),(37,8670960626971927199878),(38,1080993112984207494),(39,106394327545129730971541562),(40,1058469071627190369),(41,1121528814138679482),(42,1693419988130259017),(43,420),(44,24846642980788760736582557018786207138197924880398),(45,120960976830491),(46,1040451924339040370),(47,247613398103517339262421909510),(49,66528171450393),(51,1080984316354281584),(54,517972787932028935),(57,3800385095994014294027),(62,129208120254671),(63,136904701501582),(64,1121513419297931378),(65,981886979858366522),(67,936862535235395729),(68,932353981026656278),(69,14020034461607534223389),(70,1008893188419223582),(72,58830448975883),(73,1085496716705767610),(74,12886204462),(76,432),(77,1010270297401725456251433525341),(78,282282669899700414925834018842),(80,114860719424477891580616733),(82,1425454),(84,1058472916696588402),(85,74961665822243225328615539),(90,2028471242300489109506482273075206),(92,8634062628074497851506),(93,1080984320984899696),(94,264949393471234821048244518918),(97,1823976541990764550),(98,8855491060922825105507),(99,1841990940500246534),(102,1035941174261735538),(104,1085484072321990798),(110,132503030603822),(115,1040455773435060407),(116,338961285132419011977617601737412840767602),(117,16107659376),(118,9187564045424397770897),(121,1121523314701435022),(122,7139655797812611042233887666429958),(123,9150666053126252814396),(127,2080555022),(128,2332742053813671624023010051375133),(132,50032745373715),(139,120406858940439),(140,66195440794323749981478954),(141,113260167438414),(142,1053947878403596331),(143,1058472921126355058),(147,123709286916303),(148,6510206993),(151,127008761045127),(154,517973337956999210),(157,72542633375177581198172198),(159,157232243359766),(160,157232243359758),(163,270248416054075421),(165,58034195207588390975791151),(166,1117005965138223182),(167,1053968769527734371),(172,409860005374976025),(173,4036734365806862073579492495836182953240813590),(174,9150598476041427345465),(187,105565599793213),(188,517976086736068650),(189,136903090692231),(190,74962293200719308578742414),(195,91819019944070),(196,94018043199622),(198,124804368777350),(199,14905419600110310195234),(200,75264524655623515695136942),(201,1116972981198831730),(203,247603725516224686323537100806),(205,8670983144970063683718),(208,194621209362531),(216,114860719424482289627127837),(217,1058466322848006171),(219,166029410197518),(221,1080993118353596618),(223,8855495625552529318023),(225,1824012831176761416),(226,7302553858654636807934968194465862),(229,7708093141928078991293144170897515),(234,12987516754064487088144),(235,70730462468694406227099762),(236,1058466322915647630),(239,1837523630058872904),(240,555396320233986056471815510634630555992074),(244,1630361895557357613),(249,14026547291),(251,10994736881380184383498),(252,517972787932479526),(253,1085496717980688557),(256,14942074387581001416719),(257,14351814606019314769930),(258,927847635841826840),(259,1080993118353178669),(263,123709756661874),(265,8670983138369168359439),(266,130304208887976),(267,66196436765371994835509262),(271,4746653355892999837050313785360439),(273,43433863667738),(281,100067437764751),(282,1058466322848104562),(284,1116998272919207993),(285,8523382164179311665183),(289,127007485796494),(291,4169428061659701960721),(294,8855495625552529277082),(295,1085496717980836020),(298,7600878300365559554063),(299,927847635841826844),(306,581899828622088307066914717810),(310,510089328204000906955934916634),(311,143617366974359995321851920390),(317,8892344068353730928655),(318,100617327632498),(319,1837662168725332047),(322,465521978768795551508016021619),(323,62567150477273188897382422),(327,1085496718316495055),(331,581899526390633403409620680735),(332,927828394320977935),(333,279806791333785190817274806303),(334,52174227224088951577941800193437548550),(338,14698569842),(346,1121528814205984976),(348,1058472916629209118),(355,14228750536),(356,297135834677144667480610062360),(359,129207784546474),(361,15704399907),(365,9187564043223495475315),(367,1671321),(368,927847636378697756),(371,747786512751789650465547075598),(372,113812742258830),(375,1414162722278776874),(379,1013416031244697630),(380,114861309107802550328320045),(386,981890284365537307),(394,8671010166566150332530),(397,355814610286403609),(398,1843404),(404,9187564044874642219212),(406,1396198901371297830),(409,123615579906902096089440266),(410,276895188119542529707702894009510433681369394770706466),(413,2040012),(415,986402131606364295),(423,116562327077014),(425,65892287042749350055206967),(426,1085496166949920910),(427,113809185431598),(428,911191576360861617584367042663),(429,134154512908402),(431,1585399025263706256),(441,428),(444,1013416031513165854),(449,193520556695629),(450,129208119345175),(460,113813212414094),(462,69823768049928692602462239),(463,62678270173213),(465,1346594981489491974),(473,129208120270962),(476,842271545871089778),(480,3539127),(482,59489078611643519304379446552884011050),(491,15705333875),(497,109412029935226482185691215),(501,23623114844),(503,1121528813870399654),(509,8121114680),(519,1522266157712302098),(524,120410819158130),(525,117112149532786),(526,206716307144808),(529,120410684416114),(530,981898528287678579),(531,1711431637256331309),(538,1693419988130267192),(541,1657386792527724592),(543,208914457788476),(545,4685796223563058870448514441199730),(556,1121528813601956049),(557,463901001343385614),(558,30790016974870),(559,1657386792527921200),(562,208914994790460),(563,136905641074802),(564,416),(565,424),(567,1017933924792713330),(588,8670983144970466771151),(589,1013430326440222859),(592,132505379938511),(593,2080587798),(594,794704),(595,62129588469840),(596,63779392733266),(597,794716),(600,1585329197751689233),(603,136352327704691),(607,1058466873409683661),(609,66528171884636),(613,66528171753532),(614,15436898419),(620,120406859235442),(621,15705358563),(628,129207717552242),(629,986399382491603098),(630,1121520016971915467),(640,124259512238194),(641,8120967248),(643,3473521),(652,113652309244507547402813512),(653,13282196226605859799080),(655,111230030706471565131382831),(656,62129588420650),(660,1121528812259319953),(661,413),(662,43433863667734),(663,123709890977992),(666,111225640025575111036100625),(670,58830449360938),(682,1117015863494049822),(685,71032730754029767500349595),(687,481918149437308975),(690,1116978477213294620),(704,8634112159971267207218),(711,127558852821199),(715,1067469673812541582),(717,6510313552),(725,74962293200719307437867208),(726,1058466322848104590),(733,26391433527334),(737,463901001410535438),(746,8523382150438436651122),(749,8634112159971199729702),(751,1017933924591100018),(753,50031738740758),(754,7584096335),(756,8670987648569691291822),(762,15089887040847405711394),(763,3449143),(764,8523413689381267292328),(765,3514655),(766,3547451),(769,1612416773058781282),(770,3514641),(773,517946396431958042),(778,15034196160),(779,3547423),(784,127008761307302),(791,927847088032825366),(794,94012271190042),(799,66528238559257),(801,3318099),(804,50031738740750),(807,3547447),(810,1008926173902274590),(813,8523413689381267292294),(815,15034171584),(818,136905372786895),(823,481918149437284378),(831,3514703),(832,1085496718316396658),(837,1612416766616059942),(845,136354610167922),(848,136905372786864),(850,1585329197751697487),(853,1080993118353457354),(855,3514715),(860,193521630584911),(870,1013416022721683479),(871,11437499272096421175334),(872,108203325485551235583762470),(877,3449203),(880,70730646814520904912887867),(882,886435798775146797732618633263),(888,1302574),(890,94909310780768279790501935),(897,1581102),(925,9596821526),(927,6510305360),(929,64328745885776),(934,3506368),(946,981890282352500763),(947,66528171925607),(969,1499182),(970,1013393482733314071),(1015,1035934026898915352),(1092,1080969473349263407),(1094,436881602803654685),(1097,11142342353119804121105),(1100,127008760782983),(1102,1058466323049701515),(1103,1058459725644046478),(1110,4237642543514947281423974719777342669803847714),(1121,1085496168560730313),(1126,123707943256080),(1130,3481959),(1131,14020070494803673833564),(1142,11142297321521979711530),(1145,114363101986887),(1148,113808983597131),(1149,11142315338119512449038),(1150,932356183070220359),(1160,10537345120),(1161,157240564899854),(1165,1040445877024710791),(1166,12952387614),(1167,3514721),(1170,3579078221850168516630),(1175,105562915291270),(1177,136904701657289),(1182,3481903),(1186,14631305313),(1187,1288055334031802385),(1193,3547439),(1199,12886204470),(1203,1531950),(1204,3416411),(1215,120960977551507),(1217,8633787858466026315806),(1225,3481969),(1227,869281595943796752),(1228,1058466322848006215),(1229,1080977173152276561),(1231,11585037195888474431514),(1232,7121154843320854896670),(1237,120410617782426),(1244,1116979576859156510),(1245,3416435),(1247,927847086958174223),(1255,11437499272096421175318),(1258,105565197271208),(1260,13208332681418425950255),(1264,129207784136843),(1272,3408064),(1274,8634112154473641828406),(1277,120410080764051),(1280,8892141388778314014750),(1282,1121528814205984944),(1283,3481963),(1287,3416427),(1292,1058466323049865370),(1295,13355929156955920621615),(1301,1116992770998689846),(1302,8043708263226202636432),(1304,8265069173412978876431),(1306,3449191),(1319,111230030706471565131374639),(1320,1630365194696540234),(1325,8855148803289835233310),(1326,105563384709148),(1329,127007687565462),(1334,986393882181984390),(1339,1085496717980852429),(1347,1612345298024603689),(1350,8634112156672665083962),(1351,91277847448039477437923375),(1357,115462614106247),(1358,13318999609771288756258),(1360,1085496717980950733),(1377,130306826453197),(1383,1666395090622799925),(1389,13208413748962376736809),(1395,1035926881885814886),(1396,1085496168627699915),(1398,1058460275534569670),(1400,886437913989574825051809439842),(1407,1085495067438088337),(1421,1012665177457881444316610887714),(1422,123617129618052973334986786),(1429,1121530463808970936),(1433,1085496717511073962),(1439,1612416773058781222),(1442,11437526291494759424041),(1445,2454416691398852932159992309563398),(1450,1085495068646301872),(1454,1010267275345448851108805279782),(1464,1080992567254687822),(1467,108203104088588605979025455),(1475,105563787862032),(1485,1117024664487215311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbb40698b4500b1 0x296c14c86050c9e 0x2641a9845d1342 0x1f43bf891d06e6) (w 0x1cbc3a882c30066 0x5cc0b68175132e 0x2425e82b904d2 0x1de43b88785005e)) (q (w 0xce00087910f1a 0x29452d829905cd 0x18fc4dc820e8087 0x43c881730e5e) (w 0x11417f8042808b 0x40ba809912a6 0x10c05087808087 0x17f4377816d0ea2))) (q (q (w 0xdcc04c852b0d5e 0x243bc80330f16 0x87418740338002 0x11610e855a8087) (w 0x18ba02cc21d0cb5 0x8742f4406b843a 0x1de10e819080e3 0x292042c12f0149)) (q (w 0x8742fc408f867e 0x27e10e8442812f 0x292051c3150149 0xbcc16c40a581da) (w 0x1b6c15f833503ca 0x15c1fd864f0bfa 0x157a05fc2690132 0x30617982f904be)))) (q (q (q (w 0xbf400083010eed 0x17f405040098012 0x2643a886ef0d5e 0x1e040b6852b06e6) (w 0x18c39740c98f16 0x1e4401782b902e6 0x2422780010012 0xca031c00902c2)) (q (w 0xde2019c00902c2 0x22065c0090002 0x40438140d382e6 0x267a06fc64f0d9e) (w 0x1d4406f870300b6 0x1e4439782c302da 0x17f43b887850f16 0x584461852f0132))) (q (q (w 0x18c00480330002 0xbe06980cb005e 0x32c01781610191 0xbe00480630002) (w 0xbdc017844f0011 0x617e80010012 0x2600080030ef5 0x7cc407402f8de2)) (q (w 0x1c5c1958021010e 0x1bc40d6853509f6 0x141c285899311aa 0x440b88111036) (w 0x8600480010006 0x206c019c5e51019 0x18e000881100b7 0x86000881f0042))))) (q (q (q (q (w 0x251402881130469 0x14ac36f88110046 0x15c36d80990c9e 0xb7a028c0010fe6) (w 0xa8c02882390126 0x205c01080090002 0x144c58d40218002 0xcbc00b84fb08b6)) (q (w 0xabc0578261018e 0x28d404c864f0556 0x14603981ad00ae 0xb6403c8267018d) (w 0x2c740f282f308b6 0x9fc017807300a2 0x14ac04c86970bfa 0x205c4088021101a))) (q (q (w 0x43f9879f1026 0x4a010c001103e 0x203c3b284890c6a 0xdcc357852b0dde) (w 0x55c0bb84e90eb6 0x193c29586df0046 0x1fcc02b86db0132 0x40ae8001102e)) (q (w 0x4e00480210546 0x4e0098001103d 0xa8c010c0010085 0x139c27085888047) (w 0x7dc05783a280a3 0xf400b81810416 0x23b436782ab055e 0x1fca00bc1ad0b86)))) (q (q (q (w 0x115c39c403d8002 0x273c03cc0d700e7 0x1840d9880e810f 0x24e07f85e30946) (w 0x43bd801300f2 0x122c19981e08193 0xe0c352803b0e7e 0x324065c80d1336)) (q (w 0x205c408881b0ef6 0x1a5c29980010f3e 0x19fc04c86170a56 0x15c36d805106e6) (w 0x12a064c03d04d2 0x34e1bd81bf0376 0x12c406fcb870eb5 0x38e40d880f0362))) (q (q (w 0x38a072c6f10191 0xf4266800100e2 0x17f429586ef0d2e 0x16c1b986af0132) (w 0x407288110192 0x251202dc013089e 0x43bd8811052e 0x185c33f80cb0193)) (q (w 0x14ac04c83730d2e 0x205c408881b0ef6 0x14cc000879f1026 0x992065c03d00b6) (w 0x16c27440e38002 0x297439c40e58196 0x44078159073e 0xf402d80cb097a)))))) (q (q (q (q (q (w 0x1bc4000877b01ca 0xac4cc89d88197 0x16c03884cf102e 0x32c02b8a350002) (w 0x32e35c880c80b7 0x20444a2805b00c5 0x113c009405b8002 0x4c029805b80b6)) (q (w 0xc14241826c80a7 0x4408877b101e 0x29438b4063807a 0x204440684490252) (w 0x4c02d80530002 0xcec5508944814b 0x133400980011022 0x5444d5405b80b6))) (q (q (w 0x276419584450676 0x28d423782a5099e 0xa8c000804300ae 0xe7c1ea80de81cb) (w 0x2034072880f0e7e 0x14c3f988171022 0x294009805b0086 0x4c22782a30002)) (q (w 0x10e378877a8027 0x14e0008013006a 0x13c429985a1017d 0x1fcc409879f0026) (w 0x440f80530002 0x16e08984ea80a7 0xb400680a9013d 0xae4378800d8766)))) (q (q (q (w 0xa8c0098001006a 0x14e19d803580a6 0x278402280850311 0xb3c12681bb12fe) (w 0x4c0298aa106ea 0x3ec205847a808b 0x1b6c134860b0b1a 0x133c0f1854100ae)) (q (w 0xdd40228547007a 0x9a401e408580a6 0x102c02b86db0b1a 0x11426780851586) (w 0x43bd404580a6 0x1dec014809280a7 0x185c00982a30002 0x197a042c0350132))) (q (q (w 0x11602280938002 0x26430b803b0665 0x11201dc3730cfe 0x1c5a022c035089e) (w 0x249414383e506ae 0x27e408881b101e 0x1141d980d30109 0x203a042c03d0026)) (q (w 0x20444cd89250146 0xc41c28085007a 0xa8c00980450a66 0x403540318002) (w 0x1141c280850062 0x3437880318026 0xa8c00980450062 0x72006c035089e))))) (q (q (q (q (w 0x1141d9800d0092 0xcea006c013006a 0x107c10f4013811e 0x11ea00ec00d0816) (w 0x29443ad8361022a 0x10c40c814f111a 0x7449780bb1022 0x4009803d04d2)) (q (w 0x240068469141e 0x26c3524013800a 0x1dec40c854d0076 0x205c408881b101a) (w 0x14ac36586970f3e 0x4c01e826900a2 0x3402b86db0002 0x29441ab88f88027))) (q (q (w 0x20143fd804f0106 0x14ac34b8a8d1006 0x4c0068469141e 0xc140138818803b) (w 0x43cf88171022 0x74009800d0546 0x4c03180010ef6 0x31443a40138de2)) (q (w 0x1b8422784b6803b 0x3400082a30026 0x159c50f4013807a 0x20640a786e5151e) (w 0x1fcc15188171036 0x28d404c89530002 0x342348a0f00ae 0xd5c1af40138026)))) (q (q (q (w 0x1a5c40880cb01e6 0x24cc227881b0a56 0xf5c000877b0006 0x4e378800d0026) (w 0x147a013c2a30042 0x54c40d871707ca 0x9c29586cb1022 0x9a404c85fd0dea)) (q (w 0x3401e80011032 0x437a81570026 0x3400980990bfa 0x4e01e8269004e) (w 0xd6429d83610789 0x207c285854d094e 0x2644a986cb102e 0x11a45078057146a))) (q (q (w 0x14ac40c81ed1036 0xbc01e800d0002 0x207c06088ac804f 0x2064169802709e2) (w 0x1b2c3778a0f1036 0x4c017852b08d2 0x9e000800d007a 0xc6000846f1289)) (q (w 0x136c40880130546 0x27a01ac001001a 0xf415180010052 0x4c11d8035004e) (w 0x26430b80351022 0x204440d80330002 0x9e00080430002 0x70c407834700b5))))))) (q (q (q (q (q (q (w 0x1d6c1b084ab0906 0x684045853b0d4e 0x14843778a0f0ef6 0x1e7c29584690536) (w 0x13c40f6854d1026 0x206c01e8013006a 0x4408800d1032 0x2844074027804e)) (q (w 0xf4009875b0396 0x14ac37788191036 0xdcc35780990bfa 0x2444014c001001a) (w 0x203a019c027097a 0xa8c3bd815908de 0x3426d803d0026 0xcc04a80010e72))) (q (q (w 0x13b440640358002 0x3ec24e815b08f2 0x1e540ac84a3101e 0x206c3cf803d0052) (w 0x283c01380131032 0x439c800d08d2 0xd427880330086 0x8c009c02f0002)) (q (w 0x194081805e8047 0x23ec22f834d07ba 0x19bc21f8267092a 0x1d6c444851f0e2e) (w 0x55c0af81770dea 0x1bbc3658023004e 0x2642fe89530a56 0x153401e88130f3e)))) (q (q (q (w 0x4c000881b1032 0x108c23b4013801a 0x246c0028a6d125e 0x55c080875a8047) (w 0x193c409879f0d9e 0x2a7428d40278132 0x207c2d085808053 0x34000803d04d2)) (q (w 0x128c083840e8067 0x63c06b81590c86 0x16340438a870592 0x1dec2d285a703d2) (w 0x20642c08817029e 0x28d404c864f0f3e 0x1442db8469141e 0x1bc402b86db04d2))) (q (q (w 0xcc0068001007a 0x157c2e48a1e8067 0x283c40c8581029e 0xcc01e826908d2) (w 0x2ba2019c00d0002 0x3441e3832b0d16 0xc440840358942 0xcc26d82a30002)) (q (w 0x113c0014031801a 0xee000877b0002 0x11637880438062 0xcc26d82a308dd) (w 0x1d943374033801a 0xc40ab803302ee 0xf400680011032 0x1462018c043008a))))) (q (q (q (q (w 0x1af4281841d069a 0x16845a284270bea 0x13c4009856304d2 0x14ac37786df0062) (w 0xbbc409879f0c9e 0x1fcc04c85fd03da 0xf3401140338002 0x12ac4a2850308fa)) (q (w 0xcb2021c0310002 0x17d458e85d5034a 0x193c37782a30182 0x7b41778469141e) (w 0x1a5c13f80990bfa 0x10c40689450a56 0x1e7c3f980310066 0x1bd2019c0011026))) (q (q (w 0x9c134823902ce 0x1dec3f9800d0546 0x8a013c0010006 0x5dc33787650a5e) (w 0x43f983f302ae 0x4c00680311186 0x126c0a480b88047 0x52a021c1d7058e)) (q (w 0x2034021880f02ae 0x204446180270046 0x1fcc3bd881f0066 0x2642fe80030062) (w 0x3400080131032 0x165c4064003805e 0xf341ea82b515d2 0x37411984a50e2e)))) (q (q (q (w 0xaec59582db086e 0xf5c1f781a30d9e 0x264327851d0546 0x3a406e8a2c8047) (w 0xa8c33286a10de2 0xc3f988110046 0x400680130062 0x166a011c003089e)) (q (w 0x6940d5829d0b9a 0x204447d8227007e 0x28141e68459047a 0x287c29e854b056a) (w 0x1dc0f684cf03d2 0x254c2fe8a0f0046 0x204c40c809908d2 0x4c15180010fe6))) (q (q (w 0xe0018031001a 0x360c6818707dd 0x4e00180010fb5 0x106c04040238f26) (w 0xbe000811c804f 0x4e009830b0011 0x24a010c0210045 0xc601184cd00e2)) (q (w 0x12bc1d0802b078d 0x108c0138a19022a 0xdec025804d04fa 0x4c0bd8001000a) (w 0x9e01080310126 0x43f980470ef5 0xdec30a804a8067 0x4c010817b0002)))))) (q (q (q (q (q (w 0x10c01980268087 0x25a40d888cc804f 0x27c437785fd00d2 0x203c29583c10c92) (w 0x8c01080010ef6 0x8c2668071007a 0x38c0134043804e 0x1a446640458086)) (q (w 0x1fcc0118649073e 0x43bd880f0002 0x10e0228043004e 0x43bd839d101d) (w 0x1140cd8024808b 0x9c009802102f6 0xbc0bc40258086 0x9400088171032))) (q (q (w 0x4c0bd80670046 0x9e04980050042 0x400285df125d 0x10e26d801302f6) (w 0x1e7c40c83050139 0x8c00180010fe6 0x84021c043008b 0x43bd8027004a)) (q (w 0xf5c0738032804f 0x9e01280270042 0x1140028119125d 0x4c010817b004e) (w 0xbc00088191036 0x43bd8023004a 0xce000881a804f 0x5ac0bb81470eb5)))) (q (q (q (w 0x1fcc01788930e2e 0x8c04c89530002 0x14c01380250066 0x9e0008818804b) (w 0x8a2017c3e90675 0x2bc42bd8061047a 0x53c09a854b005e 0x28d404c8953102e)) (q (w 0xf401381ed00ae 0xc400980250002 0x9433280930046 0x10c06480278026) (w 0xad2017c021004e 0x119c19484a11586 0x3413e842306b6 0x84022817b000a))) (q (q (w 0x4c012802f0d02 0x2ba41e3400d804e 0x4006877a8043 0x257a006c013089e) (w 0x34001c0030002 0x2622b8008801b 0x88c48f80d501e9 0x1e7c3f9874d00d6)) (q (w 0x34408880d1026 0x8c00480010e72 0x6000877b0076 0x2004c11b1065) (w 0xe16880018006 0x2006c2fb0001 0xc0fb40138772 0x9618180008047))))) (q (q (q (q (w 0x2013c9670001 0xb94000402f860e 0xce44e80008063 0x9ba01dc1fb0001) (w 0x27ec000403d8006 0x11607580008087 0xe2000c2850001 0xc00540398006)) (q (w 0x2c44fa858c8007 0x1a6a005c0d9015e 0x28ac2c34047854a 0x5e43f4404993ea) (w 0x3c35b81c48097 0x180c1e4404f8406 0x14e26880518042 0x12e3f5804b0fd9))) (q (q (w 0x206c40b8767103d 0xe40a0405b801a 0xaf4039403981fe 0x9040c782630556) (w 0x15c2fb85bb048a 0x17e0d688130f3e 0x17c0f182070045 0xd8408482010c56)) (q (w 0x34c44f880f0d56 0x1c5c03089bf00de 0x205c3cf82470072 0x1d342fd8533099a) (w 0x6202fc77b0fb6 0x31c1f182630d12 0x2c06d800f017a 0x143428781ef002a)))) (q (q (q (w 0x53c0d6817903f2 0x1e7c40988190dca 0x5623588d5102e 0x27c44dd8a0f0fb6) (w 0x9c40d805f0ef6 0x1d1a00cc05b001a 0x6dc01c405b88ae 0x11ac49e83730bf6)) (q (w 0x14245aa865e8073 0x33c174832b09f6 0x1840d6846b11aa 0x18e16f823880bf) (w 0xabc02f82590e2d 0x18453b85ad00c6 0x6b4299803900d2 0x26fc01380570bee))) (q (q (w 0x133400c803b13aa 0x9c2998039001a 0x343bd800d102e 0xaaa01dc00d0fb6) (w 0x63a02fc263057e 0x2ddc0618adb09c6 0x36c0f781e709a2 0x6dc22d80390016)) (q (w 0x11ac46a893d01fe 0x17dc0d6805f0db6 0x31c5ae406380ae 0x2c06d81d303de) (w 0x1b6c07f85c308b6 0x23540d684f900ae 0xa9c1fd400b88d6 0xb040e9843480cb)))))))) (q (q (q (q (q (q (q (w 0x17c115822d017a 0xfdc479406780ca 0x1a44df87170bb6 0x207c0d6806300c2) (w 0x9c006881700c7 0x154401f819680e3 0x116c09a853d00da 0x15f41e68554807f)) (q (w 0x170c3bf823d16aa 0xfc05e801b065e 0x162402f850904d6 0x6b45bb8adb13b2) (w 0x26e43c8878b1306 0x1c43b887850f12 0x1b6c2fb846b11aa 0x2d200dc02700ae))) (q (q (w 0xa342658465072e 0x7e202fc0b7007a 0x24402f81af003e 0xdcc2fd80ff0282) (w 0x15c36d85890dde 0x7e29586df00aa 0x1f8c14681df0995 0x9540be803d018e)) (q (w 0x7c030807500de 0x1fac2c48055016e 0x1244fa87f11456 0x1e5c3f287e90eee) (w 0x15c36f86db0036 0x64013803b0a56 0x9ec1fb81d4803f 0x9c2d683c9079a)))) (q (q (q (w 0x35c02d403b80c2 0x14a4391403d81fe 0x12603d80691072 0x6400f824f0675) (w 0x343bd4055899a 0xe4268800a80b7 0x2e235893d036e 0x235401a83250675)) (q (w 0x9c03081ad08d6 0x2a1c05e803e80bf 0xabc15880b30516 0x7e41a5804f0946) (w 0x20d43d184d116ee 0x1ec037805f1076 0x158c0d6800b00ea 0x17dc23588d50b6e))) (q (q (w 0xf401fc02700ae 0x1c07c8036807b 0x85410d8001014e 0x94c010857b0432) (w 0x20e43918ae707ee 0x18403d80690092 0x6013803f007a 0x116c0e981e70051)) (q (w 0x102c25440078b86 0x14dc24f874308ee 0xd8432a8783011a 0x14c1e583cd04f6) (w 0x11ac50388d5006a 0x1e244c1878b004e 0xff419d402180c2 0xec429b854b0afe))))) (q (q (q (q (w 0x8414c877f1402 0xcac1a58acf000e 0x6b45bb89d90a12 0x1e143c4878b1306) (w 0x281c36d80010ee2 0x154235805711aa 0x7c2db8563004e 0x343ed40018032)) (q (w 0x7e1fb8052800f 0x1d3a000c001000d 0xd2c00740218da2 0xde0d685ba8053) (w 0x8a01ec00d102d 0xcea011c0410746 0x133401b81e3059e 0x2cfc01d4041804e))) (q (q (w 0x9c4df871715fe 0x64020823d0093 0xdcc48f81ad001a 0xe4034846b11aa) (w 0x1060138533007a 0x5c4ec81091695 0x1194195880f0416 0x26fc2d0803b0b5a)) (q (w 0x1bbc1b9891f103e 0x11ac46a893d0a56 0x1d403080570bee 0x14cc01c806900de) (w 0x152c1b08027006e 0xdc0f185450a92 0x6b40244017804e 0x11ac46a8373123e)))) (q (q (q (w 0x10400b823d00d2 0x41448019001a 0x14cc01e8039099a 0x1c006877b004e) (w 0x206400f87168003 0x2c0348061137e 0x2e23588d50ac6 0x6c2db800d0ef6)) (q (w 0x9c01e80010032 0x1fbc3914001800e 0x5e09f894701ae 0x1c5c39c889f05bd) (w 0x18425180d7128e 0x3ec3a685fb0282 0x3ec0a089bf004e 0x343a685fb0002))) (q (q (w 0x1f6c006877b004e 0x17ec00b4019801a 0x5e07d802706e6 0x1c343958511001d) (w 0x441fb8b7703f2 0xd540d6817d0b56 0x235401a8325007e 0x6e01381ad08d6)) (q (w 0x2ddc0fc850d001d 0x7e0d687250e1a 0x744ec802909f1 0x6b423588d50f6a) (w 0x3c22b8730803b 0x445bb81f90a1a 0x3e0d680d70d9a 0x3c0b780210e91)))))) (q (q (q (q (q (w 0x235400d801d003e 0x35c4a3822308d6 0x50403780610946 0x6b407d83730bf6) (w 0x9c0008019002e 0x2ddc01481f8801f 0x6b4007883b0f46 0x88c23588d5002e)) (q (w 0x17ec0a0806f0946 0x407d801906e6 0x16dc005400f804e 0x64007881700c6) (w 0x5400e400b804e 0x1bc00788170016 0x3ec11184a30282 0x281c1b985fb0002))) (q (q (w 0x6402b86db08d6 0x13f2005c05b004e 0x88421d836111fa 0x12c2a68a51044a) (w 0x28d429586cb0fda 0x27d42348a0f00ae 0x3e03087eb0fd2 0x18400783f700a1)) (q (w 0x88c0a087130fbe 0x27d43bb87e9128e 0x15c30b8a350016 0x400c80fb0132) (w 0x1fc5cd4001804e 0x3e03d880c8017 0x9c005889900b1 0x4629680268017)))) (q (q (q (w 0x56006807901fd 0x34406831b00e5 0x8240114017804e 0x254c00cc22b045a) (w 0x26405680db00ca 0x1e7c406822300d6 0x14cc013800d103e 0x3a00bc05b002e)) (q (w 0x9c00b801b801a 0x5d4004401780b6 0xa6403d89bf02d2 0x1592004c027002a) (w 0x3dc46b812d02c6 0x206440d8739149e 0x1bbc365800d103e 0x50407f80d70a56))) (q (q (w 0x5601383730bf6 0x130c232812d05c1 0x534420880d0e7a 0x50406b801516e2) (w 0x1bbc1b985fb01fe 0x4b412b40158a56 0x81200ec0270532 0xa6400e84a301ae)) (q (w 0x1bbc0a68465001e 0x21045b884c30a56 0x5c004801500f6 0x16840334009804e) (w 0x193c40f88191026 0x2644a9852b0dbe 0x1dc00680db01b2 0x6c1eb80ff004e))))) (q (q (q (q (w 0x5c01380010012 0xaa400c400980b6 0x298c267840b0b1a 0x36c0a0879f0016) (w 0x254c36d80cf01b2 0x26402b80ff0bf6 0x3e299802706e6 0x3c005c3d70015)) (q (w 0x1fc12180aa801f 0x184000800900fa 0x4004800f002b 0x3400080090016) (w 0xb7c2d0874e8017 0x12842678aed0952 0x1094205842f00b2 0xa3c19e866514c6))) (q (q (w 0x9c07f80cf01ae 0x5400080090016 0x76c04b400b801a 0x2c1eb86210b1e) (w 0x1dec01380010012 0xbc0128007001a 0x1e1bd80428003 0x35c001c0030131)) (q (w 0xd3c0188b328013 0x42005c2a509b2 0x20343ed877b01ae 0x3e01780250e72) (w 0x1f6c40880d70111 0xcf4012877b0e72 0x1f6c00488168023 0x94013877b0e72)))) (q (q (q (w 0x4400740098002 0x561528a9a8023 0x4418e873b0731 0x943ed80d7067a) (w 0x24007877b0e72 0x1c00a81928013 0x3e000800506f6 0x85a004c02f0011)) (q (w 0x1e2441c885700f6 0x340044011804e 0x1c00a804c8013 0x16000800506f6) (w 0xe0008003004d 0x140401680330025 0x1e00083b3054a 0x28c2009c4570011))) (q (q (w 0x247c3bd814107d6 0x276435a86b30c2e 0x133c07084450656 0x11f407d80470326) (w 0x4416f84bf1356 0xa9402280cd0066 0x9c00980090002 0x1600287db000e)) (q (w 0x64c070844b0015 0x415280cd0066 0x4c003800b8012 0x94009800f000a) (w 0x26fc01c40058cbe 0x84a007c7db102e 0x3c0018039019e 0x14cc01387db102e))))))) (q (q (q (w 0x3e22780048007 0x206c28581710275 0x1f6c40b81ad0012 0x14406800b004e) (w 0x1e003800f103e 0x76409384190931 0x14000802b000e 0x1c08f8002800f)) (q (w 0x943bd80050002 0x26fc48981168007 0x1d342fd800100d6 0x17416f4005804e) (w 0x197c0048001000a 0x136c0008046800b 0x197c00980050006 0x114400440018ef6))) (q (w 0x6802f0002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h32 h55 h59 h61 h62 h80 h95 h97 h107 h108 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4059,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1065,Z2055,Z3343⟩,⟨⟨Z331,Z4162,Z331,Z331⟩,Z1282,Z2331,Z3688⟩,⟨Z624,(R u127 (R u95 Z1589 95) 127),(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,Z2912,Z3971⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4079,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1132,(R u107 Z2106 107),Z3496⟩,⟨(R Z377 u16 16),Z1337,Z2364,Z3763⟩,⟨Z663,(R u98 Z1736 98),Z2680,Z3911⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),(R u62 Z2966 62),(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1186,(R u108 (R u107 Z2205 107) 108),Z3560⟩,⟨(R u65 Z449 65),Z1403,(R (R Z2458 u16 16) u44 44),Z3803⟩,⟨(R (R Z748 u16 16) u31 31),Z1791,Z2745,Z3931⟩,⟨Z963,Z1997,(R u108 Z3111 108),(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z300,Z4141,Z300,Z300⟩,Z1236,(R u108 Z2275 108),Z3613⟩,⟨(R u107 Z547 107),(R u95 Z1484 95),(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨(R u80 Z813 80),Z1852,(R Z2805 u126 126),Z3951⟩,⟨(R u82 Z1012 82),Z2029,(R u63 Z3269 63),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),Z2063,Z3439⟩,⟨Z336,Z1288,(R u62 Z2339 62),Z3706⟩,⟨Z631,(R u127 (R u95 Z1597 95) 127),Z2647,Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61),Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3517⟩,⟨Z406,Z1355,(R Z2378 u126 126),Z3774⟩,⟨Z668,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691,Z3915⟩,⟨Z926,Z1955,(R u62 Z2977 62),Z3998⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4127,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1208 u32 32),(R u108 (R u107 Z2252 107) 108),Z3575⟩,⟨Z471,(R Z1420 u32 32),(R u108 (R u80 Z2474 80) 108),Z3823⟩,⟨(R u95 (R u80 Z753 80) 95),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨Z969,(R (R Z2009 u111 111) u119 119),(R u62 Z3195 62),Z4025⟩⟩,⟨⟨⟨Z308,Z4145,Z308,Z308⟩,Z1248,(R Z2300 u61 61),Z3635⟩,⟨(R u107 Z556 107),(R Z1498 u125 125),(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R u80 Z817 80),Z1874,Z2878,Z3956⟩,⟨Z1032,Z2040,Z3318,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4070 u32 32),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),(R Z2088 u43 43),Z3463⟩,⟨Z344,(R u18 Z1299 18),Z2344,Z3741⟩,⟨Z643,(R u95 Z1637 95),Z2655,Z3900⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),Z2947,Z3979⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1158,(R u98 Z2148 98),Z3538⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R u63 Z2385 63),Z3789⟩,⟨(R u80 Z712 80),(R Z1768 u43 43),Z2699,Z3920⟩,⟨Z938,Z1971,Z3001,Z4007⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4131,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,(R u108 (R u107 Z2256 107) 108),Z3582⟩,⟨Z513,Z1447,Z2499,Z3830⟩,⟨(R u95 Z762 95),(R u98 Z1826 98),(R u62 Z2762 62),Z3940⟩,⟨(R u18 Z981 18),Z2016,(R u62 (R Z3199 u61 61) 62),Z4029⟩⟩,⟨⟨⟨Z315,Z4150,Z315,Z315⟩,Z1259,Z2320,Z3644⟩,⟨Z565,Z1508,Z2594,Z3874⟩,⟨(R u80 Z821 80),Z1881,(R Z2884 u55 55),Z3961⟩,⟨Z1043,Z2044,Z3325,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4074 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2096,Z3488⟩,⟨Z350,(R u82 Z1316 82),Z2356,Z3759⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),Z2670,Z3904⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,(R u95 Z1169 95),(R u98 Z2160 98),Z3543⟩,⟨(R u65 Z440 65),(R Z1391 u123 123),(R u63 Z2398 63),Z3794⟩,⟨Z735,(R u107 Z1780 107),(R (R Z2722 u55 55) u61 61),(R Z3925 u32 32)⟩,⟨Z952,(R Z1984 u55 55),(R (R Z3092 u44 44) u59 59),Z4011⟩⟩,⟨⟨⟨Z249,Z4136,Z249,Z249⟩,Z1227,(R u108 Z2261 108),Z3593⟩,⟨Z524,(R (R Z1469 u31 31) u61 61),Z2525,Z3835⟩,⟨(R u80 Z808 80),(R u98 Z1837 98),Z2783,Z3945⟩,⟨(R u82 Z999 82),Z2025,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4034⟩⟩,⟨⟨⟨Z319,Z4156,Z319,Z319⟩,Z1271,(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨(R u108 (R u80 Z609 80) 108),Z1538,(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨(R u80 Z826 80),Z1888,(R Z2908 u119 119),Z3965⟩,⟨Z1053,Z2051,Z3335,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4060,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,Z2056,Z3385⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,Z1283,(R u62 Z2332 62),Z3697⟩,⟨Z626,(R u127 (R u95 Z1592 95) 127),(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1899 u97 97),Z2922,Z3972⟩⟩,⟨⟨⟨Z113,Z4083,Z113,Z113⟩,Z1135,Z2109,Z3500⟩,⟨(R Z378 u16 16),Z1341,Z2368,Z3764⟩,⟨Z664,(R u98 Z1737 98),Z2681,Z3912⟩,⟨Z917,(R u98 Z1943 98),Z2969,Z3993⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4124,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1188,(R u107 Z2211 107),Z3564⟩,⟨(R u65 Z450 65),Z1404,(R Z2459 u16 16),Z3805⟩,⟨(R (R Z749 u16 16) u31 31),(R u107 Z1792 107),(R (R Z2747 u119 119) u125 125),Z3932⟩,⟨Z964,(R (R Z2005 u111 111) u119 119),(R u108 Z3113 108),Z4020⟩⟩,⟨⟨⟨Z302,Z4142,Z302,Z302⟩,Z1239,Z2276,Z3620⟩,⟨(R u107 Z548 107),(R u95 Z1485 95),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u80 Z814 80),Z1855,Z2859,Z3952⟩,⟨Z1023,Z2030,(R u63 Z3270 63),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4065 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),Z2064,Z3445⟩,⟨Z341,(R u18 Z1290 18),(R u62 Z2341 62),Z3733⟩,⟨Z632,(R u127 (R u95 Z1598 95) 127),Z2652,Z3897⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1904 u97 97),(R (R Z2935 u59 59) u61 61),Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3524⟩,⟨(R u1 Z411 1),(R (R Z1363 u31 31) u59 59),(R Z2379 u126 126),Z3784⟩,⟨Z671,Z1746,Z2692,Z3916⟩,⟨Z934,Z1958,(R u62 Z2978 62),Z3999⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4128,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1217,(R u108 (R u107 Z2253 107) 108),Z3577⟩,⟨Z486,Z1433,(R u80 Z2476 80),Z3826⟩,⟨(R u80 Z755 80),(R u34 Z1802 34),Z2753,Z3936⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),(R u62 Z3196 62),Z4026⟩⟩,⟨⟨⟨Z309,Z4146,Z309,Z309⟩,Z1251,(R Z2302 u61 61),Z3637⟩,⟨(R u107 Z557 107),Z1500,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u80 Z818 80),Z1875,(R Z2880 u55 55),Z3957⟩,⟨Z1037,Z2041,Z3319,Z4045⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4071 u32 32),Z88,Z88⟩,(R u82 Z1107 82),(R u107 Z2091 107),Z3464⟩,⟨Z345,(R u18 Z1303 18),(R u62 Z2345 62),Z3745⟩,⟨Z648,(R u95 (R u80 Z1640 80) 95),Z2656,Z3901⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z2948,Z3981⟩⟩,⟨⟨⟨Z139,Z4105,Z139,Z139⟩,Z1161,(R u98 Z2151 98),Z3539⟩,⟨(R u1 Z423 1),(R u95 Z1378 95),(R u63 Z2390 63),Z3791⟩,⟨(R u80 Z713 80),(R Z1770 u43 43),Z2700,Z3922⟩,⟨Z940,(R Z1979 u55 55),(R Z3016 u126 126),Z4008⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4133,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,(R u108 (R u107 Z2257 107) 108),Z3586⟩,⟨Z515,Z1453,Z2511,Z3831⟩,⟨(R u80 Z805 80),(R u108 (R u98 Z1827 98) 108),(R u62 Z2767 62),Z3941⟩,⟨(R u18 Z983 18),Z2019,(R u62 (R Z3200 u61 61) 62),Z4030⟩⟩,⟨⟨⟨Z316,Z4153,Z316,Z316⟩,Z1260,(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨(R (R Z588 u16 16) u44 44),(R u62 Z1509 62),Z2597,Z3875⟩,⟨(R u80 Z822 80),Z1882,Z2901,Z3962⟩,⟨Z1044,Z2045,Z3327,(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4075 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2100,Z3489⟩,⟨Z351,(R u82 Z1323 82),Z2357,Z3760⟩,⟨Z657,(R u34 (R u1 Z1669 1) 34),Z2673,Z3906⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1178 u119 119),(R u98 Z2163 98),Z3545⟩,⟨(R u65 Z443 65),Z1394,(R u63 Z2402 63),Z3799⟩,⟨(R (R Z745 u16 16) u31 31),(R u107 Z1781 107),(R (R Z2724 u55 55) u61 61),Z3926⟩,⟨Z953,Z1985,(R Z3093 u59 59),Z4014⟩⟩,⟨⟨⟨Z261,Z4137,Z261,Z261⟩,Z1228,(R u108 Z2265 108),Z3594⟩,⟨Z529,(R (R Z1470 u31 31) u61 61),(R Z2537 u97 97),Z3837⟩,⟨(R u80 Z809 80),(R u108 (R u98 Z1839 98) 108),Z2789,(R Z3946 u32 32)⟩,⟨(R u82 Z1000 82),Z2026,(R u63 (R u62 Z3265 62) 63),(R Z4035 u32 32)⟩⟩,⟨⟨⟨Z320,Z4158,Z320,Z320⟩,Z1274,(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨Z618,(R u127 (R u95 Z1583 95) 127),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R u80 Z828 80),Z1892,(R (R Z2909 u119 119) u128 128),(R Z3966 u32 32)⟩,⟨Z1058,Z2052,Z3337,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,Z2057,Z3397⟩,⟨⟨Z333,Z4165,Z333,Z333⟩,Z1285,Z2333,Z3703⟩,⟨Z628,(R u127 (R u95 Z1594 95) 127),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1900 u97 97),Z2932,Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1141,(R Z2115 u97 97),Z3505⟩,⟨(R u80 Z387 80),Z1343,Z2370,Z3765⟩,⟨Z665,(R u98 Z1739 98),Z2682,Z3913⟩,⟨Z922,(R u98 Z1948 98),(R u62 Z2971 62),Z3994⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4125,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1189,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3572⟩,⟨(R u65 Z452 65),Z1414,(R (R Z2460 u16 16) u44 44),Z3806⟩,⟨(R u80 Z751 80),(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),Z3933⟩,⟨Z966,(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128),Z4022⟩⟩,⟨⟨⟨Z306,Z4143,Z306,Z306⟩,Z1242,(R Z2297 u61 61),Z3632⟩,⟨(R u107 Z551 107),(R u95 Z1487 95),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u80 Z815 80),Z1866,Z2871,Z3953⟩,⟨Z1025,Z2031,(R u63 Z3272 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4067 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1087 18),Z2070,Z3460⟩,⟨Z342,(R u18 Z1293 18),Z2342,Z3735⟩,⟨Z633,(R u127 (R u95 Z1599 95) 127),Z2653,Z3898⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R Z2938 u59 59) u61 61),Z3977⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4097,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2135 34),Z3525⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R Z2380 u126 126),Z3786⟩,⟨Z681,Z1752,Z2696,Z3918⟩,⟨Z935,Z1959,Z2994,Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4129,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1218,(R u108 (R u107 Z2254 107) 108),Z3578⟩,⟨Z497,Z1439,(R u108 (R u80 Z2479 80) 108),Z3828⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1811 34),(R u62 Z2755 62),Z3937⟩,⟨(R u18 Z972 18),Z2011,(R u62 Z3197 62),Z4027⟩⟩,⟨⟨⟨Z310,Z4148,Z310,Z310⟩,Z1254,Z2307,Z3639⟩,⟨(R u107 Z558 107),Z1506,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u80 Z819 80),Z1877,(R Z2881 u55 55),Z3958⟩,⟨Z1038,Z2042,Z3321,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4072 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),(R u107 Z2093 107),Z3465⟩,⟨Z346,(R u18 Z1306 18),(R u62 Z2348 62),Z3756⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),Z2664,Z3902⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z2958,Z3982⟩⟩,⟨⟨⟨Z146,Z4106,Z146,Z146⟩,(R u95 Z1163 95),(R u108 (R u98 Z2154 98) 108),Z3540⟩,⟨(R u1 Z424 1),(R u95 Z1379 95),(R u63 Z2392 63),Z3792⟩,⟨Z722,(R u107 Z1777 107),Z2710,Z3923⟩,⟨Z941,(R Z1982 u55 55),(R Z3017 u126 126),Z4009⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4134,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1225,(R u108 (R u107 Z2258 107) 108),Z3589⟩,⟨Z517,Z1455,Z2512,Z3832⟩,⟨(R u80 Z806 80),(R u98 Z1828 98),(R u62 Z2768 62),Z3943⟩,⟨(R u18 Z985 18),Z2020,(R u62 (R Z3201 u61 61) 62),Z4031⟩⟩,⟨⟨⟨Z317,Z4154,Z317,Z317⟩,Z1265,(R Z2324 u111 111),Z3661⟩,⟨(R (R Z590 u16 16) u44 44),(R u62 Z1510 62),Z2598,Z3876⟩,⟨(R u80 Z823 80),Z1886,(R (R Z2906 u119 119) u128 128),Z3963⟩,⟨Z1046,Z2046,Z3328,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4076 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u107 Z2102 107),Z3491⟩,⟨Z353,(R u82 Z1332 82),Z2359,Z3761⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),Z2678,Z3908⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4110,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,(R u108 (R u107 Z2198 107) 108),Z3553⟩,⟨(R u65 Z446 65),Z1397,Z2435,Z3800⟩,⟨(R Z746 u16 16),(R u107 Z1789 107),(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨Z961,Z1988,(R (R Z3094 u44 44) u59 59),Z4017⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,Z1229,(R u108 Z2266 108),Z3595⟩,⟨(R u107 Z542 107),(R (R Z1471 u31 31) u61 61),(R Z2538 u97 97),Z3854⟩,⟨(R u80 Z810 80),(R u108 (R u98 Z1840 98) 108),Z2795,Z3947⟩,⟨(R u82 Z1007 82),Z2027,(R u63 (R u62 Z3266 62) 63),Z4036⟩⟩,⟨⟨⟨Z323,Z4159,Z323,Z323⟩,Z1277,Z2329,Z3684⟩,⟨Z621,(R u127 (R u95 Z1586 95) 127),(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨(R u80 Z829 80),Z1893,(R (R Z2910 u119 119) u128 128),Z3967⟩,⟨Z1059,Z2053,Z3339,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2059,Z3434⟩,⟨Z335,Z1287,(R u62 Z2335 62),Z3704⟩,⟨Z630,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1901 u97 97),(R (R Z2933 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4091,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3506⟩,⟨Z402,Z1349,(R Z2376 u126 126),Z3773⟩,⟨Z667,(R u98 Z1740 98),Z2690,Z3914⟩,⟨Z924,(R u98 Z1949 98),(R u62 Z2972 62),Z3997⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4126,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1192,(R u108 (R u107 Z2250 107) 108),Z3574⟩,⟨Z455,(R Z1415 u32 32),(R (R Z2461 u16 16) u44 44),Z3809⟩,⟨(R u80 Z752 80),Z1799,(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨Z967,(R (R Z2008 u111 111) u119 119),(R u62 Z3194 62),Z4024⟩⟩,⟨⟨⟨Z307,Z4144,Z307,Z307⟩,Z1247,(R Z2299 u61 61),Z3633⟩,⟨(R u107 Z554 107),Z1490,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R u80 Z816 80),Z1868,Z2872,Z3955⟩,⟨Z1027,Z2039,Z3317,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4069 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1094 18),(R Z2086 u43 43),Z3462⟩,⟨Z343,(R u18 Z1297 18),(R u62 Z2343 62),Z3739⟩,⟨Z634,(R u95 Z1600 95),Z2654,Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),Z2946,Z3978⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u95 Z1157 95),(R u108 (R u98 Z2145 98) 108),Z3536⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),(R Z2381 u126 126),Z3787⟩,⟨(R u80 Z701 80),Z1765,Z2697,Z3919⟩,⟨Z936,Z1962,Z2995,Z4006⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1222,(R u108 (R u107 Z2255 107) 108),Z3579⟩,⟨Z512,Z1441,Z2488,Z3829⟩,⟨(R u95 (R u80 Z758 80) 95),(R u34 Z1812 34),(R u62 Z2761 62),Z3938⟩,⟨(R u18 Z974 18),Z2013,(R u62 (R Z3198 u61 61) 62),Z4028⟩⟩,⟨⟨⟨Z314,Z4149,Z314,Z314⟩,Z1256,Z2311,Z3641⟩,⟨Z559,(R u62 Z1507 62),(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u80 Z820 80),Z1880,(R Z2883 u55 55),Z3959⟩,⟨Z1039,Z2043,Z3323,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4073 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),(R u107 Z2094 107),Z3467⟩,⟨Z347,Z1311,Z2351,Z3758⟩,⟨Z653,(R u34 (R u1 Z1666 1) 34),Z2665,(R Z3903 u32 32)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4107,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u95 Z1166 95),(R u108 (R u98 Z2157 98) 108),Z3542⟩,⟨(R u1 Z426 1),Z1381,(R u63 Z2396 63),Z3793⟩,⟨Z724,Z1778,(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨Z950,(R Z1983 u55 55),Z3071,Z4010⟩⟩,⟨⟨⟨Z244,Z4135,Z244,Z244⟩,Z1226,(R u108 (R u107 Z2259 107) 108),Z3591⟩,⟨Z518,Z1464,Z2513,Z3833⟩,⟨(R u80 Z807 80),(R u108 (R u98 Z1836 98) 108),Z2782,Z3944⟩,⟨(R u82 Z997 82),Z2021,(R u63 Z3235 63),Z4032⟩⟩,⟨⟨⟨Z318,Z4155,Z318,Z318⟩,Z1268,(R (R Z2325 u111 111) u125 125),Z3665⟩,⟨(R u108 (R u80 Z598 80) 108),Z1527,(R (R Z2615 u55 55) u59 59),Z3879⟩,⟨(R u80 Z824 80),Z1887,(R (R Z2907 u119 119) u128 128),Z3964⟩,⟨Z1048,Z2047,Z3333,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4077 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,(R u107 Z2103 107),Z3495⟩,⟨Z363,(R u82 Z1334 82),Z2362,Z3762⟩,⟨Z660,(R u98 Z1735 98),Z2679,Z3909⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),Z2965,(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4111,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1185,(R u108 (R u107 Z2200 107) 108),Z3559⟩,⟨(R u65 Z447 65),Z1398,(R Z2456 u44 44),Z3801⟩,⟨(R (R Z747 u16 16) u31 31),(R u107 Z1790 107),Z2732,Z3930⟩,⟨Z962,Z1991,(R (R Z3096 u44 44) u59 59),Z4018⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4139,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1235,(R u108 Z2269 108),Z3596⟩,⟨(R u107 Z545 107),(R (R Z1473 u31 31) u61 61),(R Z2539 u97 97),Z3858⟩,⟨(R u80 Z812 80),(R u98 Z1841 98),(R Z2804 u126 126),Z3949⟩,⟨(R u82 Z1009 82),Z2028,(R u63 (R u62 Z3267 62) 63),Z4038⟩⟩,⟨⟨⟨Z330,Z4160,Z330,Z330⟩,Z1280,Z2330,Z3686⟩,⟨Z622,(R u127 (R u95 Z1588 95) 127),Z2623,Z3883⟩,⟨(R u18 (R u1 Z833 1) 18),Z1894,(R Z2911 u128 128),Z3969⟩,⟨Z1064,Z2054,Z3341,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
