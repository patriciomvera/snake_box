import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 1612345298024710182) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1417385) (lf 3482023) (lf 1417385) (lf 1417385)) (node (lf 466985) (lf 3383707) (lf 466985) (lf 466985)) (node (lf 63228026216531) (lf 15436562534) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 13892968591) (lf 1630362445917274154) (lf 13892968591) (lf 13892968591)) (node (lf 15637749927) (lf 3293509) (lf 15637749927) (lf 15637749927)) (node (lf 8389107741) (lf 1425566) (lf 8389107741) (lf 8389107741)) (lf 1540279456911474758)) (node (node (lf 48929945346069) (lf 1657386792527724592) (lf 48929945346069) (lf 48929945346069)) (node (lf 15906349229) (lf 3318163) (lf 15906349229) (lf 15906349229)) (node (lf 15503909063) (lf 1523747) (lf 15503909063) (lf 15503909063)) (lf 14564368537)) (node (node (lf 88521357582479) (lf 68727329169461) (lf 88521357582479) (lf 88521357582479)) (node (lf 133053390684339) (lf 3482023) (lf 133053390684339) (lf 133053390684339)) (node (lf 15906611405) (lf 1491011) (lf 15906611405) (lf 15906611405)) (lf 1777825))) (node (node (node (lf 1630351) (lf 127558852591782) (lf 1630351) (lf 1630351)) (node (lf 125356406571176) (lf 3178789) (lf 125356406571176) (lf 125356406571176)) (node (lf 833265998702641304) (lf 12483428368) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119861130461395) (lf 15704342595) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 5570207763) (lf 129758144512170) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 3457359) (lf 1400875) (lf 1400875)) (node (lf 499761) (lf 13825720398) (lf 499761) (lf 499761)) (lf 119311441748119)) (node (node (lf 1269787) (lf 1666395641519816754) (lf 1269787) (lf 1269787)) (node (lf 96768768688270) (lf 3359079) (lf 96768768688270) (lf 96768768688270)) (node (lf 1663051) (lf 1425475) (lf 1663051) (lf 1663051)) (lf 1558296054712582170)) (node (node (lf 87421510402190) (lf 206715971502136) (lf 87421510402190) (lf 87421510402190)) (node (lf 16443154611) (lf 3473779) (lf 16443154611) (lf 16443154611)) (node (lf 114912858300559) (lf 1491045) (lf 114912858300559) (lf 114912858300559)) (lf 63229100089443))) (node (node (node (lf 891803995751956616) (lf 62129454243913) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 127005875314855) (lf 3375425) (lf 127005875314855) (lf 127005875314855)) (node (lf 103916399648939) (lf 12215058456) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368595) (lf 14630649946) (lf 14564368595) (lf 14564368595))) (node (node (lf 1237015) (lf 68727060930667) (lf 1237015) (lf 1237015)) (node (lf 128654538801323) (lf 3424599) (lf 128654538801323) (lf 128654538801323)) (node (lf 1745101) (lf 1876126) (lf 1745101) (lf 1745101)) (lf 118211594469526)) (node (node (lf 120409073885339) (lf 134156727894226) (lf 120409073885339) (lf 120409073885339)) (node (lf 3288670225) (lf 3391851) (lf 3288670225) (lf 3288670225)) (node (lf 129207314800843) (lf 1425509) (lf 129207314800843) (lf 129207314800843)) (lf 120960977551514)) (node (node (lf 2214830097) (lf 1711436585663037500) (lf 2214830097) (lf 2214830097)) (node (lf 828762948696850582) (lf 3473785) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 114363102445710) (lf 16241836146) (lf 114363102445710) (lf 114363102445710)) (lf 133056343867619))) (node (node (node (lf 1171471) (lf 128108407095464) (lf 1171471) (lf 1171471)) (node (lf 1384489) (lf 3506497) (lf 1384489) (lf 1384489)) (node (lf 103366643826842) (lf 11678220316) (lf 103366643826842) (lf 103366643826842)) (node (lf 16443449557) (lf 15704391786) (lf 16443449557) (lf 16443449557))) (node (node (lf 12282224791) (lf 130307833233612) (lf 12282224791) (lf 12282224791)) (node (lf 12684992683) (lf 3440987) (lf 12684992683) (lf 12684992683)) (node (lf 56630687948871) (lf 16241639538) (lf 56630687948871) (lf 56630687948871)) (lf 5973401625)) (node (node (lf 85837127663781805736280084) (lf 2007157) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1466419) (lf 3375473) (lf 1466419) (lf 1466419)) (node (lf 6241787981) (lf 1425520) (lf 6241787981) (lf 6241787981)) (lf 14832853205)) (node (node (lf 10805829785) (lf 3162371) (lf 10805829785) (lf 10805829785)) (node (lf 100617260679318) (lf 3416479) (lf 100617260679318) (lf 100617260679318)) (node (lf 62127843434513) (lf 14362820694) (lf 62127843434513) (lf 62127843434513)) (lf 1941733)))) (node (node (node (node (lf 1171593) (lf 127008828350631) (lf 1171593) (lf 1171593)) (node (lf 1482921) (lf 3547567) (lf 1482921) (lf 1482921)) (node (lf 466969) (lf 10604380176) (lf 466969) (lf 466969)) (node (lf 120410953392339) (lf 1523824) (lf 120410953392339) (lf 120410953392339))) (node (node (lf 113811198828687) (lf 1630361895557480490) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416589993) (lf 3342661) (lf 12416589993) (lf 12416589993)) (node (lf 103916399599773) (lf 1491102) (lf 103916399599773) (lf 103916399599773)) (lf 1540279456911474710)) (node (node (lf 7969714099905612644488) (lf 1657386792259289136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 96218744414351) (lf 3514795) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973352521) (lf 15704342563) (lf 5973352521) (lf 5973352521)) (lf 1794139)) (node (node (lf 87971601793174) (lf 134706483601589) (lf 87971601793174) (lf 87971601793174)) (node (lf 4094107701) (lf 3539313) (lf 4094107701) (lf 4094107701)) (node (lf 1504246261309063238) (lf 13825917006) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 1712289))) (node (node (node (lf 1368215) (lf 127008761233574) (lf 1368215) (lf 1368215)) (node (lf 1368103) (lf 3309861) (lf 1368103) (lf 1368103)) (node (lf 101717040857240) (lf 128652524994576) (lf 101717040857240) (lf 101717040857240)) (node (lf 133055538430163) (lf 13825343566) (lf 133055538430163) (lf 133055538430163))) (node (node (lf 15944596496403) (lf 129758144315562) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816082665643) (lf 3539279) (lf 102816082665643) (lf 102816082665643)) (node (lf 1441184869865881632) (lf 14362591318) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 118761685926086)) (node (node (lf 50029725442067) (lf 1666395641519685682) (lf 50029725442067) (lf 50029725442067)) (node (lf 96768768655502) (lf 3408231) (lf 96768768655502) (lf 96768768655502)) (node (lf 58829979639883) (lf 13825851470) (lf 58829979639883) (lf 58829979639883)) (lf 1558295504352788506)) (node (node (lf 1318945) (lf 206715971371064) (lf 1318945) (lf 1318945)) (node (lf 12685090997) (lf 3375481) (lf 12685090997) (lf 12685090997)) (node (lf 114912858267791) (lf 15436529766) (lf 114912858267791) (lf 114912858267791)) (lf 106994141370980030466244642))) (node (node (node (lf 900812294652559497) (lf 62129454243881) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12282355879) (lf 3408193) (lf 12282355879) (lf 12282355879)) (node (lf 103916399648923) (lf 12483493912) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804051) (lf 15704342629) (lf 14832804051) (lf 14832804051))) (node (node (lf 10671562903) (lf 68727060930637) (lf 10671562903) (lf 10671562903)) (node (lf 128655344107691) (lf 3490135) (lf 128655344107691) (lf 128655344107691)) (node (lf 125358554317000) (lf 15436333158) (lf 125358554317000) (lf 125358554317000)) (lf 1777753)) (node (node (lf 120409073901723) (lf 134156727894194) (lf 120409073901723) (lf 120409073901723)) (node (lf 7583703057) (lf 3441003) (lf 7583703057) (lf 7583703057)) (node (lf 119860593524939) (lf 1876142) (lf 119860593524939) (lf 119860593524939)) (lf 120410617757850)) (node (node (lf 2214797329) (lf 1711436585662906428) (lf 2214797329) (lf 2214797329)) (node (lf 101167352135846) (lf 3187075) (lf 101167352135846) (lf 101167352135846)) (node (lf 113813011087502) (lf 1491068) (lf 113813011087502) (lf 113813011087502)) (lf 133056612303075))) (node (node (node (lf 10671497359) (lf 1925227) (lf 10671497359) (lf 10671497359)) (node (lf 3825606697) (lf 3522881) (lf 3825606697) (lf 3825606697)) (node (lf 103366643761306) (lf 12215091228) (lf 103366643761306) (lf 103366643761306)) (node (lf 16443482325) (lf 16241279088) (lf 16443482325) (lf 16443482325))) (node (node (lf 14429708439) (lf 130307430383788) (lf 14429708439) (lf 14429708439)) (node (lf 15906218155) (lf 3473755) (lf 15906218155) (lf 15906218155)) (node (lf 13893181639) (lf 1294460) (lf 13893181639) (lf 13893181639)) (lf 14564384981)) (node (node (lf 85837127663781805736280076) (lf 8389566579) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816619602099) (lf 3408241) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832738507) (lf 16241770610) (lf 14832738507) (lf 14832738507)) (lf 14832853197)) (node (node (lf 10805829777) (lf 3293443) (lf 10805829777) (lf 10805829777)) (node (lf 1515577) (lf 3441021) (lf 1515577) (lf 1515577)) (node (lf 14027448465) (lf 14631256154) (lf 14027448465) (lf 14027448465)) (lf 2007269)))) (node (node (node (node (lf 1237135) (lf 127558852821190) (lf 1237135) (lf 1237135)) (node (lf 1876137) (lf 3490077) (lf 1876137) (lf 1876137)) (node (lf 101717107974297) (lf 11678122000) (lf 101717107974297) (lf 101717107974297)) (node (lf 133605092925651) (lf 16241868914) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 114909770817673) (lf 130307900334283) (lf 114909770817673) (lf 114909770817673)) (node (lf 15637815465) (lf 3359055) (lf 15637815465) (lf 15637815465)) (node (lf 103915929829532) (lf 1523870) (lf 103915929829532) (lf 103915929829532)) (lf 1540279456911376406)) (node (node (lf 7969822190145161576596) (lf 1990771) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 792729753094504590) (lf 3162467) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15638012103) (lf 1491118) (lf 15638012103) (lf 15638012103)) (lf 1558296054712647754)) (node (node (lf 87971601793166) (lf 134705476960436) (lf 87971601793166) (lf 87971601793166)) (node (lf 3825639445) (lf 3359091) (lf 3825639445) (lf 3825639445)) (node (lf 1504246261309063182) (lf 14362787926) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 120960776274080))) (node (node (node (lf 1630359) (lf 1908841) (lf 1630359) (lf 1630359)) (node (lf 161630893957154) (lf 3309863) (lf 161630893957154) (lf 161630893957154)) (node (lf 101717040758936) (lf 10604445720) (lf 101717040758936) (lf 101717040758936)) (node (lf 1744981) (lf 15369683030) (lf 1744981) (lf 1744981))) (node (node (lf 29139004497941) (lf 129207784521898) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167055019) (lf 3359063) (lf 129205167055019) (lf 129205167055019)) (node (lf 11953940565911115726914) (lf 14631026778) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 118761685926038)) (node (node (lf 50029725442059) (lf 1666395090623021106) (lf 50029725442059) (lf 50029725442059)) (node (lf 96218677297294) (lf 3506535) (lf 96218677297294) (lf 96218677297294)) (node (lf 50033081278475) (lf 14362722390) (lf 50033081278475) (lf 50033081278475)) (lf 120960977617098)) (node (node (lf 18143888220177) (lf 206715166064696) (lf 18143888220177) (lf 18143888220177)) (node (lf 16443187381) (lf 3424633) (lf 16443187381) (lf 16443187381)) (node (lf 114363102478534) (lf 15704965226) (lf 114363102478534) (lf 114363102478534)) (lf 133606435250403))) (node (node (node (lf 15944059559947) (lf 7584161865) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005875364007) (lf 3440961) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816351084699) (lf 128653061865496) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443416787) (lf 1876080) (lf 16443416787) (lf 16443416787))) (node (node (lf 100615985504407) (lf 68727060930605) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094042157) (lf 3359067) (lf 4094042157) (lf 4094042157)) (node (lf 1630279) (lf 15704768618) (lf 1630279) (lf 1630279)) (lf 5973401685)) (node (node (lf 119859250954395) (lf 134156727763122) (lf 119859250954395) (lf 119859250954395)) (node (lf 97318524526737) (lf 3457387) (lf 97318524526737) (lf 97318524526737)) (node (lf 128656686547147) (lf 15436464230) (lf 128656686547147) (lf 128656686547147)) (lf 1810525)) (node (node (lf 88521357631633) (lf 1711436585126035516) (lf 88521357631633) (lf 88521357631633)) (node (lf 101167352135830) (lf 3375485) (lf 101167352135830) (lf 101167352135830)) (node (lf 1712209) (lf 1523779) (lf 1712209) (lf 1712209)) (lf 1876195))) (node (node (node (lf 11745353871) (lf 1630362445917470794) (lf 11745353871) (lf 11745353871)) (node (lf 11879653543) (lf 3547567) (lf 11879653543) (lf 11879653543)) (node (lf 102816283967642) (lf 12483526684) (lf 102816283967642) (lf 102816283967642)) (lf 14832803989)) (node (node (lf 118209782210711) (lf 1657386792527921232) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685025453) (lf 3490139) (lf 12685025453) (lf 12685025453)) (node (lf 14430101703) (lf 1425443) (lf 14430101703) (lf 14430101703)) (lf 14564384969)) (node (node (lf 88521357615255) (lf 8389566549) (lf 88521357615255) (lf 88521357615255)) (node (lf 133602945179827) (lf 3441009) (lf 133602945179827) (lf 133602945179827)) (node (lf 15906480331) (lf 1425532) (lf 15906480331) (lf 15906480331)) (lf 14832803997)) (node (node (lf 10805780625) (lf 3326211) (lf 10805780625) (lf 10805780625)) (node (lf 3825639449) (lf 3473789) (lf 3825639449) (lf 3825639449)) (node (lf 941365585509941392) (lf 1523813) (lf 941365585509941392) (lf 941365585509941392)) (lf 1612345848116297798)))) (node (node (node (node (lf 1368207) (lf 127558852821158) (lf 1368207) (lf 1368207)) (node (lf 1482925) (lf 3522845) (lf 1482925) (lf 1482925)) (node (lf 101717107875993) (lf 12214992912) (lf 101717107875993) (lf 101717107875993)) (node (lf 133605361361107) (lf 1523836) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 114910844690577) (lf 129758144512202) (lf 114910844690577) (lf 114910844690577)) (node (lf 15637881001) (lf 3408207) (lf 15637881001) (lf 15637881001)) (node (lf 499769) (lf 1294403) (lf 499769) (lf 499769)) (lf 1540278906820018198)) (node (node (lf 7969822186296669536392) (lf 1666395641519816786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 96768768688294) (lf 3309923) (lf 96768768688294) (lf 96768768688294)) (node (lf 14027399305) (lf 1523886) (lf 14027399305) (lf 14027399305)) (lf 1558296054712647706)) (node (node (lf 87971601760398) (lf 206715971502168) (lf 87971601760398) (lf 87971601760398)) (node (lf 12416622771) (lf 3424627) (lf 12416622771) (lf 12416622771)) (node (lf 1504246261309030414) (lf 14631223386) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 1859683))) (node (node (node (lf 1630375) (lf 7584161895) (lf 1630375) (lf 1630375)) (node (lf 100617059377319) (lf 3350935) (lf 100617059377319) (lf 100617059377319)) (node (lf 101716906541208) (lf 11678187544) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973385299) (lf 14362214486) (lf 5973385299) (lf 5973385299))) (node (node (lf 116560313417877) (lf 1941613) (lf 116560313417877) (lf 116560313417877)) (node (lf 102266259734699) (lf 3408215) (lf 102266259734699) (lf 102266259734699)) (node (lf 1745097) (lf 1294437) (lf 1745097) (lf 1745097)) (lf 118761685827734)) (node (node (lf 102815008792731) (lf 133605898215603) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450033) (lf 3359083) (lf 1450033) (lf 1450033)) (node (lf 129207314784459) (lf 14631157850) (lf 129207314784459) (lf 129207314784459)) (lf 120960977617050)) (node (node (lf 2214830105) (lf 1711436585663037532) (lf 2214830105) (lf 2214830105)) (node (lf 16443220149) (lf 3449251) (lf 16443220149) (lf 16443220149)) (node (lf 114363102478478) (lf 1491056) (lf 114363102478478) (lf 114363102478478)) (lf 128658297356515))) (node (node (node (lf 24740957921293) (lf 7584161833) (lf 24740957921293) (lf 24740957921293)) (node (lf 15503646887) (lf 3473729) (lf 15503646887) (lf 15503646887)) (node (lf 103366643826858) (lf 10604478492) (lf 103366643826858) (lf 103366643826858)) (node (lf 14832836821) (lf 15435956326) (lf 14832836821) (lf 14832836821))) (node (node (lf 12282175639) (lf 130307900154029) (lf 12282175639) (lf 12282175639)) (node (lf 11879686315) (lf 3391835) (lf 11879686315) (lf 11879686315)) (node (lf 56630687899719) (lf 1294448) (lf 56630687899719) (lf 56630687899719)) (lf 5973401673)) (node (node (lf 1286173) (lf 133605831098546) (lf 1286173) (lf 1286173)) (node (lf 97318323159184) (lf 3506539) (lf 97318323159184) (lf 97318323159184)) (node (lf 1679437) (lf 15704899690) (lf 1679437) (lf 1679437)) (lf 68725718605853)) (node (node (lf 10805829789) (lf 14020088509751603462204) (lf 10805829789) (lf 10805829789)) (node (lf 101167352037526) (lf 3391869) (lf 101167352037526) (lf 101167352037526)) (node (lf 62127843434569) (lf 13825949774) (lf 62127843434569) (lf 62127843434569)) (lf 1908965))) (node (node (node (lf 13892837519) (lf 1630362445917470762) (lf 13892837519) (lf 13892837519)) (node (lf 12416524455) (lf 3178821) (lf 12416524455) (lf 12416524455)) (node (lf 1548349) (lf 1294371) (lf 1548349) (lf 1548349)) (lf 16443416725)) (node (node (lf 14429905047) (lf 1657386792527921200) (lf 14429905047) (lf 14429905047)) (node (lf 15906250925) (lf 3539291) (lf 15906250925) (lf 15906250925)) (node (lf 15503843527) (lf 1490979) (lf 15503843527) (lf 15503843527)) (lf 14564384921)) (node (node (lf 88521357615247) (lf 8389566517) (lf 88521357615247) (lf 88521357615247)) (node (lf 133603213631667) (lf 3457393) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906513101) (lf 1523894) (lf 15906513101) (lf 15906513101)) (lf 1810593)) (node (node (lf 10773348927599370633250) (lf 3449251) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 3825541145) (lf 3539325) (lf 3825541145) (lf 3825541145)) (node (lf 1728595) (lf 1876154) (lf 1728595) (lf 1728595)) (lf 1612345848116297766)))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (w 0x90c1cec0d30609 0xe8618082c8873f 0xbb2141c2830535 0xbbc16e429b85de) (w 0x83c13343a385da 0x9fc176826a874b 0x7f41d082ea874f 0xa2a1d4c20f074a)) (q (w 0x4b403f82a10582 0xeb605082188757 0x421d7c30105b1 0x3320a3c169028e) (w 0xec60498169815a 0xdc1d9c09301ed 0xede06f8116876b 0xe7a1dcc08b01f1))) (q (q (w 0x1ec033439f841e 0xef601e80688777 0xb221dfc0ed04c9 0x81a1e0c23d075e) (w 0xb8415443c3812a 0xbdc17c82928553 0xad618082b4878b 0xab2158c2ef0561)) (q (w 0x25407c43c78602 0xbde17c82f68793 0x1a21e5c1fb04a5 0x2b411543cd80a6) (w 0xf460118068879f 0xa921e9c1ed0451 0xbe415b43d58602 0xabe0e382af056f)))) (q (q (q (w 0x3321ebc0950411 0x4841ae43d9812a 0x7a419a43db8632 0xa0416f43dd8672) (w 0xb3e18082ce8503 0x42a1efc13f02e1 0xb9a085c10d0106 0xc04172410d85de)) (q (w 0x74c0ad815485cb 0xb3c17a415b839e 0xb9e175826c83a7 0xbb4139827f05f5) (w 0x39c075811884ff 0xa24179827887c3 0xbaa13cc07f0002 0xcea124c24905ca))) (q (q (w 0xbdc16d428984b6 0xf9605b80b287c7 0xa920f8c1f503e1 0xb8416a42a5875e) (w 0xb4617c82d085ab 0x5c217cc39d06b1 0x8c412043af83c6 0xfa60ed81d087cf)) (q (w 0xfae005800f0361 0x19a1f6c02302dd 0x3c0d743ef83c6 0x6ec0de813287e3) (w 0xfce09e81b0837b 0x9aa1fac081021d 0x5ac03343f78372 0xfe606f80f882d7))))) (q (q (q (q (w 0x7ba1fdc0df0239 0x66c12841ef83ea 0xffe10181f087fb 0x8720aac1550399) (w 0x3bc08b41cd8462 0xe403440ef81d2 0xa8e151812c8803 0x814201c00f040d)) (q (w 0x8ec202c0810432 0x102609881ed080f 0x9c21e0c3c103f9 0x964134835d024e) (w 0xb2418082eb05ea 0x2ec11681e703fa 0xd4c1ac823b041e 0xc82093c131045e))) (q (q (w 0xe8c11e440b80f2 0xd541ac820f074a 0x6ac00681ac8747 0x4c41a981bd0357) (w 0x4d40ba816c881b 0xd5411781270746 0x4e409343a384b2 0xd541d1840f8696)) (q (w 0x104606f83468747 0xd341d1841384aa 0x240b643a3881a 0xe8c1a2441582de) (w 0xbc407d82688747 0xb7c00182e1008e 0x83c09a823d02e6 0x10540ba8359024e)))) (q (q (q (w 0x103c0cf8259045e 0x6cc0dc830f006e 0xd341d183450826 0x9c2023c355081a) (w 0xb7417d823f0252 0x83c1d282ed05de 0xd7412c835506b2 0x4a62088344824f)) (q (w 0x11c112819f84ae 0x89608a80ae808f 0x11a16fc117068d 0x3da023c3530812) (w 0x992170c00f001a 0x2c07a40e981d2 0xefc1a280f305e3 0x11c1d1c12904aa))) (q (q (w 0x3a412b404786a6 0x47c16f40e984a2 0xe7400d806685bf 0xbbc16e823f0642) (w 0x784081826d05da 0x6cc0d481bf061e 0xf41f880f88353 0xd141a3832101be)) (q (w 0xd541ac820f0352 0xb14179829e8353 0x5dc12e81eb025a 0xb3411e83a503fa) (w 0xc0416182d905d6 0x83c0d082ad0566 0x7ac1e041778272 0xc141608179058e)))))) (q (q (q (q (q (w 0x4b4187807d0542 0x6dc0da81b903ca 0xd2c09c81770366 0xd740d4834d082a) (w 0x55c0ae816102be 0x9141a8833d0692 0x11c0bf822f0436 0x1f61aa8359041e)) (q (w 0x3041a283b7068d 0x1f41a9823b0176 0x30605180f680fb 0x7420abc1490459) (w 0x58411b822d044a 0x7b40c3813302ba 0x8141d6820a82bb 0x70c0c4804682bf))) (q (q (w 0xd4c0f6815f0282 0x4c4203416180fa 0x1f41a981ed02c2 0x20c10c840282c3) (w 0x61c0ae825304ca 0xd4c0af8161069e 0x11e03e81ed008e 0x1f61908053068d)) (q (w 0x20e190803d0689 0xaf20aec3530745 0x6ec0d541618586 0x6a601c806282ef) (w 0x4a412a41ab80ee 0x6de0a98226836b 0x7ae07c800700cd 0xc841a2840b006a)))) (q (q (q (w 0x3cc04c810e83fb 0x7fc146808b011a 0xc0415082c90582 0x8cc1758137025a) (w 0x6e409382670752 0x79c1a281fd061e 0xd64107812904ae 0x6341a8833d0692)) (q (w 0xd74131825906aa 0x2361a681b502ba 0x236046817702b9 0x6d204cc07b0641) (w 0x4e40b141278332 0x45420280ae825b 0x57c09f8153039e 0x95c12881310336))) (q (q (w 0x89c1a980e906a6 0x11c04683d303da 0x7fc01883b8811b 0xc0415682c90346) (w 0x6e4081826d05d6 0x83c1a281fd061e 0x4a412981e706b2 0x4cc0ca835502fe)) (q (w 0x2be1a6808d06a6 0x99209bc1fb077d 0x7dc10c415d83f6 0x6360fc823a82ef) (w 0x51a0ccc1f90471 0x9ec000413b8276 0x613e8000828f 0xa1203fc28b00fd))))) (q (q (q (q (w 0xa7414341f98586 0x51e160814683f7 0x7ca000c28f0001 0x61405741f383ea) (w 0x2be1a9808d0266 0x1c0d781e100cd 0x20c0c2c0f9001e 0xc8409483450312)) (q (w 0x53c03e81d083fb 0x23409881fd03b6 0x4fc0af40af815e 0x54e099818702a6) (w 0x53c0af81410311 0x2341a981530262 0x2bc02381ed044e 0x236205830e808f))) (q (q (w 0x67a057c14b0259 0x94a096c04703de 0x7bc09681950252 0x4b61a98133008e) (w 0x2c20a0c1430755 0x50e08e81190172 0x7bc1a981fd01d1 0x3a60968131008e)) (q (w 0x1f40948143068d 0x3a602380e9025b 0x95a0a1c19307f9 0x7320a9c253032a) (w 0x79c0a5827503a6 0x7740a1834f07b6 0xd7411881d503b2 0xf6c02781188287)))) (q (q (q (w 0x95412c8271023e 0x4a4190834705fa 0xd7411881cd05aa 0x54a08fc35906ae) (w 0x47c0f381958252 0x50c0aa834f0296 0xd4c09983590696 0x2c20a1c04706ae)) (q (w 0x46408e83190246 0x72c0e2804903ae 0x73416b834702c2 0xd5c1ac81e7049e) (w 0x52c0ca811d82fe 0xd2c1ae8187069e 0x4cc0a1804706ae 0x66c0da412386a6))) (q (q (w 0x9c405482de8287 0xb6c16782f7043e 0xe74120415585b2 0x3e20cac17502f6) (w 0x5b40b7820300c2 0x5240aa819503ca 0x9540f38259023e 0x4a4190834504ae)) (q (w 0xd641ab835d0462 0x5ca030c1270286 0x7c08e8149027e 0xd74094832102a6) (w 0x48c0308187069e 0x11c1a9813301d2 0x47604b80f680c3 0x624041809701f1))))))) (q (q (q (q (q (q (w 0x2c4077411f868a 0x47c12a815d010e 0x3a402383470252 0x1860e180610262) (w 0x3a612083e304e1 0x872077c17f04a9 0x11c096411f85a2 0x112023c061069e)) (q (w 0x3ec081830f006a 0xa6c190834504d2 0x77c1ed827305f6 0x6740cb835d03aa) (w 0xd741ad825b03ba 0x83c02383530266 0x69a022c35506b2 0x57c03181350062))) (q (q (w 0x91c02481e70642 0x1861a98181038e 0x1841a680830359 0xbd41e382b505ca) (w 0x7540ef83db04e6 0xd74023835b04b6 0xd3c0ee8193032e 0x1141a9813303b2)) (q (w 0x79c11781b6808b 0x43417a824704de 0x48e0e382b9056a 0x2bc0a5811f054d) (w 0x6dc1ab81e90462 0xb32057c34f0696 0xb94030411f82c2 0x18617a83c7056a)))) (q (q (q (w 0x58a093c2830255 0xc82096c23d054a 0x55c096414380ee 0x6dc117818d0176) (w 0xd540f8820f0272 0x9ca05dc34b06b2 0x96c0eb812100c2 0xd1402781a880c3)) (q (w 0xc64096c3470642 0x70c05d806102ab 0x5d4023835b06ba 0xbf4140839e8177) (w 0x484030827306aa 0x55e12d835903ae 0xc84027801f00c9 0x8bc113415d868e))) (q (q (w 0x91c137814903ce 0xad417282f7038a 0xc620afc2910526 0x55e0bd815702ba) (w 0x1140f281750176 0x2ee023835b06ba 0xe7409581030119 0xf6c0eb809902be)) (q (w 0x2ec03581430632 0xd6c0c0835d04b6 0x48a046c359008e 0x6b4031817f0092) (w 0x70c0eb83210106 0xd6c1ae825b02aa 0x5ac0d740bb808e 0x2ec091c3210106))))) (q (q (q (q (w 0x2341a6804503ca 0x75c0af812a8177 0xf6c1ce810302fe 0x1ec18781ad0632) (w 0xc84205808300ee 0x2ec035835d04b6 0x11c1ad808d069a 0x18418c408d86b2)) (q (w 0xd6c057812d06aa 0xd741ac81c3008e 0x11c1ad815702ea 0x1861a6817506ba) (w 0x48c033801b02f9 0x79403083210106 0x11c0cc81f3008a 0xf1413b4061811a))) (q (q (w 0xf6c1ce812b03ae 0x1dc03d81030632 0xd742058321061e 0x96c118806100d6) (w 0xd6c046835706ba 0xd12030c359008e 0xc406c832103d6 0xf1c17281a30496)) (q (w 0x40c12d826b05d6 0x70418781b306ba 0x1840dd834d0302 0x11c1ad83530266) (w 0x48413f826a8107 0x20a046c25b03ae 0x6a2030c06103c2 0x20e190834500fa)))) (q (q (q (w 0xd3414a81b9074d 0x73c1ed81830256 0x1f4081807704b6 0x1ac190839d06ba) (w 0x20c04c840b061e 0xd4c099804706b6 0x1841a78359008a 0x11e01d8066808b)) (q (w 0x18611a82330755 0x6c2041c10d0571 0xd4c04440998012 0x2ee1e381a2815f) (w 0x48e1058145040d 0x3ca096c1390341 0x39c070413381be 0xe404b80f901ee))) (q (q (w 0x4bc098804481c3 0x4b60c0812c808b 0x6c208cc0df0231 0x7c034412f82fe) (w 0x5160c8818a8263 0x19a0aac1810341 0x8ac1b64157806a 0x6ba0aec22f0462)) (q (w 0x741a2415f837e 0x49e09382aa82c7 0xd8a0b5c00b0195 0x5b60a4814b02e6) (w 0xdca0bac1d706e5 0xaec16a82210462 0xdb40b681750392 0x2b418d836706de)))))) (q (q (q (q (q (w 0x33402780530152 0x2c006834506be 0xc1c1dd804902c6 0x85c030400b82c6) (w 0x14c1af4061842a 0x5c014827882db 0x71c0728101002a 0xad4095805b00b2)) (q (w 0xbfc17a828303f6 0x72408f81fe8053 0x524045836b03ce 0x57406683d30452) (w 0xdc4030836d015a 0x96c12f822f0462 0xa4139827504ba 0x5d40908055068a))) (q (q (w 0xda419f836100ae 0x34c1b9804902c6 0x5b41b3800b06de 0xc6c027835e8053) (w 0xcc18840298052 0xa4035806700e6 0x182005c1630016 0x9b4120825d04be)) (q (w 0xa5c14d828104d6 0xd8c0958179052a 0x4840dc810301a6 0xdbc18381710636) (w 0x1ec0f1807706e6 0xcc00683650622 0xda419f83610076 0x2c032806b00d2)))) (q (q (q (w 0x604157400b82c6 0xf94066402982aa 0x2c19140618196 0x1ce1e382e680cb) (w 0x6ba072c149079d 0x25407b4101828a 0xfcc0c881ae823f 0x94009413d827a)) (q (w 0x1c004820a8027 0x5560d981ae804b 0xf7a0aec03901ed 0x45407c4163803e) (w 0x9e20b8c0cd02db 0x16200ac015002e 0x90a00bc04b0056 0x53c1f4404b82f2))) (q (q (w 0x32400380c6829f 0xcc404480ab0193 0xc9408381050642 0x3940b241758646) (w 0x8c41ea80e5866a 0x1c409580e90522 0x392074c1790242 0xba414082a907ce)) (q (w 0x14419681810496 0x5e412d80e9062e 0x1440af832a80a3 0x2401083290676) (w 0x37c06683390032 0xdc181833701b2 0x2fc06a81170126 0x5d406780fb016e))))) (q (q (q (q (w 0xde1908323064a 0x46a028c3310111 0x14405b80bd006e 0xc8c083810502ea) (w 0x9241344037864a 0x37c19c83dd0512 0x54c09b40bf81b2 0x2f406440cf84a6)) (q (w 0x39600e80ca8193 0x45a074c01d00d1 0x27c063413781d6 0x1e4031415f8146) (w 0x2c01b4165806e 0xdc019816482eb 0x4de07381368067 0x316051809f0189))) (q (q (w 0x5d40b2c0930199 0x5f603c806682f7 0x5ee01b801d02f5 0x10c0d9808d06b9) (w 0xc6407d8045005e 0xc00383f906b6 0xd4082800380be 0x13c03e834f02ea)) (q (w 0x5ec0198037068e 0xdc0ba803502fa 0x10e00e8164805f 0x1f601a801d02f9) (w 0xd40be408d815e 0xd3c001803702ea 0xd4029804f0156 0x414083802f011a)))) (q (q (q (w 0xe01b803302ea 0xc1a3809301c9 0x414083808d016e 0xe017803702ea) (w 0x43c04980e701f1 0xd1a017c003068e 0xce051809f01ca 0xd7c019803d005d)) (q (w 0xce00e8046805f 0xd61f5800f0201 0x3a201bc09302e1 0x24c07c403b8076) (w 0x174001810b008f 0xcc017803b022a 0x31409b81088067 0xc0178033003a))) (q (q (w 0x46a019c0330086 0x4dc087403b80be 0x10e001802f013e 0x50c08780810249) (w 0xd1400180f901ce 0xf407c811300c6 0x1760198345005e 0x17e00481010131)) (q (w 0xbc021805d0075 0x18c029805e8077 0xf402183f90076 0xee0178033068a) (w 0xfe402980450315 0x6b2022c345007a 0x19c1de804503c2 0xd1401e802f0076)))))))) (q (q (q (q (q (q (q (w 0x46a01dc0430066 0xfac07c404380a6 0x6c400483bd022a 0xc0874045807a) (w 0x2c40a781bc80bb 0x39c02e8081010a 0x6441fc80f90316 0x1a400481af000e)) (q (w 0xd1401d8045007a 0x612022c02f0066 0xf401d8045022a 0xbe019802f068a) (w 0x5aa019c25901dd 0x5640a0403b800a 0x8f405a809b01c6 0x11611f827104de))) (q (q (w 0x57a02ec1ff0665 0x5ba02fc0810166 0x6e4189408182a2 0x29405080ca810b) (w 0xfe01f8046811b 0x3da04cc0930195 0x48c0bb4005800a 0x1cc0d2409b840e)) (q (w 0x572039c139041e 0xf5c19940a18126 0x3c2058c1350272 0x33a05ac0930072) (w 0x7d404440c581be 0x36e06d8088819f 0x164015802d0029 0xbc4099401580b6)))) (q (q (q (w 0x24104402b81be 0x16e01080cc805b 0x9a4123818f0089 0x43416c82f504ce) (w 0x87c16982cf0536 0xc7c19383dd041e 0xce419a8231065e 0xc8c01d83f8808b)) (q (w 0x3e2071c3250642 0x2ac19880db0076 0x3be19083250646 0xbac078c28904d5) (w 0x56a082c3c70203 0x4b40d0832d02fe 0xc8405683230162 0x402083c329064a))) (q (q (w 0x24097824d05ca 0x24c01f80cb01b2 0xc8c07d83210076 0x3c607d80f08203) (w 0x172084c1730651 0xbac04580950742 0x834053826d01de 0x17607d83210646)) (q (w 0x1440f780ed04a5 0x37c071808f012a 0xc8405580ad0646 0x24c19040e3864a) (w 0x240aa410b8646 0xccc1ee81010076 0x42c0f980cb004a 0x9141908325015a))))) (q (q (q (q (w 0x3e408a81068013 0x29c01081050076 0x9419980ef0372 0xc3407d83230196) (w 0x2b412281f30006 0x241958321064a 0x2c40a481088043 0xb3c1008223026a)) (q (w 0x17407882eb0742 0x30c19983dd0372 0xc8c010808b012a 0xc9405683350152) (w 0x914001830d0642 0x322004c0090656 0xc9407580510156 0x21c08740218642))) (q (q (w 0x11419b40258006 0x7bc06283390512 0xc9405680a90666 0x5fc05d40458642) (w 0x7cc136825505d6 0xf5c10581b9041a 0xc401f800d0656 0x2b4022809501f2)) (q (w 0xc3407d8325022e 0x14407683210006 0xcc4010802501b6 0x2419c4021864a) (w 0x8419d400981c6 0x27c00480c68043 0xc8c01083210146 0x1600380048013)))) (q (q (q (w 0x2400281650641 0x23406d40078646 0xcc4049800501e6 0xc8405583230012) (w 0x2fa010c007064a 0x3cc19b820f0206 0x841e183330126 0xc8c00483b5061a)) (q (w 0xc9419080ad03e6 0x24192802b000e 0x24406d40078646 0x9ca004c0f501ee) (w 0x47a010c1c70066 0x21c1fa4025807a 0x29c01d811e8067 0xf0c04a809b014a))) (q (q (w 0xfe01c83f88077 0x1c1b28039008d 0x742004045869a 0x1141a68007022a) (w 0x282023c37906ca 0xc019405182be 0x14406d80a100bb 0x1c1a68045008e)) (q (w 0x1161bc838d06ca 0x622023c0d30095 0x82028c25702a6 0x1fa010c2f7056e) (w 0x4e4100408781fe 0x26e05b8088811b 0x19a052c3950111 0x25c0ae40a9800a)))))) (q (q (q (q (q (w 0x2c601e8184815b 0xd200ac06d0029 0x2a201ac03d00a6 0x2141bc406d807a) (w 0xdec0eb831c810b 0x2de01780a08153 0x142036c02f00d9 0x3c1d7405181be)) (q (w 0x4f40c583f2801f 0x2fe02a80628177 0x722043c0fd010d 0xac01a40c3809a) (w 0x72a015c02f02ba 0xb201ac24d0106 0x82a016c091014e 0x96c1fb4083812a))) (q (q (w 0x31600280688123 0x82064c0d30481 0x3fc00a402183ae 0x38e0eb81210256) (w 0x31c0af80bd0149 0x3e2052c09301d6 0xecc04980a50222 0x52c0f48034814b)) (q (w 0xe2c1cb80490732 0x16c1ec806902d2 0xe440c080d9003a 0x2dc1c780a50086) (w 0x3e404983f90736 0x45407440358126 0x24c003803501f2 0xd401c8336806b)))) (q (q (q (w 0x10e0bc8166806b 0x22604f83e10111 0x3e033800f07f1 0x3ec0018091061d) (w 0x2961ae834501ea 0x8a411783db04e9 0x45412681e906ae 0x43417a80a501b2)) (q (w 0x71c15c82b50536 0x75c05d834d0302 0x7c41aa835b06ba 0x7c0278319001e) (w 0x124029834f0072 0x3e0038347068a 0xc09d80a70025 0x25c104801102e6))) (q (q (w 0x19c0b1813f015a 0xd1401c801f001e 0xe41a2400f800e 0x1c1a5800f0262) (w 0x24c0b6805a801f 0x24c030401187a2 0x4601c80230022 0xec41bd40138436)) (q (w 0x4601180110102 0xe41e883b100a9 0x7e0e180570046 0x7ec00a80d101c5) (w 0xc540e482bf0506 0xe41e8817d0092 0x7c1c983430712 0x524090802300e2))))) (q (q (q (q (w 0x7e009801107da 0x7c18583b10611 0xfba009c0230026 0x2d200fc0230072) (w 0x2ac08a80d70146 0x24c02d80cb00c2 0x15e011803907a2 0x1c032801f0025)) (q (w 0xfbc0084013801e 0x19400981d70072 0x4600780070046 0x194009c039000d) (w 0x15e1d88056803f 0x7c0338077063a 0x19400380230022 0x8c02b4011801e))) (q (q (w 0x1c0328011070e 0x54402a4011801e 0x24c066816d0166 0x9c1f6802307a2) (w 0x8c033807501aa 0x8c00880990072 0x46032800f000e 0x3c032803706ed)) (q (w 0x7400380690022 0x19401c800f000e 0x33c1e5400f800e 0x37c1fd80b90112) (w 0x3e408c80eb013e 0x3a008c0df01ea 0x1bc071401f80e6 0x9e08183128047)))) (q (q (q (w 0xe1a01bc09d0181 0xf2202ac31d0242 0x79c0f8824d01b2 0xbc0034057848a) (w 0x1860bc80c880b7 0x48401180d10029 0x29c06d401583ae 0xcc0fb80f701f2)) (q (w 0x5c4034402381ee 0xe4019c01d0126 0x1c6050800680cf 0x20c006803301c1) (w 0x17c06e810e80e7 0x47c1e483f90006 0x17e04a81f30026 0xe1403ac01d02d1))) (q (q (w 0x1c04a805f03da 0xfc003405f80ca 0x17c1ad8097068e 0x2c4028403f80ca) (w 0x1461a3835b01be 0x26a012c05b0049 0xec028405f81ce 0x1c0e18065007e)) (q (w 0x81c00680228077 0x91403983470416 0x25c001803b000e 0x25c170820a801b) (w 0x5140d8400d801a 0xf407b83ff035e 0xbac048402380b6 0x364126803d85ca))))))) (q (q (q (q (q (w 0xc187809701f2 0x6040f3811d01f6 0x9140068023069a 0xe401d81c3000e) (w 0xf402b4023800e 0x3ec02283130302 0x1d400380390006 0x8c04a802502ba)) (q (w 0x914003800d03e6 0x36003800b0076 0x8e1a3804f0355 0x28407c803700bd) (w 0x24c1bf80cd0196 0x960038039003a 0xd7a01bc401000d 0x13c0744025804a))) (q (q (w 0x1c01c8007004a 0xcc003402580ca 0x1c00580130067 0x1fc02681468077) (w 0x84c11a801501fa 0x12c03080170256 0x1e4184831301a6 0xa0c0fd828100f6)) (q (w 0x1c00782ff05fa 0x1ac1ba837d0682 0xa8c130807e802b 0x4aa01ec2110426) (w 0x11c1718283010e 0x3c0a38001007a 0x534061400181a6 0x7e40b080170002)))) (q (q (q (w 0x9c0954001801e 0xc4c06980010532 0x1c03d80790612 0x1ac1ba837d0682) (w 0x9cc13a82350466 0xc740068381002a 0x9402a81c30152 0x601d83830076)) (q (w 0xe0c00f8031017d 0x940e18085004e 0xd7c000806d008a 0x1c01d800d0702) (w 0x16402081a68003 0xafc15c81fb0562 0x560c08029038e 0xec000807d06bd))) (q (q (w 0x140ab4001800e 0x40018345000e 0x1a00bc00700f2 0xd1200fc345018a) (w 0x10a012c0010026 0xc141ac82f9024e 0x16c1a681390036 0x1a400f801901f6)) (q (w 0xd54003800f004a 0xc3c03783db001a 0x6e0008319002e 0x22c1a682cb0119) (w 0xfe40f380b10042 0x70c1ad80510252 0xc640068355001e 0x6c01c804907b6))))) (q (q (q (q (w 0x41a28007068e 0x3c09c8014803f 0x54015834c802b 0x1bc00d8049003e) (w 0xf6c0eb8017061e 0xd541a280070632 0x360008347001a 0x41a28023000d)) (q (w 0xa940254001801a 0xd6c0338370801b 0x10a00ac385000e 0x9140f9400d801a) (w 0x460088014802f 0xd3a00ac24500e5 0x5a000c35d0002 0x2c04a801502d2))) (q (q (w 0xb40574015803a 0xe4004806907c2 0x4029834506a6 0xd41c14009802a) (w 0x39c087401586b2 0xd1a001c0f90006 0x3da00bc35f0126 0x1c00b80390006)) (q (w 0x574003400386be 0xd1c1af8003011e 0x23c0728006802f 0x28c1a3835f0006) (w 0x1a001c003002e 0x140008003079a 0x1603880070072 0x4e00980330005)))) (q (q (w 0x1c00180530002 0x1401780448003 0x83c0064017800e 0xda006c00f01a6) (w 0x1ec182401b8002 0x18c00a8007001a 0xd5409c8001000e 0xe400c800f002e)) (w 0x3600980070036 0x44002805d0011 0x400180070072 0x3800b001a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h23 h31 h32 h55 h59 h60 h61 h67 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z2620 u55 55) u59 59),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u82 Z906 82),Z3335,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z3881,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2076,(R Z4059 u29 29),Z2076,Z2076⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z2724 u55 55) u61 61),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u82 Z1000 82),Z3639,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u32 Z1516 32),(R (R Z3963 u15 15) u23 23),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨Z569,(R (R Z2883 u55 55) u64 64),Z569,Z569⟩,⟨(R u82 Z1120 82),Z3756,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u67 Z1792 67),(R Z3985 u29 29),(R u67 Z1792 67),(R u67 Z1792 67)⟩,(R u112 Z2262 112)⟩,⟨⟨Z755,Z2984,Z755,Z755⟩,⟨(R (R Z1286 u73 73) u81 81),Z3830,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u98 Z1948 98),(R Z4036 u27 27),(R u98 Z1948 98),(R u98 Z1948 98)⟩,(R u128 (R u112 Z2480 112) 128)⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z2645 u119 119) u123 123),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3488,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R Z1441 u96 96),(R Z3902 u29 29),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2112 u73 73) u97 97),Z4093,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2748 u119 119) u125 125),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1023,Z3684,Z1023,Z1023⟩,⟨(R u32 (R u31 Z1608 31) 32),(R Z3969 u15 15),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,Z2200⟩,⟨⟨Z618,(R (R Z2934 u59 59) u61 61),Z618,Z618⟩,⟨(R (R Z1179 u95 95) u119 119),Z3784,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1852,(R Z4020 u23 23),Z1852,Z1852⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1323 82),Z3839,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1988,(R Z4042 u27 27),Z1988,Z1988⟩,Z2499⟩⟩,⟨⟨⟨(R u67 Z139 67),Z2653,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z952,Z3614,Z952,Z952⟩,⟨Z1478,(R Z3923 u27 27),Z1478,Z1478⟩,⟨(R u98 Z2145 98),(R Z4129 u120 120),(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨Z512,Z2755,Z512,Z512⟩,⟨(R (R Z1072 u69 69) u81 81),Z3719,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u98 Z1739 98),(R Z3974 u15 15),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z654,(R (R Z2959 u123 123) u125 125),Z654,Z654⟩,⟨(R u32 Z1199 32),Z3803,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1892,(R Z4026 u23 23),Z1892,Z1892⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u32 Z791 32),(R (R Z3199 u61 61) u64 64),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R Z1388 u95 95),Z3862,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z4047 u27 27),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R (R Z2538 u81 81) u97 97)⟩⟩,⟨⟨⟨Z300,(R (R Z2699 u120 120) u124 124),Z300,Z300⟩,⟨Z970,Z3618,Z970,Z970⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3943 u23 23),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z2157 98),(R Z4158 u120 120),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R u67 Z555 67),(R (R Z2800 u120 120) u126 126),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u82 Z1107 82),Z3737,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1763,(R Z3978 u15 15),Z1763,Z1763⟩,(R u60 Z2233 60)⟩,⟨⟨Z694,Z2965,Z694,Z694⟩,⟨Z1235,Z3826,Z1235,Z1235⟩,⟨(R u34 Z1916 34),(R (R Z4030 u23 23) u120 120),(R u34 Z1916 34),(R u34 Z1916 34)⟩,(R u112 Z2356 112)⟩,⟨⟨(R u112 Z810 112),Z3317,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3875,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2021,(R Z4054 u29 29),Z2021,Z2021⟩,(R u98 (R u82 Z2586 82) 98)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z2636,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u82 Z907 82),Z3339,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z3897 u15 15),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2091,(R (R Z4061 u29 29) u120 120),Z2091,Z2091⟩⟩,⟨⟨Z346,(R (R Z2726 u55 55) u61 61),Z346,Z346⟩,⟨(R u82 Z1007 82),Z3641,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1534,(R (R Z3964 u15 15) u27 27),Z1534,Z1534⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨Z613,(R (R Z2884 u55 55) u64 64),Z613,Z613⟩,⟨Z1167,Z3763,Z1167,Z1167⟩,⟨(R u34 Z1810 34),Z4007,(R u34 Z1810 34),(R u34 Z1810 34)⟩,Z2276⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3001,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1299 18),Z3832,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z4038 u27 27),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,(R u128 (R u112 Z2481 112) 128)⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z2646 u119 119) u123 123),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z917,Z3495,Z917,Z917⟩,⟨(R (R Z1443 u96 96) u124 124),Z3913,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2115 u73 73) u97 97),(R Z4110 u120 120),(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩,⟨⟨Z460,(R (R Z2750 u119 119) u125 125),Z460,Z460⟩,⟨Z1051,Z3688,Z1051,Z1051⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z3970 u15 15),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨Z625,(R (R Z2935 u59 59) u61 61),Z625,Z625⟩,⟨(R (R Z1180 u95 95) u119 119),Z3786,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1866,(R Z4022 u23 23),Z1866,Z1866⟩,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z777,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z777,Z777⟩,⟨(R u82 Z1325 82),Z3858,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1991,(R Z4044 u27 27),Z1991,Z1991⟩,Z2513⟩⟩,⟨⟨⟨(R Z193 u66 66),Z2654,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u67 Z960 67),Z3615,(R u67 Z960 67),(R u67 Z960 67)⟩,⟨Z1479,(R Z3924 u29 29),Z1479,Z1479⟩,⟨(R u98 Z2148 98),Z4143,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R u67 Z543 67),Z2767,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3722,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3975 u15 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,Z2223⟩,⟨⟨Z660,(R (R Z2960 u123 123) u125 125),Z660,Z660⟩,⟨(R u32 Z1202 32),Z3805,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z1900 u69 69) u97 97),(R Z4027 u23 23),(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u32 Z794 32),(R (R Z3200 u61 61) u64 64),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3866,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z2010 u111 111) u119 119),(R (R Z4049 u27 27) u126 126),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩,(R (R Z2539 u81 81) u97 97)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z2700,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u18 Z981 18),Z3619,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3944 u27 27),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z2160 98),(R Z4162 u120 120),(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R u67 Z556 67),(R (R Z2805 u120 120) u126 126),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u82 Z1109 82),Z3738,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u67 Z1779 67),(R (R Z3980 u15 15) u126 126),(R u67 Z1779 67),(R u67 Z1779 67)⟩,(R u112 Z2250 112)⟩,⟨⟨Z695,(R u60 Z2966 60),Z695,Z695⟩,⟨Z1262,Z3827,Z1262,Z1262⟩,⟨(R u98 Z1936 98),(R Z4031 u23 23),(R u98 Z1936 98),(R u98 Z1936 98)⟩,(R u112 Z2357 112)⟩,⟨⟨(R u112 Z812 112),Z3325,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1394,Z3876,Z1394,Z1394⟩,⟨(R u112 Z2046 112),(R Z4055 u29 29),(R u112 Z2046 112),(R u112 Z2046 112)⟩,(R u98 (R u82 Z2587 82) 98)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z2641 u119 119) u123 123),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u82 Z909 82),Z3456,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1423,(R Z3900 u23 23),Z1423,Z1423⟩,⟨Z2093,(R Z4062 u29 29),Z2093,Z2093⟩⟩,⟨⟨Z397,Z2732,Z397,Z397⟩,⟨(R u82 Z1009 82),Z3680,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z3965 u15 15) u29 29),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨Z614,Z2912,Z614,Z614⟩,⟨(R Z1176 u95 95),Z3765,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u98 Z1828 98),(R (R Z4017 u23 23) u27 27),(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R (R Z774 u95 95) u111 111),(R (R Z3017 u124 124) u126 126),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1302 18),Z3833,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z4039 u27 27),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩,(R u112 (R Z2483 u111 111) 112)⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z2647,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R (R Z938 u3 3) u23 23) u27 27),Z3505,(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z3919 u15 15),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2117,Z4117,Z2117,Z2117⟩⟩,⟨⟨Z471,(R (R Z2752 u119 119) u125 125),Z471,Z471⟩,⟨Z1064,Z3716,Z1064,Z1064⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3971 u15 15),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨Z627,(R (R Z2938 u59 59) u61 61),Z627,Z627⟩,⟨(R (R Z1181 u95 95) u119 119),Z3791,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1867,(R Z4023 u23 23),Z1867,Z1867⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z788,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z788,Z788⟩,⟨(R u82 Z1329 82),Z3860,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z2005 u111 111) u119 119),(R Z4045 u27 27),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩,Z2525⟩⟩,⟨⟨⟨Z249,(R u60 Z2664 60),Z249,Z249⟩,⟨Z961,Z3616,Z961,Z961⟩,⟨Z1490,Z3935,Z1490,Z1490⟩,⟨(R u98 Z2151 98),(R Z4146 u120 120),(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨Z544,Z2768,Z544,Z544⟩,⟨(R u18 Z1087 18),Z3733,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1746,(R Z3976 u15 15),Z1746,Z1746⟩,(R u60 Z2226 60)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z2961 u123 123) u125 125),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1211,Z3806,Z1211,Z1211⟩,⟨(R (R Z1901 u69 69) u97 97),(R Z4028 u23 23),(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,Z2329⟩,⟨⟨Z805,(R (R Z3201 u61 61) u64 64),Z805,Z805⟩,⟨(R (R Z1390 u95 95) u123 123),Z3873,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2011,(R Z4051 u29 29),Z2011,Z2011⟩,(R u98 (R u82 Z2577 82) 98)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R Z2721 u55 55) u61 61),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u82 Z997 82),Z3620,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3945 u29 29),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u98 Z2161 98)⟩,⟨⟨Z557,(R (R Z2880 u55 55) u64 64),Z557,Z557⟩,⟨(R u82 Z1113 82),Z3739,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u67 Z1790 67),(R Z3981 u23 23),(R u67 Z1790 67),(R u67 Z1790 67)⟩,(R u112 Z2254 112)⟩,⟨⟨Z751,(R u60 Z2977 60),Z751,Z751⟩,⟨Z1265,Z3828,Z1265,Z1265⟩,⟨(R u98 Z1937 98),(R (R Z4033 u23 23) u126 126),(R u98 Z1937 98),(R u98 Z1937 98)⟩,(R u112 Z2368 112)⟩,⟨⟨(R u112 Z821 112),Z3327,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u32 Z1406 32),Z3877,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2060 u120 120),(R Z4057 u29 29),(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R (R Z2615 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z2642 u119 119) u123 123),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u82 Z910 82),Z3458,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1428,(R Z3901 u27 27),Z1428,Z1428⟩,⟨Z2096,(R (R Z4064 u29 29) u126 126),Z2096,Z2096⟩⟩,⟨⟨Z399,(R (R Z2747 u119 119) u125 125),Z399,Z399⟩,⟨(R u82 Z1011 82),Z3682,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z3967 u15 15),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨Z615,(R (R Z2933 u59 59) u61 61),Z615,Z615⟩,⟨(R (R Z1177 u95 95) u119 119),Z3773,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1838 98),(R (R Z4018 u23 23) u29 29),(R u98 Z1838 98),(R u98 Z1838 98)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1316 82),Z3837,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4040 u27 27),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩,Z2488⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u60 Z2652 60),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z948,Z3613,Z948,Z948⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z3922 u23 23),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u34 Z2119 34),(R Z4120 u120 120),(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2753,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z1070 u69 69) u81 81),Z3718,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u98 Z1736 98),(R Z3973 u15 15),(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨Z647,Z2958,Z647,Z647⟩,⟨Z1182,Z3801,Z1182,Z1182⟩,⟨Z1886,(R Z4024 u23 23),Z1886,Z1886⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u32 Z789 32),(R (R Z3198 u61 61) u64 64),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u82 Z1332 82),Z3861,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z2008 u111 111) u119 119),(R (R Z4046 u27 27) u120 120),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩,(R (R Z2537 u81 81) u97 97)⟩⟩,⟨⟨⟨Z261,(R u60 Z2665 60),Z261,Z261⟩,⟨(R u67 Z963 67),Z3617,(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3940 u15 15),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z2154 98),(R Z4154 u120 120),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R u67 Z546 67),Z2789,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u82 Z1103 82),Z3735,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1754,(R (R Z3977 u15 15) u120 120),Z1754,Z1754⟩,(R u60 Z2231 60)⟩,⟨⟨Z671,(R (R Z2964 u123 123) u125 125),Z671,Z671⟩,⟨(R (R Z1234 u96 96) u120 120),Z3808,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1905,(R Z4029 u23 23),Z1905,Z1905⟩,Z2339⟩,⟨⟨(R u112 Z807 112),(R Z3203 u64 64),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3874,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2017,(R Z4053 u29 29),Z2017,Z2017⟩,(R u98 (R u82 Z2583 82) 98)⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R Z2722 u55 55) u61 61),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u82 Z998 82),Z3632,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1500,(R Z3961 u15 15),Z1500,Z1500⟩,(R u98 Z2163 98)⟩,⟨⟨(R u67 Z558 67),(R (R Z2881 u55 55) u64 64),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u82 Z1115 82),Z3741,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u67 Z1791 67),(R Z3983 u27 27),(R u67 Z1791 67),(R u67 Z1791 67)⟩,(R u112 Z2256 112)⟩,⟨⟨Z752,(R u60 Z2978 60),Z752,Z752⟩,⟨Z1274,Z3829,Z1274,Z1274⟩,⟨(R u98 Z1943 98),(R (R Z4034 u27 27) u29 29),(R u98 Z1943 98),(R u98 Z1943 98)⟩,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z3333,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1411 32),Z3879,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2064,(R Z4058 u29 29),Z2064,Z2064⟩,(R (R Z2616 u55 55) u59 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
