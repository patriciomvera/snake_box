import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2521448 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 32439015923739) (lf 136904835670185) (lf 123157785346106)) (node (lf 10403094675) (lf 5302214667) (lf 139104933028053) (lf 10403094675)) (node (lf 1228942) (lf 117661972979858) (lf 3408175) (lf 1228942)) (node (lf 11142049619144025096206) (lf 1810525) (lf 3506545) (lf 11142049619144025096206))) (node (node (lf 13355901063) (lf 68723570860077) (lf 68727060930605) (lf 123159664394326)) (node (lf 10268893331) (lf 15906513101) (lf 136905573990584) (lf 10268893331)) (node (lf 56628540153895) (lf 47834326425623) (lf 3547567) (lf 56628540153895)) (node (lf 3959857203) (lf 139103053652125) (lf 3391869) (lf 3959857203))) (node (node (lf 112709673787531) (lf 1630279) (lf 1925295) (lf 112709673787531)) (node (lf 119309428007049) (lf 1712209) (lf 1139544861982818492) (lf 119309428007049)) (node (lf 7046832169) (lf 53332287348809) (lf 3490135) (lf 7046832169)) (node (lf 16443154611) (lf 123709823844560) (lf 126453501706256) (lf 16443154611))) (node (node (lf 11745222791) (lf 5436416071) (lf 16175145169) (lf 11745222791)) (node (lf 12550643867) (lf 132506252353737) (lf 3350935) (lf 12550643867)) (node (lf 129205167022219) (lf 136903762043081) (lf 3424615) (lf 129205167022219)) (node (lf 101167352135830) (lf 1612345298024710182) (lf 1277980) (lf 101167352135830)))) (node (node (node (lf 9799024774) (lf 11584834533905444192282) (lf 59930565173291) (lf 1884262)) (node (lf 14161207443) (lf 128656552321162) (lf 138554908508340) (lf 14161207443)) (node (lf 53328528777233) (lf 7852433491) (lf 3522863) (lf 53328528777233)) (node (lf 11879702695) (lf 6510321693) (lf 3424627) (lf 11879702695))) (node (node (lf 900812294652502150) (lf 11658900734476825231388) (lf 139104127639725) (lf 138552827412566)) (node (lf 14429659287) (lf 43435743043599) (lf 68727329366077) (lf 14429659287)) (node (lf 100617059377319) (lf 12617996332616565440534) (lf 3342661) (lf 100617059377319)) (node (lf 11289668611578937106450) (lf 6510338135) (lf 3408255) (lf 11289668611578937106450))) (node (node (lf 918820095555379338) (lf 47834057990151) (lf 1080992568866095278) (lf 918820095555379338)) (node (lf 972878684850667656) (lf 53331750412305) (lf 210015311609918) (lf 972878684850667656)) (node (lf 12416589993) (lf 66526426882073) (lf 3473755) (lf 12416589993)) (node (lf 16443220149) (lf 123709823844560) (lf 138548129792016) (lf 16443220149))) (node (node (lf 1187857) (lf 5973286921) (lf 6644457523) (lf 1187857)) (node (lf 33537319477275) (lf 8265082710607389065360) (lf 3514795) (lf 33537319477275)) (node (lf 7315267629) (lf 123709622493337) (lf 3391851) (lf 7315267629)) (node (lf 66524279136309) (lf 66528037642343) (lf 1425454) (lf 66524279136309)))) (node (node (node (lf 4764852231) (lf 103366643826858) (lf 1630362445917274154) (lf 2064508)) (node (lf 954862087250813074) (lf 7315497035) (lf 13872528070710125199416) (lf 954862087250813074)) (node (lf 160532187676712) (lf 16443416787) (lf 3424567) (lf 160532187676712)) (node (lf 792729753094504590) (lf 68725987057749) (lf 3309941) (lf 792729753094504590))) (node (node (lf 2885902347) (lf 4228341815) (lf 1135039063399416012) (lf 136354475212896)) (node (lf 118209782145171) (lf 12322848423038629232654) (lf 14020102025498287898684) (lf 118209782145171)) (node (lf 127005875364007) (lf 118761685926086) (lf 3440975) (lf 127005875364007)) (node (lf 100067639189650) (lf 6376054863) (lf 3539327) (lf 100067639189650))) (node (node (lf 43433863536651) (lf 118211393167559) (lf 62129722695729) (lf 43433863536651)) (node (lf 32437539397643) (lf 62128917192721) (lf 8658034801) (lf 32437539397643)) (node (lf 58827026571307) (lf 53332287234073) (lf 3375457) (lf 58827026571307)) (node (lf 11437260579666835947542) (lf 1884387) (lf 113259898847256) (lf 11437260579666835947542))) (node (node (lf 936828446616682632) (lf 14564335817) (lf 203416228479026) (lf 936828446616682632)) (node (lf 990895282651873428) (lf 696403) (lf 3244315) (lf 990895282651873428)) (node (lf 15906218155) (lf 9150562459341049888920) (lf 3539307) (lf 15906218155)) (node (lf 136901614297269) (lf 66528037642281) (lf 1490998) (lf 136901614297269)))) (node (node (node (lf 10134610055) (lf 1548349) (lf 68727060930667) (lf 128656685744206)) (node (lf 47830433718279) (lf 14027432139) (lf 136905641238713) (lf 47830433718279)) (node (lf 12081004712) (lf 16443482325) (lf 3506491) (lf 12081004712)) (node (lf 132503030833297) (lf 123709890928797) (lf 3424633) (lf 132503030833297))) (node (node (lf 10403045515) (lf 1679561) (lf 1974479) (lf 138554169589866)) (node (lf 118209782145159) (lf 13893198023) (lf 139104597409980) (lf 118209782145159)) (node (lf 1035923583082487942) (lf 118211594469526) (lf 3359063) (lf 1035923583082487942)) (node (lf 7852171315) (lf 106390194929471084095537184) (lf 1179664) (lf 7852171315))) (node (node (lf 11745239183) (lf 127008023044231) (lf 13577380161132188794928) (lf 11745239183)) (node (lf 3959644171) (lf 123709085573265) (lf 3187075) (lf 3959644171)) (node (lf 102816082665643) (lf 119311441764505) (lf 3514795) (lf 102816082665643)) (node (lf 101717107957911) (lf 57731273252903) (lf 128653061865496) (lf 101717107957911))) (node (node (lf 1204243) (lf 1663051) (lf 8121131061) (lf 1204243)) (node (lf 10335993998) (lf 679955) (lf 3309861) (lf 10335993998)) (node (lf 8707709976289488486540) (lf 1558297154291384394) (lf 3375473) (lf 8707709976289488486540)) (node (lf 136901614280857) (lf 136904835915977) (lf 126456051843126) (lf 136901614280857))))) (node (node (node (node (lf 1138823) (lf 11584834534455804051498) (lf 1080992019110232232) (lf 1687630)) (node (lf 12013707411) (lf 113813212455051) (lf 139104933028021) (lf 12013707411)) (node (lf 10335993998) (lf 14228807826) (lf 3440943) (lf 10335993998)) (node (lf 11142112670088899674126) (lf 6510321749) (lf 3539313) (lf 11142112670088899674126))) (node (node (lf 13356032135) (lf 68723570860061) (lf 13429788191944845393964) (lf 126458199326806)) (node (lf 100615582834835) (lf 14027432077) (lf 136904768684216) (lf 100615582834835)) (node (lf 30239724199943) (lf 12617996333166656897094) (lf 3178821) (lf 30239724199943)) (node (lf 3557187603) (lf 1008927826794610844) (lf 3416479) (lf 3557187603))) (node (node (lf 112710479093899) (lf 47834058006599) (lf 1892559) (lf 112710479093899)) (node (lf 828746454143238280) (lf 53331750412365) (lf 1056863) (lf 828746454143238280)) (node (lf 11879653543) (lf 66526963769431) (lf 3359067) (lf 11879653543)) (node (lf 12685090997) (lf 15101296856) (lf 128652524994576) (lf 12685090997))) (node (node (lf 13892706439) (lf 7047028807) (lf 16175145137) (lf 13892706439)) (node (lf 12550627475) (lf 123709085524113) (lf 3416479) (lf 12550627475)) (node (lf 1053937981860438154) (lf 119311441666201) (lf 3457383) (lf 1053937981860438154)) (node (lf 101167352037526) (lf 15503777959) (lf 113260167282716) (lf 101167352037526)))) (node (node (node (lf 1105927) (lf 103916399648923) (lf 59930564976683) (lf 1917034)) (node (lf 12013756563) (lf 1679437) (lf 2039929) (lf 12013756563)) (node (lf 53328528744465) (lf 6241853525) (lf 3162419) (lf 53328528744465)) (node (lf 96218744414351) (lf 6241820701) (lf 3473779) (lf 96218744414351))) (node (node (lf 1138699) (lf 139100906021045) (lf 139104396091597) (lf 126458870415456)) (node (lf 118209782161559) (lf 12322848423588720623686) (lf 14020102025498824900700) (lf 118209782161559)) (node (lf 100616656707719) (lf 119311441748119) (lf 3162439) (lf 100616656707719)) (node (lf 102816619602099) (lf 6510338127) (lf 3441023) (lf 102816619602099))) (node (node (lf 1171471) (lf 56630151012359) (lf 1974385) (lf 1171471)) (node (lf 1269787) (lf 62127843434513) (lf 8658067577) (lf 1269787)) (node (lf 11879653513) (lf 66526963769429) (lf 3490139) (lf 11879653513)) (node (lf 1499191) (lf 1859683) (lf 85772107743256) (lf 1499191))) (node (node (lf 44531361898509) (lf 14027399367) (lf 203417436569682) (lf 44531361898509)) (node (lf 85837127537679366701088780) (lf 8855378520966094717072) (lf 3547567) (lf 85837127537679366701088780)) (node (lf 7315365933) (lf 136904298930377) (lf 3441003) (lf 7315365933)) (node (lf 66524279136297) (lf 62129454243881) (lf 113261375242286) (lf 66524279136297)))) (node (node (node (lf 4764917767) (lf 103366643826842) (lf 1630361895557480490) (lf 117661569302606)) (node (lf 954862087519248530) (lf 6241787981) (lf 13872528070710125068344) (lf 954862087519248530)) (node (lf 1417385) (lf 14832836821) (lf 3473719) (lf 1417385)) (node (lf 1450033) (lf 68725987057741) (lf 3252619) (lf 1450033))) (node (node (lf 5033385995) (lf 4228341807) (lf 1080994218401956012) (lf 138553498501216)) (node (lf 12282159239) (lf 114912858300615) (lf 139104664527069) (lf 12282159239)) (node (lf 127005338427527) (lf 118761685926038) (lf 3457359) (lf 127005338427527)) (node (lf 102266662445202) (lf 1843297) (lf 83572547584016) (lf 102266662445202))) (node (node (lf 43433863536647) (lf 127008023060679) (lf 13577380161132188991568) (lf 43433863536647)) (node (lf 1946378251) (lf 123709085573325) (lf 8658034785) (lf 1946378251)) (node (lf 58827831894059) (lf 66526963769369) (lf 3408225) (lf 58827831894059)) (node (lf 11437260579666835849238) (lf 1917155) (lf 117657945423896) (lf 11437260579666835849238))) (node (node (lf 7674638247921714299016) (lf 15638077641) (lf 2007157) (lf 7674638247921714299016)) (node (lf 990895282651873420) (lf 5704933395) (lf 3522845) (lf 990895282651873420)) (node (lf 12685025453) (lf 9150593986187708924056) (lf 3178861) (lf 12685025453)) (node (lf 101717107875993) (lf 13282196222757367775272) (lf 113261912113206) (lf 101717107875993)))) (node (node (node (lf 11208351879) (lf 33539064504349) (lf 62129722712141) (lf 131955220676686)) (node (lf 47832447000599) (lf 14832738507) (lf 136905641107641) (lf 47832447000599)) (node (lf 1368103) (lf 14832803989) (lf 3522875) (lf 1368103)) (node (lf 132503030800529) (lf 139103322218701) (lf 3449251) (lf 132503030800529))) (node (node (lf 11476787339) (lf 1745097) (lf 1974447) (lf 138554572243056)) (node (lf 7896026202252887867526) (lf 13893197967) (lf 139104597278908) (lf 7896026202252887867526)) (node (lf 1035927981128999046) (lf 1777753) (lf 3408215) (lf 1035927981128999046)) (node (lf 7852236853) (lf 106390194929471084095471648) (lf 113259361976336) (lf 7852236853))) (node (node (lf 13892722831) (lf 1035941177416278150) (lf 13577380161131920359472) (lf 13892722831)) (node (lf 10404224881745549475850) (lf 132506252353741) (lf 3227907) (lf 10404224881745549475850)) (node (lf 102815948431499) (lf 123709622509769) (lf 3342691) (lf 102815948431499)) (node (lf 100617327796375) (lf 1612345848116297798) (lf 131951596797976) (lf 100617327796375))) (node (node (lf 3422773267) (lf 5302231115) (lf 68727597867093) (lf 3422773267)) (node (lf 10335993998) (lf 118211795902611) (lf 3326245) (lf 10335993998)) (node (lf 1433647) (lf 1558297154291384346) (lf 3441009) (lf 1433647)) (node (lf 136901614182553) (lf 136904835915945) (lf 128655075131446) (lf 136901614182553))))) (node (node (node (node (lf 1204359) (lf 11584834534455804051482) (lf 1117024664621220008) (lf 1753174)) (node (lf 10403111059) (lf 128656686547147) (lf 138555110105268) (lf 10403111059)) (node (lf 18143888220177) (lf 14363025554) (lf 3457327) (lf 18143888220177)) (node (lf 11142112670088899641358) (lf 6510321741) (lf 3359091) (lf 11142112670088899641358))) (node (node (lf 110511187370119) (lf 68723570810909) (lf 13429788193594314162220) (lf 128657222615126)) (node (lf 10268893319) (lf 15906611405) (lf 2072701) (lf 10268893319)) (node (lf 56628540203047) (lf 12617996333166656897046) (lf 3227973) (lf 56628540203047)) (node (lf 3959873587) (lf 1135028616360984732) (lf 3359103) (lf 3959873587))) (node (node (lf 95118293082253) (lf 56630151028807) (lf 1892527) (lf 95118293082253)) (node (lf 972861642219094152) (lf 53331750412361) (lf 1056831) (lf 972861642219094152)) (node (lf 12416524455) (lf 53332287348761) (lf 3391835) (lf 12416524455)) (node (lf 16443187381) (lf 15101296848) (lf 131951059927056) (lf 16443187381))) (node (node (lf 13892968591) (lf 7047094345) (lf 1085497268139327664) (lf 13892968591)) (node (lf 12550627467) (lf 132505178546321) (lf 3449251) (lf 12550627467)) (node (lf 7315234859) (lf 136903762043033) (lf 3506535) (lf 7315234859)) (node (lf 100617260679318) (lf 1044962122311188646) (lf 123155772080156) (lf 100617260679318)))) (node (node (node (lf 2617319431) (lf 103916399583387) (lf 1630362445917470794) (lf 1966192)) (node (lf 14161240211) (lf 5436448843) (lf 66528306077785) (lf 14161240211)) (node (lf 1297054836503805968) (lf 14564368595) (lf 3359031) (lf 1297054836503805968)) (node (lf 11745452175) (lf 6241755165) (lf 3506547) (lf 11745452175))) (node (node (lf 2885787659) (lf 139100906021037) (lf 139104396091565) (lf 128657893703776)) (node (lf 12282159251) (lf 12322848423588720623630) (lf 14020102025498824900668) (lf 12282159251)) (node (lf 127005875314855) (lf 119311441649815) (lf 3359055) (lf 127005875314855)) (node (lf 100617462112403) (lf 778327) (lf 3473791) (lf 100617462112403))) (node (node (lf 25839664226315) (lf 56630687883271) (lf 70926084186217) (lf 25839664226315)) (node (lf 32437539397651) (lf 62128917192781) (lf 8658067569) (lf 32437539397651)) (node (lf 15637881001) (lf 53332287332377) (lf 3539291) (lf 15637881001)) (node (lf 34638441930803) (lf 7181492323) (lf 100065759117336) (lf 34638441930803))) (node (node (lf 82209907429036952849072140) (lf 14564270279) (lf 203417436569650) (lf 82209907429036952849072140)) (node (lf 121506572230805) (lf 1728595) (lf 3383707) (lf 121506572230805)) (node (lf 11879686315) (lf 123709622395033) (lf 3457387) (lf 11879686315)) (node (lf 66524279136281) (lf 66527500754985) (lf 126455514972206) (lf 66524279136281)))) (node (node (node (lf 9597689991) (lf 103366643761306) (lf 1062978719843958954) (lf 123159127523406)) (node (lf 1237015) (lf 7315529805) (lf 13872528070709319761976) (lf 1237015)) (node (lf 1482921) (lf 16443449557) (lf 3522871) (lf 1482921)) (node (lf 62125695688745) (lf 68725987057693) (lf 3375481) (lf 62125695688745))) (node (node (lf 9597722763) (lf 4228309039) (lf 1974507) (lf 128658296356966)) (node (lf 14429642887) (lf 14027448519) (lf 139104664395965) (lf 14429642887)) (node (lf 127005875298439) (lf 972895731106496662) (lf 3490127) (lf 127005875298439)) (node (lf 1482805) (lf 53332555735073) (lf 85771570872336) (lf 1482805))) (node (node (lf 9731956875) (lf 127007083520135) (lf 13577380161132188991536) (lf 9731956875)) (node (lf 3959660571) (lf 123709085573321) (lf 8657969249) (lf 3959660571)) (node (lf 58827026554891) (lf 123709622509781) (lf 3440993) (lf 58827026554891)) (node (lf 11437260579116744491030) (lf 1892455) (lf 123155503644696) (lf 11437260579116744491030))) (node (node (lf 936845489248256140) (lf 15638143177) (lf 8389599349) (lf 936845489248256140)) (node (lf 990895282651824268) (lf 712787) (lf 3293473) (lf 990895282651824268)) (node (lf 15906250925) (lf 6241804315) (lf 3244397) (lf 15906250925)) (node (lf 136901614297257) (lf 13282196226605859799080) (lf 117659958689846) (lf 136901614297257)))) (node (node (node (lf 13355835527) (lf 68723570860085) (lf 62129722712109) (lf 136353267253326)) (node (lf 47832446984211) (lf 13758980237) (lf 136905574121688) (lf 47832446984211)) (node (lf 30239724216359) (lf 1761367) (lf 3309885) (lf 30239724216359)) (node (lf 1466419) (lf 123709890863261) (lf 3187075) (lf 1466419))) (node (node (lf 13624270987) (lf 1745101) (lf 1925351) (lf 138555109113976)) (node (lf 48929945346069) (lf 13893165199) (lf 139104060407996) (lf 48929945346069)) (node (lf 1035927981531652230) (lf 53332287348821) (lf 3424599) (lf 1035927981531652230)) (node (lf 12416622771) (lf 106390194929471083827036192) (lf 117657408552976) (lf 12416622771))) (node (node (lf 11745222795) (lf 1035945575462789254) (lf 16175177937) (lf 11745222795)) (node (lf 10537361555) (lf 123709085556881) (lf 3293443) (lf 10537361555)) (node (lf 129205167038635) (lf 136904298930391) (lf 3359079) (lf 129205167038635)) (node (lf 828762948696850582) (lf 1612345848116297766) (lf 136349643374616) (lf 828762948696850582))) (node (node (lf 5570453523) (lf 58829174317131) (lf 68727597867061) (lf 5570453523)) (node (lf 1261718) (lf 14363033811) (lf 3309867) (lf 1261718)) (node (lf 34637770711055) (lf 1558297154291318810) (lf 3457393) (lf 34637770711055)) (node (lf 1116994424494424216) (lf 136905372803273) (lf 131953610063926) (lf 1116994424494424216))))) (node (node (node (node (lf 1204363) (lf 11584834534455803985946) (lf 1925227) (lf 1835104)) (node (lf 12013723795) (lf 113263389532298) (lf 136355885252788) (lf 12013723795)) (node (lf 53328528777241) (lf 1744981) (lf 3506479) (lf 53328528777241)) (node (lf 11142112669538808283150) (lf 8389402717) (lf 3391859) (lf 11142112669538808283150))) (node (node (lf 900812294115631238) (lf 68723570745373) (lf 139104396091627) (lf 136353804124246)) (node (lf 12282175639) (lf 1695823) (lf 68727329366109) (lf 12282175639)) (node (lf 56628003266567) (lf 12617996333166656798742) (lf 3293509) (lf 56628003266567)) (node (lf 3691405331) (lf 794719) (lf 3383707) (lf 3691405331))) (node (node (lf 112711552868493) (lf 56630687948871) (lf 1695919) (lf 112711552868493)) (node (lf 972878684850667668) (lf 62128917192783) (lf 778303) (lf 972878684850667668)) (node (lf 15637749927) (lf 48934106505241) (lf 3440987) (lf 15637749927)) (node (lf 12685058197) (lf 15101264080) (lf 136349106503696) (lf 12685058197))) (node (node (lf 7600842263877932630150) (lf 7047159881) (lf 7852417075) (lf 7600842263877932630150)) (node (lf 837755303000948874) (lf 132506252353681) (lf 3482023) (lf 837755303000948874)) (node (lf 4094042157) (lf 136904298930389) (lf 3309929) (lf 4094042157)) (node (lf 1515577) (lf 1908841) (lf 138548935098396) (lf 1515577)))) (node (node (node (lf 1543626759) (lf 846779546229620890) (lf 1630362445917470762) (lf 2031736)) (node (lf 14161436819) (lf 6241755211) (lf 13872528070710125199448) (lf 14161436819)) (node (lf 368681) (lf 14832804051) (lf 3408183) (lf 368681)) (node (lf 11745419407) (lf 8389369885) (lf 3539315) (lf 11745419407))) (node (node (lf 5033287691) (lf 139100906021021) (lf 139104127393965) (lf 131956428636256)) (node (lf 14429642899) (lf 12322848423588720590862) (lf 14020102025498824769596) (lf 14429642899)) (node (lf 100617059360903) (lf 118211661586583) (lf 3408207) (lf 100617059360903)) (node (lf 102816619585683) (lf 778319) (lf 3506559) (lf 102816619585683))) (node (node (lf 43433863553039) (lf 12027736546106405347334) (lf 62129722695761) (lf 43433863553039)) (node (lf 1946378259) (lf 62128917192777) (lf 8658067553) (lf 1946378259)) (node (lf 1400875) (lf 66526963769417) (lf 3318163) (lf 1400875)) (node (lf 11437260579666835947558) (lf 194620672491619) (lf 1245208) (lf 11437260579666835947558))) (node (node (lf 82209907429036952849072136) (lf 15638012103) (lf 203417436438578) (lf 82209907429036952849072136)) (node (lf 990878240020267148) (lf 5839167571) (lf 3490065) (lf 990878240020267148)) (node (lf 12684992683) (lf 136904298930329) (lf 3506539) (lf 12684992683)) (node (lf 101717107974297) (lf 66528037642313) (lf 102266795671606) (lf 101717107974297)))) (node (node (node (lf 11208302727) (lf 102816283967642) (lf 1941613) (lf 126457662455886)) (node (lf 47830433718291) (lf 7315628109) (lf 136905641238745) (lf 47830433718291)) (node (lf 1482925) (lf 14564368533) (lf 3391803) (lf 1482925)) (node (lf 62125695688721) (lf 139103322218709) (lf 3408249) (lf 62125695688721))) (node (node (lf 10403029131) (lf 178126521466952) (lf 1974503) (lf 136355146301546)) (node (lf 14429905047) (lf 14027448463) (lf 139104597410012) (lf 14429905047)) (node (lf 1035927981531660455) (lf 118761685827734) (lf 3539279) (lf 1035927981531660455)) (node (lf 4094074931) (lf 106390194929471084095537232) (lf 100065222246416) (lf 4094074931))) (node (node (lf 9731956871) (lf 127008023109831) (lf 13577312604388730732592) (lf 9731956871)) (node (lf 3959644179) (lf 132506252353743) (lf 3162371) (lf 3959644179)) (node (lf 10994520702001000833034) (lf 136903762043093) (lf 3490145) (lf 10994520702001000833034)) (node (lf 101717107957927) (lf 57731273482279) (lf 126454038577176) (lf 101717107957927))) (node (node (lf 936845489248239752) (lf 14564270217) (lf 8121131093) (lf 936845489248239752)) (node (lf 10403111055) (lf 5839151123) (lf 3178789) (lf 10403111055)) (node (lf 15906349229) (lf 6241738779) (lf 3342701) (lf 15906349229)) (node (lf 136901614297241) (lf 136905372803303) (lf 123157516910646) (lf 136901614297241)))) (node (node (node (lf 11208417415) (lf 33539064438813) (lf 68727060930637) (lf 138552290541646)) (node (lf 47832446984199) (lf 14832771277) (lf 136905574121656) (lf 47832446984199)) (node (lf 56628003282983) (lf 48934106488855) (lf 3350935) (lf 56628003282983)) (node (lf 3691421747) (lf 139103322218653) (lf 3375485) (lf 3691421747))) (node (node (lf 13624369291) (lf 14228750536) (lf 1925327) (lf 13624369291)) (node (lf 119307280507029) (lf 936862535504150670) (lf 1139544861982818492) (lf 119307280507029)) (node (lf 1384489) (lf 48934106603545) (lf 3473751) (lf 1384489)) (node (lf 12685058227) (lf 123709890961617) (lf 123154966773776) (lf 12685058227))) (node (node (lf 13892706443) (lf 1646665) (lf 16175177905) (lf 13892706443)) (node (lf 10537361547) (lf 132505178579089) (lf 3326211) (lf 10537361547)) (node (lf 102816082649227) (lf 123709622509721) (lf 3408231) (lf 102816082649227)) (node (lf 101167352135846) (lf 1612345848116068390) (lf 138548666662936) (lf 101167352135846))) (node (node (lf 10134659219) (lf 7181295691) (lf 13724936103172250435636) (lf 10134659219)) (node (lf 1261710) (lf 117661972979858) (lf 3359023) (lf 1261710)) (node (lf 11142112670088899674150) (lf 1558297153620230170) (lf 3482023) (lf 11142112670088899674150)) (node (lf 1531963) (lf 136905372803241) (lf 1523770) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fe2dc81970bd1 0x190616383ab0555 0x116a321c271047d 0x169c2ae46458c7e) (w 0x19262cd85988c8f 0x192e2cc859b0af5 0x1552326c363047d 0xfa4247464f8b36)) (q (w 0x13b42d284c88ca3 0x19562d385a48ca7 0xef432bc4c90aa2 0x196e32385948cb3) (w 0xf8432ec4e70ac5 0x195632a85948cbf 0xa6432146618992 0x19962d385788cc7))) (q (q (w 0x164c2ba45a58b4a 0x108e11b84230a4a 0x1604277c55909dd 0x19a6092817e8ccf) (w 0x17a2335c5af0991 0xfa4322466d8466 0x19be0a981828c8b 0x40a285c59d0a15)) (q (w 0x9c419b4671816e 0x192c22a467384d6 0x132c20c83e9092a 0x5bc0b884b88c97) (w 0x198e18686628ceb 0x17fa33bc36d078d 0x3f233cc611045e 0x2a4080467b8152)))) (q (q (q (w 0x19fe2ac85568cfb 0xf1a299c57f0a65 0x156429a468185c2 0x1442283c5070a6b) (w 0x169c2a1468389ca 0x1462342c5510a87 0x168c28b44e989d2 0x13a6274854a8a2f)) (q (w 0x37428cc0df0011 0x8dc27085288d0f 0xb5411f468989f6 0x1a2e1e3839b072e) (w 0x16ac264468d8786 0x1a3e16983c48b57 0xdb41b4823f0736 0xe5c11f46918d1a))) (q (q (w 0xd6432646938736 0x1a5627385048c9b 0x180c34bc4470bd1 0x1a6e169823e8d33) (w 0x166c29e469d8c06 0x14e62d385388d3f 0x13ac2c146a18b2a 0x15fc2d6458388b6)) (q (w 0x14160c284c90a0a 0x14c2351c4eb0a11 0x1a9e19386a58d3e 0x168c2d046a9855e) (w 0x1ab602f80fe8d57 0x148c11b46af81ca 0x44427084fa8d63 0x138c2c3846e89c3))))) (q (q (q (q (w 0x13ee02e80fe89c7 0x8d407286b38bd2 0x1ad62ff85f10012 0x38c35bc0a101f9) (w 0x1ad62ff86b50d73 0x2235dc6b90011 0x17408146bd80be 0x180a360c0e50d7f)) (q (w 0x8d42f446c38d7a 0x1b1e07180088d8b 0x169c29646c981ca 0x15162d185448d97) (w 0x1b3e1bd86cd8a76 0x183a368c4cb0c1d 0xb6c1e246d389a2 0x1844306823f0d26))) (q (q (w 0x181c269860e8dab 0x1b661f483de8daf 0x24a36dc3ad0c09 0x24e040831b01da) (w 0xcca076c3cd0c59 0x15642d746dd85f6 0x28c0d781e08b5f 0x15f6273857c8dbf)) (q (w 0x17962f2838f0c65 0x1612319c59b0b11 0x11d425745858b4e 0x1b8600280e68b4f) (w 0x3f2371c5850af1 0x165424a46e581ba 0x2d405780088dcf 0x6f40e182128dd3)))) (q (q (q (w 0x165e35585968dd7 0x13dc376c59d09ad 0x554377c1110002 0x168c2c346f182a2) (w 0x1bd60a981868de7 0x157e2c385a30abd 0x772013c277004d 0x135c00046f7833a)) (q (w 0x11d423744d789b2 0x1be62d1850089b3 0xf82275c4eb0a35 0x18c080451b824a) (w 0x1bf627385128df7 0x14b224ac3e90929 0xec07f452d8cca 0x1bfe18a84868ccb))) (q (q (w 0x15b22c3c6f90b0d 0x72425b456d8afe 0x704243457f897a 0x1bf637e85628df3) (w 0x12f425b81c9090d 0x15a62d185688393 0x166c2b547018a1e 0x11ac20685898b12)) (q (w 0x1c1627582028e07 0x12f2383c0af01f9 0x18c00447098632 0x125626184948e17) (w 0x4f2386c1ed0c1d 0x8fa387c4470886 0xce4199825106aa 0x1c4e136825a8e23)))))) (q (q (q (q (q (w 0x180a38ac3390666 0x94419b4717875e 0xacc19b425186b6 0x8fc186830f0782) (w 0xc0a128c2510e22 0xcdc19c830d000a 0xace00f86db0046 0x1162388c3a70c0d)) (q (w 0x166c2b047198832 0x166e05b80fc8ac3 0x5140f0471b8db6 0x194045871d8272) (w 0x40405b86030d86 0xacc19c82570e36 0x1b6c05b83af0c06 0x23436181008e37))) (q (q (w 0x2dc1d782b30e36 0x110c09c471f8db6 0x19404781e1028a 0x1c6c38f81030d86) (w 0x180c15986db016e 0xb5434e42b3875e 0x88c2f0469d8c06 0x4f6223813c8e37)) (q (w 0x1c7e00f80230671 0xafa390c313047d 0x1b0a391c01b0046 0xcda361c60300c6) (w 0x180c387801f0046 0xacc36d8355075e 0x110c391813c8e4b 0x1c9415986030d3a)))) (q (q (q (w 0x1c5a09ec711075e 0x180a15cc13d0572 0x1c3e15983af0e1e 0xcda388c30f0785) (w 0x4f436d871f0cc6 0x198e387801f0572 0x5fc1ee840908a9 0x13fc2ae857b0813)) (q (w 0x16542cc84ed09ca 0x7b41f4863f092a 0xa742e7860f00e6 0x181c128835f06ba) (w 0x182c19d8143074e 0xcdc30481370c1a 0x1a642238439087e 0x130c15386630886))) (q (q (w 0x17c436d811b098e 0x6c15c813d0566 0x1c5c3878017003e 0x1ce18a823e802f) (w 0x8fa09bc3390c09 0x17c209ec35506b6 0x9460f381ed03c6 0x8fa14ec3c50c0d)) (q (w 0xaec08042b386d6 0xaee09e83c68573 0x1c5a27fc11303f9 0x54c2ff42b98572) (w 0x105421e83d08abb 0xb4c09e833687a3 0x196c1ee4415857e 0x7b409283e9092a))))) (q (q (q (q (w 0x17c41e685cf0c1e 0x182c19d835f06ba 0x10fc1e081e50c1a 0x1a7422186090872) (w 0x1b0c00b808f05f6 0x181c20a80650bd2 0xae41d68605074e 0x181419c83af0c06)) (q (w 0xc3c11f42fb875a 0xa7c19c84158ce6 0x16c31f449585f6 0x183c30882510c96) (w 0xd7c1ae839b0b9e 0xcec1d38607027a 0x10fc19b860d0c16 0x110c30484470872))) (q (q (w 0x5c3018495057e 0x1b6c1d782fb0572 0x128c0e28488802f 0xaf43014251893a) (w 0x3f200bc3af002e 0xaf60f282b98116 0x124a00bc0170201 0xf3430542fb8692)) (q (w 0x1bf40e944958c12 0x1666239849c8af7 0xf1c303464b87ce 0x158c204465b874e) (w 0x139427385790a06 0x1434288851309da 0x130c0f683e903a6 0xc0a204c125098e)))) (q (q (q (w 0xa0c15f44c3861e 0x180c32d832d027a 0x1b0c37483a70c0e 0xa0e00b80af075e) (w 0x1274250814d0805 0x182c204860f029b 0x110c21f81970c12 0x25419883110d32)) (q (w 0x2a42e780b70be2 0x1a741aa82d5002e 0xb5c30682d90b72 0x181c1d786030506) (w 0x180c14182b5074e 0x1a6a00bc6db075e 0x160c284428385aa 0xb560a28138856b))) (q (q (w 0x22c204c71d03c9 0x139e05680fd09cb 0x8dc00086ed0a45 0x140e170823e89db) (w 0xc0a284c05501fd 0xce419b850d861a 0x2d4080801d0a23 0xf0a2b1c0050a47)) (q (w 0xdc42c1c3c7053e 0x4421b8c239047a 0x9c41e1465b8d12 0xc5425b4663878a) (w 0xb6c22e823f0ce7 0x1a6e18683008d13 0xef236dc4cf0c21 0x15642c046ed85a2))))))) (q (q (q (q (q (q (w 0x1bf60d681e08b03 0x124a387c2dd0789 0xee232ac4c90caa 0x15142d447178cae) (w 0x1c9626483790e47 0x9ee13d828109d9 0x11c2140c35d0665 0x1032100c4130402)) (q (w 0xbbc27647278832 0xda411f42ef85ee 0xd9c15942f786da 0xdb616d85028567) (w 0xee2281c2570671 0x1632342c37b0d0a 0x1ca62a5846b0ab2 0x3e22abc5810aad))) (q (q (w 0x193c1dc458180aa 0xb1c229453d8a7a 0x13242d785408c9f 0x1cae2d484c88b5f) (w 0x16a2396c3870e2d 0x168626485a10b46 0x14a411b45a38956 0x15062ac85408a53)) (q (w 0x8242d4c4eb0b61 0x148428a472f8992 0x13240e885b10a2b 0xcc4010833283a3) (w 0x1cce11182048e63 0x1cd6398825b0661 0x194239bc35d0781 0x7c09c46618cc2)))) (q (q (q (w 0xf0239cc1df03c2 0x132239dc2a50542 0xfa41ed45a58b4a 0x1cfe04481e08e7b) (w 0x1272292c525046d 0x51c201474187ee 0xce40558372828f 0x149c11b43738662)) (q (w 0x108e0b48422846f 0x1322293c5590a95 0xdea102c2050b52 0xaaa2a5c4c90e46) (w 0x91c3204559848e 0x1c8e12b83308b53 0x3f43a1c0390201 0x1c2e02f870a8e8b))) (q (q (w 0x1bb2328c4d10ca1 0xefc34446ed89aa 0x1a261d3872c877f 0x2342c3a70d09) (w 0x137c00044dd89ba 0x626d800089bf 0x44226dc4f70221 0x16c4264411189f2)) (q (w 0x13262d684c889ef 0x14aa279c52109e5 0x164c00044f98b3a 0x14862c985248003) (w 0x137227ac54f09e9 0x153c11b44dd8a9e 0x137e28f84de846f 0x191228fc3110df1))))) (q (q (q (q (w 0xb841df452589a2 0xefe267868885c3 0x14ba295c27f0ab1 0x354399454f8a8a) (w 0x164e00d81e48ab3 0x7922cec3810789 0x22420442d585aa 0x5bc0b145ad800a)) (q (w 0x2342d8c2170426 0x169422c4645800e 0x1be635282b08d13 0x10ca366c6cd06fd) (w 0x84a396c4bb02ee 0x90c276473381c2 0x71c04847478492 0x3f407780f300fe))) (q (q (w 0x2461ce870e80ff 0x77a077c4190d11 0x18cc29840f38286 0x153c1bc41c788d6) (w 0x1634293837a8d13 0x84407181b08e93 0x149c2b2474b842a 0x9fc12383db06f2)) (q (w 0x1564233837a8acb 0x2b4004474d895e 0x254080474f8166 0x1d4e121827a8ea3) (w 0x8dc2b347558492 0x10342b6853e8eaf 0x9fc12383cd0646 0x15c080475985ea)))) (q (q (q (w 0x1d7605981008eb7 0x196a3afc04b0ea1 0x12da3b0c421083e 0x1d8e240872d8e5a) (w 0x1d323b2c2ed0665 0x16b23a6c38f01aa 0x67410945ad811e 0x18cc2a347678196)) (q (w 0x1ca639483788ed3 0xcca392c27f0e49 0x12c07d476b8152 0x13842bb40fb8196) (w 0x19ce18986728aef 0x1064255476d8392 0x1dc604483028edf 0xaaa3b9c3370662))) (q (q (w 0x137a147c293051e 0xabc155802f001e 0x116c14b8422801f 0xcda211c3e908a6) (w 0x11d43b747758482 0x85c11681628edf 0x8540df81b08eef 0x7823bdc2170ef3)) (q (w 0xdb41e2477d8116 0x1e0612383228eff 0x114a322c08f0c89 0xd541e1441f883e) (w 0x9ac3b947838efe 0x94c3b947858476 0x1e141e342538476 0x1e26176846e8f0f)))))) (q (q (q (q (q (w 0xeea3c5c22d0231 0x1d5c1f9478d8cae 0x1e4602580fe8f1f 0x6ca3c9c42b096d) (w 0x1e560f281e3037a 0x12823cbc0b3026a 0x1e6e0f387998676 0x1e761b08357047d)) (q (w 0x1e7e1c8833d076d 0x1d043d0c31904a1 0xa7c32147a387ee 0xff4128429f8626) (w 0x79c37b46438476 0x10a411684bc8def 0x120c11584ba8f4b 0x8ec13982508f4f))) (q (q (w 0x16ac319846a8f53 0x1eb60d781e48f57 0x7d425147af8162 0x1ece0a484a28f63) (w 0x1ed620181150911 0x3f23dbc6930785 0xbd43c047b98196 0x12ea2d7c5af0f03)) (q (w 0x10b425c417782ee 0x1d36111874c8f77 0xf6a3dec05b01fd 0x1b923dfc241079a) (w 0x12040a646e5815e 0xfdc09c47c18476 0x1d8c11f47c387fe 0x12cc139849c8ec7)))) (q (q (q (w 0xc8c009824e8f8b 0x4841ee4013864a 0xfc07f412187da 0xfb61fc849c849f) (w 0x72611e842b0391 0x116a3e3c23d0865 0x1f2616886ed0aae 0xc8a3e5c2f50649)) (q (w 0xfa422d47cd85ea 0x1f4605680fc8f9f 0xf12103c4e9040d 0x1282274c36b0d26) (w 0xc6411f47d38906 0x13a627483c68fab 0x1f5e13f86890a55 0x74a3ecc5350add))) (q (q (w 0x1a4c34741d38a2a 0xaca347c36b0566 0xc5424442d385a6 0x78c05681b2862b) (w 0x29c080448983be 0xbcc0e681a88fb7 0x142c1e7846b08da 0x1d8427084db0ab6)) (q (w 0x11f423d87608353 0xfc41f781a8839b 0x194411382250446 0x1dbc2558493091e) (w 0x16142628475095e 0x19242a986ab0aa2 0x3541bd41a98aaa 0x89e06e8008844b))))) (q (q (q (q (w 0x8fa1e7c161042d 0x1a121f7c39d0732 0xbd436743f18712 0x38407f447d8f9a) (w 0x91c37c87808927 0xbd436687808957 0x19ac2a087ca8a17 0x85404582108aa7)) (q (w 0x156e3d0849c8aab 0x194612887b50299 0xf842afc55f08d5 0x21c00c80088d9b) (w 0x1be635181828d9f 0x85a15ac2b50309 0x21c004476183b6 0x1ed60d281ce8f43))) (q (q (w 0x4540a281b303c1 0x1bba3eec7950272 0x11ba08fc127023e 0x1a8c0bf47df834a) (w 0x9d413783368fc3 0xccc00e87128fc7 0x6c3ca47e58672 0xcec3ba47e78fba)) (q (w 0x1dde3bb82128eeb 0x78c0ef80b30f41 0x12b62cb84ac8fd3 0xa0a2cbc1250c55) (w 0x1fae1e183c70732 0x7823f6c04b0201 0x12f215cc0ad0572 0x1a3c34647ef885e)))) (q (q (q (w 0x1fc61f3849c8d1f 0x93a136c26d04b9 0x37c07f424f80be 0x1fd612382ae8fe7) (w 0x17c23fbc2cb08b5 0x165c2fb46c58d8a 0x1fe60a4849e8b2f 0x114c3fdc2c70c05)) (q (w 0x193e26a864e8ffb 0x194a382c70509ed 0x191c15783df02fa 0x13f20bec2470d96) (w 0x4020abc15709ba 0x4ea1efc0a500c2 0xab209dc191088a 0xd0c34244fd8a9e))) (q (q (w 0x1a160af80088c8f 0x9fc38c852d0559 0xc6424347ff8596 0x200e25e88018972) (w 0x12b626284ad0921 0x1ffa402c1590231 0x12b23ffc4c7098a 0x11d4256c41907d2)) (q (w 0x18400448078c1a 0x79410580fc9013 0x17a411985ff014e 0x11d4256860d0876) (w 0x202e30782190c12 0x10ec09c801b0201 0x202c23a84ad0c1a 0x18240f381f3014e)))))))) (q (q (q (q (q (q (q (w 0x201a256c60f0432 0x79c25686c50876 0x12b630782190c12 0xf7c09d805d0d75) (w 0x8c40b781730bfe 0x7ec36285f10232 0x4ee0e184ad03ee 0x3940b7c3df0011)) (q (w 0x17fc3628555042a 0x2014256c5f10462 0x17c411885ff0d8a 0x2840718102900f) (w 0x57c0c6816f1017 0x17fc362813b095a 0x18320b7c5f10462 0x165424883e90876))) (q (q (w 0x11d41e6846d0b0a 0x18240f384c5033a 0x7940b781f70c1e 0x1eb42ff82330bd2) (w 0x792256c16f014e 0x174404480d8116 0x203e05381e49013 0x1d22408c0a701f9)) (q (w 0x3842f0846f071e 0xdf23a4c0cb098e 0x9fc1c7846d0ed2 0x3842f08475079a) (w 0x20242f482330bfe 0x1f6c06584c70d86 0x6740fb860f1022 0x18240b784ad101e)))) (q (q (q (w 0x4040468808895b 0xbd4366476981fa 0x1c9c30646cd848e 0x162c303856d0f06) (w 0x1ca42358381070e 0x1c4c3b54727898e 0x1c9c17683390e3e 0x18241e686cd0c0a)) (q (w 0x29c13f82a70236 0x1b3623a84ad02de 0x1bec389c0650271 0x6c389471f8202) (w 0x1b3438f86028e27 0x12b40b78145014e 0x7dc0fc880682df 0x12b40a2816f0c1e))) (q (q (w 0x394004413b8276 0x4cc11886b482df 0x17fa0fcc6c50be2 0x4d42f486c90466) (w 0x1b242ff44ad8262 0x1b142f881330462 0x7e409d4133895a 0x7e609d81331022)) (q (w 0x17fa256c2f50c09 0x11142f4466d8cda 0x12b2366c2330d6b 0x3f420287490fc6) (w 0x7940ce83e5086e 0x3f2202c60f08ea 0xf4c202801d0d92 0x7e420381f703e6))))) (q (q (q (q (w 0x1ae440441f98276 0x7e62ff81f90d8a 0x7e2202c08b0fa1 0x1b120fcc13b0d9a) (w 0x7e405380a11012 0x29c22286c483f3 0x4ee09d81f90202 0x85a0fcc7db0d89)) (q (w 0x12b60eb801b0d92 0x7417682f5026d 0x7940ce86c90e92 0x7dc307847501fa) (w 0x182c0ae81f9095a 0x7cc0f781190276 0x17a411985ff0d8a 0x18241238604826f))) (q (q (w 0x182c220813683f3 0x110430541378276 0x29c22086c4895b 0x4de09d860b026e) (w 0x8b421488010f49 0x7dc0f985ff0232 0x17a4362823303de 0x4ee09b86110882)) (q (w 0x191e26282f50c8d 0x1b12366c22d0e95 0x1c7e0d7880b031a 0x5c4384c709090d) (w 0x7dc0f981190cea 0x854109871f0362 0x182238fc1370c22 0x9fc1f486030886)))) (q (q (q (w 0x149c2ca837f0922 0x11bc306858d0b0a 0x181425e82f5085a 0x121c37f876b0632) (w 0x131c26284730a3e 0x191a28fc60f033a 0x1dac30386050212 0x16161c08313072e)) (q (w 0x8fc17b80250189 0x130c21785850746 0x147c25d84b90126 0x7dc0f9860f0232) (w 0x4dc30881e70362 0x1784065813b0c16 0x96052875b0b72 0x58c152843b0865))) (q (q (w 0x24e33a84bb0972 0x5c4219843b02c5 0x24c11e8319097a 0x7ec40286c4818b) (w 0x24c062848703ee 0x38c07080250422 0x184438f86c901ca 0x24a012c13b026e)) (q (w 0x714109821101ca 0x4dc3088025037a 0x1840c840258276 0x6c2049c6c9041a) (w 0x1b1404982170d72 0x4640a4814503e6 0x70c09b8611045a 0x29400440c5804a)))))) (q (q (q (q (q (w 0x57c40581030277 0x1b1404980c5031a 0x4640a481f3028a 0x184401281c3045a) (w 0x63c4064025826e 0x1d141ef81010012 0x17c405382330bd2 0x3f401285ff0462)) (q (w 0x17fc11885f1014e 0x10f41e94025804a 0x8ec181409387ca 0x1212062c33704b6) (w 0xb4430d41378e12 0xe242f341498592 0x4bc3ca41bd870e 0x7ce05b8100838b))) (q (q (w 0x1f920fdc5030e25 0x7cc0a281fb07c6 0x23419c808b03ca 0xfc20a2c0b70012) (w 0x143406241fb898a 0x2dc3a18144818b 0x19b20a2c0b701fa 0x2dc0a28005038a)) (q (w 0x83611885f0828b 0x9fc15542318bfe 0x5160a282308747 0x221e9c0e30e0d) (w 0x2d436443e380ba 0xf4c404810101fe 0x10be07280fc87e3 0x22242c3f10289)))) (q (q (q (w 0x148a281c05500ae 0x1a24158450d87a6 0xec10a451f898e 0x512291c0e501fe) (w 0x6c410b450d8a1a 0x2dc07f803b0dd6 0x143400480e501fa 0x84a0a2c14507a6)) (q (w 0x1aa2286c0ff0d9e 0x131c12382cb009e 0x14f629e87ca8b0b 0x14320fdc2f503f5) (w 0xf7c2e7450d8a46 0xa94219458d8d8a 0x179e1158210854b 0x3fa30dc6c901fd))) (q (q (w 0x1a26004864781ca 0x636071818d042d 0x38c0c687a101f9 0x1634362805d0012) (w 0x1b3e07180fe8d53 0x1b3c354858d0d11 0x202407f458d8d52 0x384354c6c50d13)) (q (w 0x2ee05d80fc8dd7 0xb04303833b078d 0x1a7c1558641064e 0xdf42a485470a66) (w 0x17cc123827f0c83 0x111422385fd0c12 0x182c04a84c70876 0xfc42fa81010882))))) (q (q (q (q (w 0x14aa2fec6c50196 0x182412386a78d4e 0xb0422384450be6 0x181c1e183c50676) (w 0x182c2fe83810712 0x17d408080950882 0x17d636283f1098e 0xf1419d82c10d4d)) (q (w 0xe041c486070786 0x91c3208247098e 0x1a64306860904fe 0x5ec263843b088a) (w 0xfc4302858d0136 0x12b436280cb0bea 0x1bac36288090bc2 0x17d6367858d8d52))) (q (q (w 0x131c30282f50fad 0x17d40c6858c898f 0x8ec1d2418d8d8a 0x21c07e43a58472) (w 0x6362c680e3031a 0x198a0dec1bd0bc9 0xa9425d43a5874a 0xb8c11f42a58972)) (q (w 0xb1c1dd44bb85ba 0xc8c35282aa8b1b 0x17d61fe84648bcb 0x17f6241822b0971) (w 0x8fa320c27f06f9 0x157c1ed42e585ca 0x1dcc002825a8abf 0x54c207425b8606)))) (q (q (q (w 0x1aa628381848d4f 0x1322367c6db0c0d 0x31a32fc3cd0cbe 0xd242ea46db804a) (w 0xd1431845d58686 0x174a2eac5d50bba 0x182a2e9c62106a6 0x18242428441098e)) (q (w 0x1bae05682bc898f 0xb0434c8445098d 0x181c1e383c30702 0xcec2428605068a) (w 0xf0c13987d4890b 0xcca263c3c70b06 0x128a2c1c0b70ed2 0x181c263c4a1098e))) (q (q (w 0x18141a483450c1e 0xcec2e784850b06 0x1222242c20d0466 0xbaa2c1c1150252) (w 0x189a383c23b047a 0x77a2e9c5d50ba6 0x9bc39a41c18382 0xc4418145d58662)) (q (w 0xe5c21984c08623 0x121433644c1847a 0x20c1f1448583fe 0x78409786db0202) (w 0xcec11880a703c6 0x12140ff866d004a 0x8e417b86808463 0xcc413784a285ef))))))) (q (q (q (q (q (q (w 0x1216121878e87c7 0x130a09dc0a10275 0x133438c4627811a 0x169e26585a68db7) (w 0x1d6a384c3ad0f95 0xebc2954713814a 0x1c661d4879e8a57 0x1e0238fc2710f09)) (q (w 0x13542c64727875e 0xf8e1b083e28b1b 0x16ba3a2c0050f2d 0x91c24245af875e) (w 0x19862688660890b 0x1ff2285c3af0a15 0xec42f2474989aa 0x15961d885648bcb))) (q (q (w 0x1f32267c4cf0e31 0xeac2c64719875a 0x1636268876e8757 0x11f2392c3af0e49) (w 0xec4255447d875a 0x1d2e1d887d68957 0x5f23acc3b10eb1 0x1344211417d8762)) (q (w 0x1da60b884328847 0x91c164804f055d 0xf341ee43a98752 0x40c00186e08edf) (w 0x187c16485c88dc3 0x16d416485e28c3f 0x1e1621d866c8f03 0x12aa3c7c299050d)))) (q (q (q (w 0x12c032860304fe 0x4e23cbc60b0206 0x7823cfc1b3000a 0x3743e841bf837e) (w 0x202404587968f4b 0x8cc13f86988f2f 0x7fc33684410c16 0x8c4065850a8f97)) (q (w 0x7fc33684450c12 0x8ce3e582330d32 0x19b410680ad0d11 0x1e5c0f2468983fe) (w 0x8cc3448103031e 0x1824220820d0462 0x8c60ff866d088a 0x2dc0f1818f0201))) (q (q (w 0x8341188605028a 0x17820ffc1ff0cda 0x1743f9420d820e 0x8ce02c81008463) (w 0x4be3f4812f0011 0x16fe2df82cb0c29 0x1df2344c2230b4d 0x2b4081477d815a)) (q (w 0x1f2e38486208f2f 0x104a3e6c27f06fd 0x4dc3dd47d584fe 0xe7409e4137885a) (w 0x6440eb82108faf 0x199e333806e8ffb 0x1cf2400c1ab0231 0xc643284807879a))))) (q (q (q (q (w 0x6a60d483b88633 0x7c095880103c1 0x194616586da803f 0x121a405c3490e11) (w 0x121e15288030f8e 0x1f1e00d801903c5 0x782406c2f50ac9 0x16842d3480f8162)) (q (w 0xc5425145a18996 0x8ac1094315893e 0x204e1ae83c68b4f 0x205630b81250be5) (w 0xf34353858908d9 0x5fa40bc1a50b13 0x73a2c3c46d0b0e 0xf3409286a70e02))) (q (q (w 0x1d5a380c1a5046a 0x5041fa82910612 0x104c238846d04c6 0x1c040bf83dd07c2) (w 0x197434a83cd02a6 0x143c37985130ada 0x8d409281a5039e 0x17bc0a985fa87eb)) (q (w 0x144e269878c8a1f 0x17be08481070b65 0x1ed2380c4d30cb1 0x141c156475783fe) (w 0x1f8427b47b58306 0x7fc26684c88fc3 0x8160ff82049033 0x131a3efc2f50fbd)))) (q (q (q (w 0x11cc3cc44c786de 0x91c13f86348f33 0x183231ac2af055a 0x45c27f481b8c7e) (w 0x81e103837c89ff 0x3f21bec4750cc1 0x2076070850d8a1a 0x14a220fc2cd083d)) (q (w 0x13821c8c3930722 0x108621081eb03d2 0x3fa35bc0dd0d6d 0x15b4207481f80b2) (w 0x20861c383ba881f 0xf1a411c0df0a11 0xe6425d482585b2 0xb4441048278786))) (q (q (w 0x7fc3294821899a 0x20ae1c482249053 0xf0a3c4c4730f11 0x3d2416c77f06ce) (w 0xda425d40f5862e 0x81218bc3c3078a 0x87c26d4205834a 0x7fc1c4878c905f)) (q (w 0x7ac08e81ce9063 0x7fc0a987049067 0xf1c1ce82b28e0b 0x9941f94835878a) (w 0x59c0b5845908aa 0x99617383c482d7 0xb921f9c6ff0785 0x54c10142df85be)))))) (q (q (q (q (q (w 0x66c0cc81188407 0xb961e684708333 0xafa2bbc5770849 0x15a420946ff84f2) (w 0x209a41bc3cd0e56 0x209e04888350566 0xb7441cc2b30785 0xb8c349483b878a)) (q (w 0xe641b68834907b 0x19de1718676907f 0x1c221dfc3bf0c21 0x6f41dc4841812a) (w 0x1e6423746578cae 0x16ec16385c48f33 0x1c342e741498292 0x141609285048b77))) (q (q (w 0x171609282470cbd 0x16e2386c2c70cb1 0x614421c603009e 0x17ac39385ec908b) (w 0x17b61d5860c8bd7 0x1aa609286a90fe9 0x211e08c88010b4d 0x1f5207cc05701f1)) (q (w 0x36426e484982a6 0xe242f044dd81ae 0x2136092876e9097 0x116a427c3cd0fa9) (w 0xb4432c4851890a 0x17441a9861c90a7 0x171c1a985b28c3b 0xee41dd861d0592)))) (q (q (q (w 0x171e0f887d28b67 0x17bc2e5810b0b69 0x177c1a9863c8b6b 0x17be1d986568b97) (w 0xef41dc83870c3d 0x16cc1c385ca8c3b 0x177c1a286288b67 0x16ce2d9861c8b97)) (q (w 0x123a30ec0e10429 0x16ac32485a3089e 0x95e12b8336889f 0x178a2d1c6530dcd) (w 0xfa42d145e38712 0x19fc22783b68c3f 0x5f42a8444f8cd6 0x113a0bec2c7077a))) (q (q (w 0x17742ed8475070e 0x28c37e444f8bbe 0x116420b83d08147 0x65c2d287f68bb7) (w 0x1ce43cf84888b4b 0x18a60cb87c88bbb 0x18ea31ec0df0d59 0x222e4c5c910a6)) (q (w 0x4d43f4463b8f8e 0x2cc3ad41358012 0x140e28181f28c93 0x40401c82b90c75) (w 0x17c081463b81fa 0x1ab60bd881a8caf 0x1562104c1ff0411 0x7fc337455983fe))))) (q (q (q (q (w 0x1b9e1d887f48cdf 0x20aa1d1c3af0745 0x133420f46fd874e 0x1e7e1d38820883f) (w 0x4da0dfc1c3037d 0x7fc1034137822e 0x81e11a85048387 0x18d2282c1ff0e5d)) (q (w 0x43c0b543ad875a 0x5ae1d3853c821f 0x1d321d3c3b10b89 0x8d441943b183fe) (w 0xebe1d786408a7b 0x1ea2101c1ff0405 0x133407745c584e2 0xe9e11a83a681df))) (q (q (w 0x18a231ac2350d51 0x1b8438a464187d2 0x2dc31d46a98fca 0x1b861f384648c77) (w 0x14b622d852d0dcd 0x22397c2b90269 0x148c143474d9046 0x1bea291c43f07a2)) (q (w 0x3d41e147a98166 0xda43bf40f58732 0xb2c37343998786 0x1f1e0d780088eff) (w 0x172638b83870b91 0x1b8e3fb86e308dd 0x50e24481430bb9 0x1ce2244c38f0d11)))) (q (q (q (w 0x46c36c40f381e6 0x6bc40745dd8482 0x6a61ca81a88d13 0x1b9a1cac1450c75) (w 0x1540044739858e 0x183432085b88f93 0x1782320c5e90c12 0x208c30686110352)) (q (w 0x1542dc41a98c82 0x3940d4810b01fe 0x17220d4c0090b9e 0x17ba2e4c3b30ba6) (w 0xdf430845ef9046 0x17242f7800886fb 0x17261d985d30352 0x1f242f7c10b0b71))) (q (q (w 0x6a42e4861b089e 0x1f420d4c3b30ba6 0x6a60d4844f81c6 0xdf6304837d0c19) (w 0xecc2e981a90cda 0x2402e86468353 0x6a60d4844f889e 0x6a42e4c1ff0bfd)) (q (w 0x6a61d985d306fa 0x186e2ff81ff06f9 0x191e0d780b10811 0xe541be83530b9d) (w 0x10bc35d41a98352 0x10be0d4837d814e 0x1bda35dc7090c09 0x11d423784910236))))))))) (q (q (q (q (q (q (q (q (w 0x182430883e90db2 0x186e217861a88df 0x1bde0f2808f0f29 0x1654379856108dd) (w 0xbb4329872b0b56 0xcec19983370482 0x17241a186050156 0x1834217861b0352)) (q (w 0x5ac411884a8353 0x2dc05686050012 0x1c743d6442f812a 0x1f242dc446f835e) (w 0x190421780fc8b93 0x3fc3e885c88c37 0x1b242e7861b0216 0x1812085c6c91022))) (q (q (w 0x42c1a185c9872a 0x85411688468217 0x5ae1c4816a8c37 0x169e10b85a71009) (w 0x7fc2ff844f0215 0x18a421785b88217 0x173c1a9860907d2 0x1b242c0442f8bd2)) (q (w 0x16e421780090b03 0xd4c30483e90c52 0x40a320c5e90b9e 0x180c364871d80b6) (w 0x1904323860502fa 0x17a431485b9085e 0x173c1a9860907d2 0x1b24117850c82fb)))) (q (q (q (w 0x173c0be81070bc2 0x10be1e8860a82fb 0x143630d815b108d 0x5f60d4837d02f9) (w 0x20721bec417097d 0x5f430644bf845e 0x18142e9855282fb 0x25408583b3016e)) (q (w 0xfa42d2461b814e 0x17a430486c30b72 0x42c003810300aa 0x17bc2e7461b8c36) (w 0x18a640885090bdf 0x186c320c7d10011 0xafc3df860a8c37 0x1c341608603087e))) (q (q (w 0x16ac2b083e90e02 0x173c05587dc8e03 0x1c041a183530c0a 0xfc01c80070c12) (w 0xe2406e85e08157 0xccc30247018e2e 0x1c043dfc33b0686 0x2ac0048085011a)) (q (w 0x29c08385ce8157 0xe406f81010bc2 0x1bf2055c0ab020f 0x18ec2f0860505ea) (w 0x149c0f385ff01ba 0x2343df866b0b46 0xfa40558009010a 0x42c0be861b0c12))))) (q (q (q (q (w 0x154c30240ab8c1a 0x17408180950ce2 0x40c33880a70ba6 0x2ac08583b300ba) (w 0x1c342f1871682fb 0x7cc30243b3888e 0xe406f83b30686 0x5f60be80ab0216)) (q (w 0x7ce1a187af0c09 0x7cc1d9c70d0d31 0x240d785a70252 0x5ec1d941f382f6) (w 0xcdc2ee86f68767 0xd0c30280b10f7e 0x158400483b30676 0x111c30b43b38b56))) (q (q (w 0xecc30444478e1a 0x2ac08581a903e6 0x212c38b41a982fa 0x6a40be86c683e7) (w 0x2143df84468aa7 0xecc0d48009011a 0x42c055817d0aa6 0x1f4427d800882fb)) (q (w 0x1f3430141a98156 0x9c06143b38c16 0x4a402c85b5018e 0x2043d281dd0202) (w 0x79c004808b010a 0x6a408383430c3e 0x9e08580ab02fa 0x2343d280650d51)))) (q (q (q (w 0x18143a780090202 0x194013860880cb 0x5f40d48107089e 0x19c2013c60d0156) (w 0x9c307406580ba 0x1b0c1d485ea804f 0x1b2c29c85b900be 0x15442c081030d82)) (q (w 0xe240b583b9012a 0x1792040c609000e 0x180c0fc82c904fe 0x16e430282f50872) (w 0x178421a860b1046 0x9c30283430102 0x17c06287e48103 0x2040038671016e))) (q (q (w 0x24056846e8103 0x42e17a82e48157 0x9c21d80810155 0x2ae27d866c8103) (w 0x1f72094c4390c05 0x19ac2a080071082 0x20405586050686 0x1c05b87dc82d7)) (q (w 0x1c520b5c08102d6 0x25435f40c5818a 0xd0c33585410e12 0x20405580650c0a) (w 0x182a032c64102d6 0x23c39f4081886a 0x5ae0fc86028157 0x1920bec0b70189)))))) (q (q (q (q (q (w 0x5be03280e302de 0x5bc013878503e5 0x220b7c0650a32 0xd0c30280b70e86) (w 0x1df20b7c06502de 0x214045843b05aa 0x196032816f004e 0x1943e886290011)) (q (w 0x1d3c272800882df 0x6a60b78065020e 0x776305884f0c05 0x7ce2f081090b71) (w 0x21406e810100b2 0x1940b781070012 0x1dda032c60f0352 0xe40044085835e))) (q (q (w 0x41e18c814c81bb 0x40a0a6c0b50eb5 0x2d437d416f80c6 0x6be00b86528353) (w 0xa1216ac5bb0be1 0x13c3da42858536 0xc661ff87b085cb 0xf1a1d4c4cd0c19)) (q (w 0x1b4c30642e385c6 0x111e26a860c8773 0x1a4a227c5ef0c0d 0x1b44308446f86b6) (w 0x9fc16582e4899b 0x1ab4305860d0b72 0x4942db42e5802e 0xd7c1e344e58b82)))) (q (q (q (w 0xea61d4861089f7 0xc4e18783130e69 0x1ab4165804f0569 0x152a15ac60d0b72) (w 0x13f41bc4539802e 0xc8a27ec01704fe 0x5c1de4323802e 0xdee00b837a877b)) (q (w 0xeea1bcc01706f1 0x5c1db43bb802e 0xc9e00b8326876f 0xc92194c0170651) (w 0x5c1bf4325802e 0xab600b82ac86ff 0xaaa157c017055d 0x5c15842ab802e))) (q (q (w 0x152e00b87168563 0x7422a9c0170dd9 0x5c32a41d1802e 0x13de00b84f68b03) (w 0x1caa2d3c0170b55 0x5c33545ab802e 0x132600b84c88b6b 0x3a2dbc0170e51)) (q (w 0x5c282400f802e 0xec600b83b08a0b 0x20a2147c017051d 0x5c00945bb802e) (w 0x177600b86588027 0x197a112c0170449 0x5c3d545e3802e 0x17be00b878c8bd7))))) (q (q (q (q (w 0x168230dc0170cc1 0x5c0e145a1802e 0x144e00b85128387 0x1c12314c0171031) (w 0x5c0774641802e 0x194e00b883081df 0x1f8232ac017106d 0x5c1034659802e)) (q (w 0x18d600b8634840f 0x187a102c0170409 0x5c2d2461f802e 0x16ce00b85b28b4b) (w 0xeca2d1c0170b45 0x5c01343b3802e 0x197e00b870c804f 0x16d200bc01700c9))) (q (q (w 0x88c10140658a4e 0x184430585e10bfe 0x70e06a81c28407 0xeb613f83ad0c49) (w 0xd361a683510a51 0x7060f881c10941 0x1b720d6c1ad101d 0xa5c22c43518162)) (q (w 0xb342a885790776 0xb0c1c283ba852f 0x100e3f184028cc3 0x19ae00285ad0e29) (w 0xd0c2da867f076d 0x3941e744d389a6 0x19b615083d0879f 0x402282c1530a09)))) (q (q (q (w 0x7fc2ff86df0d86 0xac234cc0a7004a 0x9fc29f85330f22 0x14ec2a283b30196) (w 0x101c15382470652 0x15143dc83b28d53 0x1d4402582b10a5e 0x101c13f8095054e)) (q (w 0xaaa354c6a9048e 0x9ec075851f00d6 0x1a7c1948097017a 0x15242a384f30a66) (w 0xd1c19f837b0a9a 0x2f622085e880d7 0x3ae13f860b009e 0x3f406480150d91))) (q (q (w 0x5601280a70202 0x1dfc36585790bb5 0x10d430686ad0596 0x18242f48069098a) (w 0xcca064c441087a 0x2dc0a286890986 0x7043d88118828b 0x60422d811b07ce)) (q (w 0x14dc36586a30af2 0x183435682cb0efe 0x53c0ae860f086a 0x51430280c90692) (w 0x10f430480150b9e 0x131422085e90d8a 0x9e4075833b00d2 0x1b8a00ac27f0c16))))))) (q (q (q (q (q (q (w 0x16e4301860d0d5a 0x10fc21a83e708e6 0x183c25184a10a12 0x173c262833b0692) (w 0x17a40ec819d014e 0x181417a83cf0882 0x2cc00486c9016e 0x161430440c9815a)) (q (w 0x10d421e86030c1a 0x25428485b9087e 0x17a436480b70c0a 0x2b405980090882) (w 0x164c20440c98192 0x1a642a885ec81d7 0xdec2e78543086a 0x32c0fd82f5068a))) (q (q (w 0x51607085e10712 0x42608486490b71 0x178408481450b91 0x11f2084c6c901c2) (w 0x1832035c2f500d6 0xbea0a2c6090efe 0x1aa430541818d42 0x1aa425641c185ea)) (q (w 0x6020fdc60305ea 0x6320c0c80b08ea 0xbee0ff85ff015a 0xd1e0ff818d0bfd) (w 0x17fc1a380c90381 0x214419441c183fe 0x4fc1c5838d1016 0x14342f0869f0af2)))) (q (q (q (w 0x184433c85310d96 0xb2c3ff84fd055a 0xbd421b860d0d5a 0x7042dc860904fe) (w 0x17436180550bd2 0x2404a84c50096 0x182c05385cf05f6 0x2cc36482150192)) (q (w 0x3260ff85ff068e 0x16e442182cb0559 0x1b2406480fe8383 0x7fc2ff83470166) (w 0x1b2417d80090cca 0x7fc2ff83470166 0xbee0fa81e08193 0xdfa1a3c0c901f9))) (q (q (w 0xab429785450f72 0x13b21c6c2f50192 0xe2c06980cf0132 0x1a7c1bc837f0e12) (w 0xbd429785310a8a 0xb04164829c819f 0x1c9a14ec38d01a7 0xcec1c5c6e70d4a)) (q (w 0x182c21e83c30c12 0x34e14e80d304fe 0x17fc0c6810901f9 0x324069860703fe) (w 0x34e14e827f0c16 0x17fc07e86490d91 0x634064810983fe 0x40214ec1ff0bfe))))) (q (q (q (q (w 0x7ec304438d8192 0x34c025838c83f7 0x1b22069c29d0b72 0x7fc2ff83470df6) (w 0x34e06986030192 0x1fda14ec6fb0c05 0xf9c2f4860d0d5a 0x9041f28445086e)) (q (w 0x11c408283cb00d6 0x794012819d0b9e 0x3242628133026a 0x15f400580e501c6) (w 0xdec2a386330a92 0x1b240c680cb05ea 0x3842f080d30702 0x16e40ff85ff068e))) (q (q (w 0x210c00a82b08017 0x7ec0fc87270bd2 0x17fc2dc800b0c12 0x1524299831d03fe) (w 0xbd41bd85470d3e 0x34c1c083470196 0x3240c68109054e 0x1b2414e81ff0bfe)) (q (w 0x7fc2ff80c9068e 0x18141ca818c8017 0x2e0ff85ff0016 0x182200ac2f50a71) (w 0xf342b2406b83ba 0x34e21c83a88193 0x5aa084c4350751 0xcec1918439086e)))) (q (q (q (w 0xea41ae860505ea 0x4a2099c6cf099a 0x14ec2a2837904fe 0xacc16d859d0266) (w 0x181417a81090c16 0x1b3c26683a906ba 0x4a614d82868213 0xe8a099c1850bd1)) (q (w 0x11cc16082f5038e 0x4242ad849d0782 0x18140698603048e 0x182c21b8609079a) (w 0x1b3c26683a9086a 0xf041c0880c831b 0xf340c683e708c2 0x10dc21a86090c16))) (q (q (w 0xea430280d30c06 0x55a069c1090d9e 0x1ec0dc824b023e 0xf74100803102ca) (w 0x1034235847107b6 0x1bcc2b0837f0faa 0x14bc29885450ad2 0xc4a03dc27f079a)) (q (w 0xb5c1b687830f46 0x42436780d30c86 0x1b3c1e383a9099a 0x111c30340d38212) (w 0x182c1fa85f08213 0x1e2c25c411f8c12 0x4220abc0d30bfa 0xffc0ab41658d3a)))))) (q (q (q (q (q (w 0x6e60e185e0831b 0x34a0e1c22d0429 0x7ee21c81090d1a 0x8061dc836b0211) (w 0x47c0fa81f10231 0x13a41538164850f 0x10e41dc810906ce 0x10320b2c1fb01a6)) (q (w 0xeba0fdc3db089a 0x77406a856f0a4e 0x1e741d085e10c06 0xe0436b816501a6) (w 0x180a0eec60b02a6 0xcec3ac429b82ca 0x1e7414ec6050536 0x79c14342a78856))) (q (q (w 0x112c36b848b093e 0x10ec2f48435086e 0x55a143c5ff0212 0xa1a0abc6d70ff2) (w 0xd8414e428782e6 0x182c21b86090dae 0x1e4a16dc109086a 0x34c14e879d03ba)) (q (w 0x182c21b86090dae 0x42421d85e9086a 0x3cc2f841dd8bfe 0x205c2c48465033a) (w 0x125c24d823f0856 0x17fc0ee84730902 0x10dc30486d701a6 0x10ec2f484350c16)))) (q (q (q (w 0x13b20eec2db0212 0xf840aa8053048a 0x1a8c2b0817f030a 0x1c0c2b8856b05e2) (w 0xf34262827f081a 0x182c21b86090536 0xa2c21d85e9086a 0x4940d381930212)) (q (w 0x10ec2f484370c12 0xaa4206429d8212 0x19742b6818507c2 0x11b42c7858b0d46) (w 0x3cc2f88125053a 0x131421d85e90536 0x182c21b8609079a 0xa760c98109086a))) (q (q (w 0x162c2b6827f0819 0x119414e819d08da 0x126c11f842b079a 0x34c2398481092e) (w 0x10dc304829b0dae 0xb6c08484350c16 0x118c22f8156853b 0x63423241578212)) (q (w 0xa9c0c6c1090dae 0x34c0ee829d02ae 0x182c21b86090dae 0x6e20eec109086a) (w 0xe842ff815304fe 0x63411f82190702 0x125c13a84b9096e 0x182c14d86d708ca))))) (q (q (q (q (w 0x42421d85e9086a 0x34c0ee84170ce6 0x55c14384b8831b 0x55e084846301a6) (w 0x131409281a50b0d 0x6e40a185f08373 0x64c2f485ff02a6 0x60a0a1c609079a)) (q (w 0x163c35181b99086 0x13140ce819908da 0x9d60c9810902ca 0x5fc28085690fa9) (w 0x9d407985f1024a 0x131421d85e90536 0x126c24184730326 0x105c0c68157079a))) (q (q (w 0x182436b80d303ba 0x42421a860b086e 0x1e7431a860482ff 0x1bc4145829500a6) (w 0x11b403e819f0aee 0xa6c22584a508d6 0x54430483cd0326 0x46409f85f10bd2)) (q (w 0x50c0bf814f0d9a 0x10d430584730936 0x120c08484370876 0x77420b818d02ae) (w 0x211203ec0d30dae 0x66c03e858f0d46 0x17c436681250232 0x13142f4860902ca)))) (q (q (q (w 0x120c24d81430326 0x55c23980d30dae 0x182c0c681dd082e 0x42421b843b086a) (w 0x210a03ec17f029e 0x2dc302414382ca 0xac408d824703c6 0x1a8c2998143030a)) (q (w 0x664236858f0b16 0x102c03e80f3033a 0x120c24d83cd02fe 0x6340c9815708e6) (w 0x182c2f481dd082e 0x10dc21a843b0c12 0x42436b80d3098a 0xe2c304407d8536))) (q (q (w 0xb0414d8109086e 0x1b5c16f83570c0a 0x3ce03e81090676 0x54c15687d90825) (w 0x10d430583cd04fe 0x55e14d81090bfe 0x15dc0cf863b0be1 0x104c206846d02a2)) (q (w 0xab429785690de6 0x10d430583cd04fe 0x464239849b027e 0x55c115822d096e) (w 0x18241c58605097a 0xba414582a1086e 0x59406984a501e6 0x42422586d70676)))))))) (q (q (q (q (q (q (q (w 0x9c414f82c10536 0x117403e40f380fa 0x1f416f86730212 0x3cc0a1810901a6) (w 0x3ce21d85e880fb 0x34a03ec10900fa 0x17c209fc07d05c2 0xf120a1c5cf0136)) (q (w 0xe041bc41518736 0x14ec20b85450eda 0x9fc393875905ea 0x34c09e86090c0a) (w 0x594301807d0676 0xe6c0e441578c16 0x10d421b815682ff 0x55e03e80d302fe))) (q (q (w 0x55c09f84e901a5 0x1e44156413f80fa 0x8fc1cd83c50582 0x4fc10083b906ce) (w 0xdfc06580d300fa 0x14fc29d85330a8a 0x9fc17a833b064a 0x1f41dc835d0c0a)) (q (w 0x3ec2854157827e 0x111430440fb8956 0xcec0ab809501f6 0x1f41dc835d0c0a) (w 0xf1207dc27f027e 0x36c1bf41578976 0x14bc1218545019e 0x415685e509e2)))) (q (q (q (w 0x16e40a981550596 0x59430682e51086 0x9fc203828b0676 0xbd426280fb0bd2) (w 0x18140ab8099012e 0xe6c1b785cf06ba 0xd9c100823f01a6 0x603e813f0772)) (q (w 0x70204bc13f0c19 0xe6c0b2809702ae 0x34c1008367047e 0x14fc29980fb0bd2) (w 0xbd419d8001064a 0x1f41dc835d0c0a 0x1822000c27f027e 0xb2c1c58097887a))) (q (q (w 0x55c2f485b91086 0x181419d81650882 0xd74069839b0c1a 0x8041dc8367047e) (w 0x4fc14d80010c16 0xe7c1e1400180fa 0x26617a832880fb 0x33e0b284c51089)) (q (w 0xabc30588430179 0x6e206dc1650746 0xf442f4863f029e 0x3ee0b284c50882) (w 0x182c13f83cd03f5 0x1a8c2b4856101f6 0x36c29b852f0a62 0x9bc165849d0966))))) (q (q (q (q (w 0x1dcc30485b90482 0x1a4c1cb825305c6 0x1834084800101a6 0x42400083c30772) (w 0x14ac1e681c6827f 0x141c06d415585ea 0x3ee2dc82cb01f6 0x14ac0aa864b00f5)) (q (w 0x18240b580fb0c16 0xb2c1dc800102ca 0x181417a860d0b72 0x210c2f4407b827e) (w 0x10f4305844509fa 0x16e4165838102ca 0x1ec1e182f50c1a 0x4fc30281090002))) (q (q (w 0x41e1810880f7 0x1a4c25983ec81f7 0xee400080d301f6 0xf5c22b40fb8212) (w 0x17a431f80cf08d6 0x110435186f30af2 0x182c29b852f0d96 0xb2c239815501b6)) (q (w 0x33e20b82f50b72 0x11042bc863f08ad 0x1d2c06d860b0d96 0xf9c13983c10702) (w 0x5ac11f80cf093a 0x1cec07d87c10c12 0x34c17a807b082e 0x4241dc800102ca)))) (q (q (q (w 0x16e4165813f0c0a 0xb8c3db407b8c1a 0x4084807b019f 0x153c1bc407b81a6) (w 0x36e12382f50556 0xaac09281d30a6d 0x2542f881e70bd2 0x19c41f184410482)) (q (w 0x36c30287730e2a 0xb2c1dc84c50606 0x183400080cf0b72 0xe5c349838104f2) (w 0xc06982850212 0x4a401f803d000e 0x25c1ea807b02ca 0xf0c03d8165050a))) (q (q (w 0x15ea01fc1090002 0xf341f183e103ce 0x10dc3048735024a 0x13142f481650c16) (w 0xccc04a83310482 0x175424e407b8002 0x1eda06dc741012f 0x34c36b80fb8d02)) (q (w 0x1ea084c03f0002 0x2dc2f8843b086a 0x181403dc0010666 0xbb401f82f50212) (w 0x19c405b80ea8213 0x79c08f85ad0602 0x10d421d84a30bd2 0x4245844b086e)))))) (q (q (q (q (q (w 0x16c42ff411f8dae 0x23c21d8435023e 0xc3c3138303000e 0x191408f85fe8253) (w 0x1204181808f011a 0x1b5c21a843b096e 0x23e01f812901a6 0x120408fc25b05f9)) (q (w 0x40b280d3096e 0xfc04783f707fa 0xc3c08f41298dae 0x23c1fe83f70252) (w 0x1b5c01f800102ca 0xdfc12584dc811f 0x1584293859107b6 0x1c0c2b5856f08fe))) (q (q (w 0x1e9c2ff83cd081a 0x1824183830f036a 0xffc1fb823f0232 0x34c25283e707fa) (w 0x9fc36b848b007e 0x166438141298c16 0x1b5c000827f079a 0x55e21b8608827f)) (q (w 0x109c3058129027e 0x23c20b842d0856 0x23e084803f01a6 0x157a094c437007d) (w 0x46412381730dc2 0x12dc2bf860508e6 0x424069807b097a 0x182421a860b079a)))) (q (q (q (w 0xfc36b808f0252 0x1814239815482d7 0xb040aac07b096e 0x182c30480d302d6) (w 0x1b5c0478129086a 0x554069416b807e 0x4a421a860b0c12 0x55601f86d7011e)) (q (w 0x55416087b308c9 0x1b5c000816b07fe 0x1fc40644155807e 0x1ec2db860508e6) (w 0x9fc1e681550702 0x42400084350c16 0x1b5c04781290c12 0x36c302407b807e))) (q (q (w 0x15ac2b083db048e 0x1c0c20683e708e6 0x182c13f83cd027e 0x182403d8417084e) (w 0x34c36b808f0252 0x42401f800102ca 0x34c000803f01f6 0x39428640018536)) (q (w 0x1ee17a837a807f 0x23e23686330b4d 0x32622d81af0af1 0xca2009c2f50025) (w 0x8b43f740d38a82 0x4261d682ac81b7 0xbd4094c4e30b55 0x5561208092827f))))) (q (q (q (q (w 0x1fa0b2c5330991 0xfbc1cc416b8e0e 0x15b4264418d85ee 0x66e00082068333) (w 0x1a4a0dac2d10775 0xef20dcc3170cee 0x40d741c1858e 0x1f54234837e835f)) (q (w 0x120c15241c784fe 0x7b42c041c9822e 0x77613f82ac83a7 0xbd41d941fb809e) (w 0x81e39e86088403 0x90e19e83410a51 0x3f2111c2230b41 0x664209425b8d0e))) (q (q (w 0xf3c0b087788333 0x9be117861c82c3 0x30c06382770e41 0x8be11787328187) (w 0x3ba047c3cd011d 0x42c3094271858e 0x18aa139c6190c2e 0x91c04c40ed81da)) (q (w 0xa0c16987c08133 0x1a4c06d876284eb 0x24c1fd83f90232 0x36e1cd80da84ef) (w 0x1aea142c2990cd9 0x400585a70d3e 0x2c2da42878676 0x1e6435d428b8002)))) (q (q (q (w 0xa2c2d385410c66 0x4005860505ea 0x2dc0ec8095033a 0xa660ad817883b3) (w 0x5260a485bf0c5d 0xc9a14dc2cb055d 0x40214ec3450136 0x2214fc74f0e16)) (q (w 0x63e030818f0f5a 0x78a136c32d04d9 0x42c30242a183b2 0x1822152c60b0c12) (w 0x23e000860b011e 0x1da421981170d99 0x77e15081de854f 0x28a150c12b03ea))) (q (q (w 0x1432340a383de 0xaa61cf83c483df 0x6d211ac2350cd1 0x13540e041b589aa) (w 0xa5e26a82968383 0x139a042c0070109 0x400b42ab800a 0x6062658180802f)) (q (w 0x10c2163c00b09ed 0x1c0b042a7854e 0x23e005808e82c3 0x209215ac00b0569) (w 0x404221802104da 0x9b616c805b057e 0x197a16cc4d10c3d 0x2c433542db89aa))))))) (q (q (q (q (q (q (w 0x17602e818e8163 0xbd41c085450449 0x5943bf418f8b56 0xeec1c385ca82cb) (w 0x12da112c31d077a 0x7cc303417782ee 0xb7e3fd860c83e7 0x7ac04f809d0ddd)) (q (w 0x1f4331807285c3 0xfa42964073873e 0x13c0cb863485c7 0x18243e7860e832f) (w 0x12f2172c0010c1a 0x1782174c17302ea 0x63a17ec2e9073e 0xba400082fd03fe))) (q (q (w 0x32c10a85fe831f 0xbd4000800b0a72 0x5cc174838102da 0xf1a0b9c605031e) (w 0x5cc3b9869304d6 0xb920b9c2e9072e 0x18342dc86030596 0xba43c38692831f)) (q (w 0x132429982b083ff 0xba6123880685cb 0x80600080650401 0x184a17ec0890609) (w 0x15b42064301827e 0x4305827f0992 0xfcc06d8838860f 0xa7a0bbc177022e)))) (q (q (q (w 0x8b42aa8113007e 0x1a2c0bb431382e2 0x45c18988030566 0x148a189c0db045a) (w 0x8b406d842902ba 0xacc0b98298862f 0xde11680db006e 0x5cc0c4849b03bd)) (q (w 0xdc119804902f2 0x564108821503b2 0x45c40184b90892 0x5dc1cf822d01b6) (w 0x1ff201bc313062e 0x64202ec12f00ba 0x112402e81db01ee 0xfc10a82110aaa))) (q (q (w 0x44c01b817502e2 0xde1898317045a 0xc0202ec13d04a5 0x84c33a819d08e6) (w 0x184c00a80cb042a 0x36c005869300ba 0x4a207bc381045a 0x2c17a80150ece)) (q (w 0x11cc0008381045a 0x1920acc60502ee 0x431283af0016 0x95413b84fe80cb) (w 0x4d400481d7004a 0x32c0328015007e 0x19d41088555042a 0x8b4089811702b2))))) (q (q (q (q (w 0xc5c01b80f70702 0x5dc34980010626 0x9402e8692804b 0x960bb80db006e) (w 0xe5c349836d0be9 0x4dc21682b302e6 0x8b406d8177004a 0x16e43568650804b)) (q (w 0xe243c040378c1a 0x103202ec54b0bba 0x116a032c28d052a 0x36e13382690cce) (w 0x8d207bc3430bb9 0x7e4172411382a6 0x182c13f800b0002 0xc412584ec826b))) (q (q (w 0x98417c82f10faa 0xf341d782b100ca 0x14cc13f81dd0e4a 0x16d429384c90ada) (w 0x19611380fc8063 0x1b6a09bc3e91099 0xc920acc60d0d5a 0x140e241718a82)) (q (w 0x5d600082c682e7 0x181c2dc85530c19 0x626030875c82ef 0x1cc07a80450981) (w 0xe7c1e280910976 0x119424c87ba808b 0xb142944073885a 0xd342a585dd0706)))) (q (q (q (w 0x2462da867f0cc2 0x3d61238343064d 0x166a0c8c1f703c1 0x20442e741c58d92) (w 0x35606a85e083b7 0x11c20eec6ad0cdd 0x135c29081a305e6 0x10942bb85730aea)) (q (w 0x440b4814108a2 0x61c32c8263005e 0x197427b86a30ede 0xa442d586f30992) (w 0x186a008c3cd0332 0x2dc3bd41a38016 0x7e607f80fd0076 0x1514108c0010b55))) (q (q (w 0xe143584213875e 0x90437f42158706 0x13a441e883a844f 0x65e1658196846b) (w 0x322129c0010b69 0x81c30640c98002 0x9563aa82ac840f 0x13e272804f1029)) (q (w 0x123a131c0010779 0x424842678002 0x9de000845884d3 0x12c213fc00108a5) (w 0x422a428d8002 0xa6600083ba852b 0x12ba158c001076d 0x42a542c78002)))))) (q (q (q (q (q (w 0x74600081d085cb 0x169a178c00109ed 0x426442f38002 0xc0600083b085f3) (w 0x16ea189c0010b5d 0x42ee43178002 0xc8e00085e2863b 0x1fda192c0010bd5)) (q (w 0x42f743278002 0xcb600086408653 0x43a198c0010ca5 0x432a410f8002) (w 0xd0600086588667 0x8121a3c001074d 0x42d242058002 0xd5e00085b2869b))) (q (q (w 0x9a1b0c0010b45 0x415a40278002 0x560008014856b 0x8920ccc0010331) (w 0x409442258002 0x59600081648253 0xb8a02ec00100b9 0x428242e38002)) (q (w 0x74e00081d286cf 0xc206dc00101b5 0x409f40318002 0x2460008090827f) (w 0x4207bc00101ed 0x18fc09940018002 0x21c04180c68023 0x20e2e381b303ae)))) (q (q (q (w 0xeba063c68305e5 0xe1c19441339096 0x2c1c782128367 0x84e1e9800883af) (w 0x103a063c0c703a9 0x23a1b5c2f9079a 0x1d321b6c5f1034a 0x21342f8437b829a)) (q (w 0xd9a1bfc6090c16 0x4ec12d4383834a 0x8fc151807e8277 0x1c2434f82f2847f) (w 0x8f418d80c28547 0x20d416987ea8187 0x180c421813485a7 0xac616682b08637))) (q (q (w 0xdea166c34305b1 0x834303437b8dca 0xd7c3b5420d8b9e 0x18fc3898008870b) (w 0x24c304438982f6 0xf9c008829b07b2 0x94c06486a30a6a 0x112c356800b05e2)) (q (w 0x12c2dc82cb0bd2 0x15c404801b003a 0x102c21740938d86 0x60c13b82ad082e) (w 0x94c35185790a6a 0x1ab400582f1035e 0x16e416585e90896 0x2401e803b00aa))))) (q (q (q (q (w 0x12c36188090126 0x24e3728008807b 0x94a13bc09b0545 0x1c6c30840d381a6) (w 0x1ee1c7807a84a7 0x5ca156c41906d5 0xcbc17e40b98172 0x94e12985fe82e7)) (q (w 0x1c4217ec4c30781 0xf1a141c283061a 0xbf2186c0890d36 0xc3414180890656) (w 0x155c3cf42838506 0x93c14442fd8db6 0x93e21f8771047a 0x2c19487f30379))) (q (q (w 0xa0c374860700be 0x10e421f872d060a 0xc0c187823d0622 0x1af415f41bd8112) (w 0x93c0b981bd0582 0x5ce0448305016a 0xbfa0dec0890011 0xcbc010825d0476)) (q (w 0x640de40218112 0x93c01082bf00be 0x2a410640218886 0x2d428c81730506) (w 0x8415b80ff060a 0xb4417e40218112 0xbc402786f880bf 0x86c417404f8682)))) (q (q (q (w 0x344066832d09ae 0x4740918383034a 0x34612a82ae8113 0x45c0f8801f03bd) (w 0x1c8c0108256803f 0x7c15081188043 0x47625983c0803f 0x1e6a0b9c3450d75)) (q (w 0x4a40e882a308e6 0x2c24a8198837b 0x19243a64199880e 0x804302423b8f4a) (w 0x8f6387813c8403 0x146029805109ad 0x14e0db81bb027d 0x17a20dbc1f50b05))) (q (q (w 0x2c0d741bb87e2 0xb241a28262835f 0x956005831c849f 0x95e08c88010bcd) (w 0x8420e8c00b03a1 0x64c03b42118016 0x2c17240778582 0x5600580148327)) (q (w 0xaea131c00b0545 0x2c0c2415182a2 0x60e0058182830b 0x73a0c3c00b030d) (w 0x2c0ea41cf8016 0xa0e00582f283ab 0xc4a144c00b05f1 0x2a18016))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2515288694123937369229563317796902),(5,63),(7,123624987840968476690931730),(8,91280319496422626523660302),(9,103375185313602399407554632),(10,6174728218),(11,1117019163707097185),(15,1121499123834781831),(16,127008090284239),(18,1139534413333717165),(19,9150666050926625734753),(24,3948067153118300192782),(27,111230030490288337657126959),(30,9799065713),(31,1139513522344231051),(34,76473413581746696365514897),(39,569514684466248475120794722346),(40,1751943688910684175),(41,47832917057589),(46,62265435742876078438858784),(47,37783101309056309732311057),(50,86321730240646),(53,1630431723405295658),(57,626472924402940925382088851629),(59,653098920910135345),(61,1558314196385636378),(62,139103322177693),(63,8117522241875204046988),(64,1974378),(65,626472923480504639755627323545),(66,76473192009125538680750227),(68,3947868974391583105053),(71,128658296438834),(72,15052980056745719365657),(73,118208037208198),(75,75264635318065312367788238),(76,1540287703248658454),(81,100617461899411),(85,116010826260627),(88,8486470661088258408595),(92,968376186748395655),(93,7896026203352466604166),(94,1925166),(97,995412627986522262),(98,8486470661086043586694),(99,279253416822489110),(100,508963937866727472),(103,139103322177681),(104,100948516049636716015927310),(105,391858252256100374),(106,10469466139),(109,279801350429790208583092281358),(110,85221950218374),(117,8486326530506415587471),(118,1053968771675086944),(119,4612194984014522073136),(121,1974318),(122,103367622153040725921095702),(123,4464548962835691454496),(124,84672462856327),(125,139104395993304),(131,76171514195260714602135752),(132,100953940049993599566864398),(133,1666390692912095282),(135,111234457600773039487164461),(136,222104838832168),(137,91277847448039477437923375),(142,9335156013512968044752),(143,8486475167988299972808),(144,13208413748962376736809),(148,63777177845810),(151,828762948495360138),(153,12765849519379261808666),(154,1053968771003834382),(155,108203325476540737525309487),(157,86321931567238),(158,123709622509772),(159,63777513390130),(161,100065759387671),(162,100954161410852665025503246),(163,1080992019110232231),(164,1080987069696835665),(166,14429593735),(168,139103322169552),(170,127558852329543),(171,1974374),(172,111230030490288337657135151),(176,1058448728984338571),(178,34155954825249060804501518),(181,4868323061667661309640852731199628),(183,113809789468807),(184,1932092624492707862),(185,12618536770069743214614),(186,432),(187,12987588814957059964960),(190,8486470661088258179206),(191,1139547061341659341),(192,4612231001814813843478),(193,1360113478899417102),(194,1360113478899384334),(195,1360112928808026126),(196,12282355847),(198,132506251927705),(199,111230326070596812242288688),(200,1121496924475826326),(201,53332488683552),(203,34155954825249060334985233),(204,126451018448938),(205,463901001410535438),(209,544999334170386520),(212,14430101639),(214,968375087236817043),(215,413),(217,563003285104476192),(218,12987016787981905428497),(219,1121498574078992553),(220,139103321661585),(221,14429937710),(222,75258842373808749583679510),(223,103916131229846),(224,12987016787981637378080),(225,1139513521673158810),(226,118210050842758),(227,109420552303951541581463578),(228,9335174029561348718773),(230,37783396502006285545832488),(231,1396146674501828646),(232,30790016974870),(233,4464634531777159290905),(234,1396146124410372118),(235,563008782595235866),(236,136901480046743),(237,12282183704),(238,91282754466637057448337422),(239,136901547188390),(247,8486470650642897944723),(249,123155772473377),(252,968376734557814923),(253,12322906970383876218897),(255,9335065929974877135021),(256,1053959974373802010),(257,94909975052706117683920943),(258,32989308706842),(259,13208949747138566045766),(260,1414162721943142426),(262,123155772538913),(264,416),(265,118210050474118),(266,213311766110280),(273,4612231004563995844637),(274,106394769969700992501547040),(275,936862531476611143),(279,139100771729565),(280,11745337483),(281,11745280145),(282,139104932864145),(283,222656742391880),(285,12282208401),(286,1013430877001801873),(287,66498742439654141279289496),(289,1837521980254511180),(295,106389051186294267465375761),(296,1135044010866049236),(297,138550948626493),(298,53332220182560),(299,9334894775044209459368),(301,10537320582),(305,5906292758),(306,132506252443793),(307,1693419988130267224),(308,1693419988130267192),(310,123708951314577),(311,139100771664029),(312,37783101309056311812931632),(313,111834272426525270594928690),(314,76473745650164372164190415),(315,396364600125612057),(317,3099408829990284967942),(319,1657386792527921232),(320,1121520016703504534),(321,420),(322,129206643695786),(323,14564376598),(324,424),(325,428),(326,1711436585126035516),(327,1504253408134668358),(330,1657386792527921200),(331,15200626076826045120544),(332,1585320401323032608),(333,12322933991431280402446),(334,12618009843414642122777),(335,113811735593098),(336,56630755123279),(338,1666460520424325170),(339,8855504637148823773366),(340,139103322112157),(341,126456119541907),(342,4612194984016065577002),(343,1504246261309030414),(344,12987016787981905887309),(345,136904298930380),(346,8855085730906832756774),(348,12349530259),(349,123709488234700),(350,100616455241875),(355,1711436585662906428),(358,36574175471427284665614392),(361,136904298848413),(362,136351656902713),(364,4464621029226359275576),(365,4169401058206027333664),(367,131955220553809),(368,299607785746815195682787483658),(369,299615645461887276137289482254),(372,108203325476540737525571663),(375,3210107309380807507974),(379,132506252288153),(381,1121496924475957398),(384,14021083914122044071965),(387,1053901693009911870),(394,1135044010865787060),(395,3383355),(396,1121528812863414441),(397,8634112172071935148079),(401,481941789675601958),(402,63778251751486),(403,13577312602188029493265),(406,481918149437308975),(408,436893148279734301),(409,481941789944037418),(416,279249568330498086),(419,3948067150369521066031),(422,4169432578454475628561),(424,972895731307700371),(427,871585959134056320822714048544),(432,544992735422562360),(435,481917599077490714),(437,486447590540820522),(438,1053968768856653883),(440,1117016417008984216),(441,614085967264501865862003212471),(444,190221686292554),(445,14429692049),(446,1139544860908814445),(447,13208922725544895512623),(449,481917599413035034),(450,123709488251033),(452,5645361287974604906543),(456,1837537373954220104),(466,138553566240924),(469,12987016787981905813536),(473,1558374127755739162),(479,1134960438317400096),(488,129758144315562),(489,14429937811),(495,11745304711),(503,123709890822301),(513,8855486620552029077654),(514,12282388627),(516,8486326530506415587462),(522,8154429270512010625174),(527,13577366650333038387277),(528,123617277286611945135743031),(529,61147003124512628533347499552801423432),(551,123155504037921),(567,1139534415615697111),(578,297137346941367964621597106216),(579,76473708756678421285077164),(580,1711436585998180381),(585,12550643854),(586,15705358435),(605,123709286916241),(607,16980074653),(611,136904298659993),(615,12987070831177098764368),(617,4464548965584940433470),(619,213856219643910),(620,1666400589724663858),(621,213308745809960),(622,222655064268806),(623,224851335921670),(624,224853617901608),(626,8486322008206566809616),(628,139104932864208),(629,3547451),(630,3099395317538511470598),(631,3514641),(634,3318049),(636,3187015),(637,123709488234649),(639,136351858401432),(641,118209782104209),(644,10335953035),(647,8633913996085943459883),(648,118210788769938),(649,4464548965584470523936),(650,3547447),(651,3416379),(653,13208332681418425950255),(658,111227595520068409375907920),(659,3514715),(665,3481935),(666,3514703),(670,11437526291494759424041),(672,3514711),(681,12987016787981636993041),(684,1414199006430904349),(686,102261762416683),(688,3449191),(689,1761415),(692,3416427),(694,3481963),(702,3481969),(710,14020088512500718198876),(715,8486511180284925698087),(717,14429905050),(724,100949475365906288218857546),(728,8633918497494601515146),(738,138555176919241),(745,1117015867252736089),(746,8597218685024632193230),(788,233104854622267),(793,3449203),(798,13892821131),(802,1053958323832209555),(804,12282110087),(806,119311441690777),(807,13577312604388730871887),(811,113809789468811),(813,3099395317540793450536),(814,3481959),(817,15101296841),(823,11142315338119512449038),(824,118209782169742),(829,14429667481),(830,14429659278),(831,3514721),(832,132506252411081),(834,842269349062525062),(839,139104932864207),(840,139103322103961),(842,3481903),(843,1695790),(849,3547439),(851,13355929156955920621615),(853,3416445),(854,131951059410991),(855,13893066891),(856,213310893555784),(857,10335903790),(858,1892398),(859,10537345171),(860,12550611091),(861,188030850367510),(868,12550627462),(874,1013426477813694576),(876,13208413754460270542886),(878,972895731307430035),(882,14429692051),(884,14429642890),(885,12282282131),(888,32340684347767820887670790),(890,91277847263391892178780174),(891,950361788238839958),(899,1080981022584717456),(905,10268844167),(906,8486470663288824971398),(908,188022394642502),(910,113809789468817),(911,14430118089),(919,127005942538378),(920,118761685926023),(923,1121520017039089872),(924,100949475365906288218857486),(926,13208413754460270772294),(930,127006076756103),(931,26297235985448724523532298),(932,13577731441903123890273),(934,86321461862534),(935,12282159242),(937,26297235985448174767718406),(939,1396148323836420134),(943,188431),(944,6899906535768877908119),(946,118761685434451),(949,118761685926041),(950,1139547061006074073),(954,118207567044679),(955,76473192009122789901680778),(957,842273197286178962),(959,100949475365900790123339790),(961,132506252443863),(964,203426094538802),(967,114912791191690),(970,837770147146154130),(971,100615649910926),(976,98416425255046),(978,12282208403),(980,13893034119),(984,1121523865061089449),(990,13892796561),(993,9187564044322335940742),(994,76473745636648624875774153),(995,842273747645841542),(997,12618581870388051640342),(1000,12282183827),(1003,1013431426757615773),(1005,12282175630),(1006,69520097640890996886749318),(1007,1666395639640449079),(1011,69520097640890996886749327),(1014,1228815),(1017,10537255051),(1028,11745247375),(1029,1540297598852866070),(1032,12282183833),(1033,136904298914000),(1034,8486430115490425069607),(1039,11745312913),(1041,10537279627),(1043,136904298438801),(1046,136905372737756),(1055,1121528813467705501),(1057,113259361722383),(1060,13355924648407215857711),(1061,10469777501),(1063,1630361895893065770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521448,get4 s2521448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc92151c00b0645 0x2c28942b78016 0x3be00580ee85cb 0xd02178c00b0665) (w 0x2c16c42f38016 0xbe6005834c85b3 0xb6a17ec00b06c1 0x2c1df42db8016)) (q (w 0xc0e00584d285ff 0x592094c00b0251 0x2c02e41658016 0xc16005830680bb) (w 0xc20e9c00b03a5 0x2c09f40318016 0x2460058090827f 0x9c2064c00b0191))) (q (q (w 0x2c00042718016 0x4600580108003 0x13a07bc00b01ed 0x2c166404f8016) (w 0xab600582ac859b 0x34a111c00b0445 0x2c0d940d38016 0xc1e005836a8367)) (q (w 0x31a186c00b0de9 0x2c13b40c78016 0x6f600581bc84ef 0x14a100c00b0401) (w 0x20fc416400b8016 0x9d616b827480a7 0x8162ff82050be1 0x1b6216bc6a302e9)))) (q (q (q (w 0x90a16cc2d90eea 0x27418f800f051e 0xa2c2338170801f 0x7b404d81d303a2) (w 0x5c62ae860a813b 0xc1a032c3df00c9 0xcf413d41d18002 0x7b628a817483a7)) (q (w 0x82213dc3d708d9 0x7b43ab41c7838e 0x826284800883db 0x8f6067846f0479) (w 0x1fe1aa87d700fd 0x31a147c71f07dd 0x4940f640c78b2e 0x16e408285e083db))) (q (q (w 0xabc04082de820b 0xa2c29a83390482 0x23406580a90706 0x612040c5e901ce) (w 0x14d435182af00ee 0x464023828b02ea 0x46c09680c10482 0x1bac15c82ab06e6)) (q (w 0x17fc04085f10146 0x12c05482330bd2 0x19341ac83650c06 0x23402d876b06c6) (w 0x40410681f301ce 0x3f4303820d0152 0x402023c20d0152 0x7cc054804700aa))))) (q (q (q (q (w 0x1de1bd8047841a 0xa2040c56304b5 0xa603880750296 0x202038c5630125) (w 0x11c03b844f0152 0x4f414783c2808f 0x2a420a838480eb 0x20608285ce80ef)) (q (w 0x4f41e1807500ee 0x37c021807e80eb 0x1b941e4800906be 0x202021c563073a) (w 0xaea03bc3c706be 0x5aa021c0770086 0x1d203bc67b0f06 0x1fcc01a8077073a))) (q (q (w 0x10c03880df0c7a 0x39c0468384806b 0x2a433e80fd0072 0xd602380350102) (w 0x178430782230c21 0xe043eb80438bfe 0xf1c1ae8151078a 0x2405786dc80e3)) (q (w 0xb7409e85630976 0x1c601a804700e2 0x94c2ff80d50409 0x33c00385031046) (w 0xd403882dd027a 0x1040144075808e 0x13ec1e3835b027a 0x1c403a80550ac6)))) (q (q (q (w 0x12ea014c047006a 0xf430640358186 0x158c10980288083 0x11c07281f8808f) (w 0x136a014c02907a6 0x964288404780a2 0xb6c3ba82ae80a3 0xa4303860305be)) (q (w 0xa32038c28b0a6a 0xa5408883b502ce 0x107c0e6823704fe 0x129c13f407588f6) (w 0x99c03a82cf0606 0x15e42ca81eb03d2 0x8440d782fd0d56 0xb1c31c40758686))) (q (q (w 0x8641c08473096a 0x17cc15085f880ef 0x4c27c821480ff 0x9542a0871904c2) (w 0x1fa009c28b0326 0xb3c12a407f84ee 0x1d61f480748127 0x1812051c2710c05)) (q (w 0x30619d83430042 0xa62061c4e10485 0x16e2073c2c30726 0x79c16c41058372) (w 0x31437b80ab0236 0x108a055c0b90e2a 0xb942bc834b069e 0x6b20a5c1af05b6)))))) (q (q (q (q (q (w 0xf9c0aa415183e2 0x614193829b0236 0xf1433182ea82ab 0x24e1a7809282cf) (w 0x1d601480750c09 0x5ae0d0821d0659 0x6160d3819f0de1 0xdf2000c0010a35)) (q (w 0xddc094841108e6 0x8442b4838106ea 0x67e1a182da8253 0xc32000c0010d4d) (w 0x86c10f80cd008e 0x69419683830112 0x25a023c1750d46 0x9ec134408985da))) (q (q (w 0x3360d284750eae 0xfba04ec3490139 0x6863c187d70d02 0x19a030c0610bd1) (w 0x5ec0b1406782f6 0x57e0af85e882c7 0x17a2098c1310bd1 0x62c2f4405980b2)) (q (w 0x6b60bd85248317 0x191209cc17b0271 0x5ec3ee41cd82f6 0x7e60bd840883d7) (w 0x1f9a102c17b0eed 0xf7c2f4421382f6 0x86e40485e8842b 0x1f0a097c12f0bd1)))) (q (q (q (w 0x8cc2f4421d82f6 0x7be0bd81ee843f 0x17a2111c17b0b61 0x5ec0754233903e) (w 0x2c60bd80b081d7 0x17a2042c17b0109 0x5ec00842318462 0x5ee34285e88023)) (q (w 0x17a2032c0650bd1 0x6dc2f441898312 0x2ae05585e8836f 0x181205cc0b90bd1) (w 0xbd40de42378052 0xd9c074832c837b 0x7ee16581fa81d3 0x90e16682370295))) (q (q (w 0x3d439c802f05c1 0x8dc0f481690b52 0x15e429a85410c9e 0xfa40a580c90486) (w 0xb7c30183170516 0x17fc30486070c1a 0x183c21f84a5080e 0x1084066402f886a)) (q (w 0x1454319839104fe 0x24c172857d0b2a 0x18a40d781750506 0x183416f861107d2) (w 0xbc2ff86090c0e 0x1d43084093887e 0xbc30486070c1a 0xbe21a860f0126))))) (q (q (q (q (w 0x180a03ac6b703e5 0xb5434881b9056a 0x183409283e903da 0x17fc21a81cb0c12) (w 0x22017c0bd005e 0x19610a80650142 0xc8419d83350c09 0x7540d182ed012a)) (q (w 0x14540d2847509b2 0x1b64120863302ea 0x184409282830ac2 0x2f401785ff0c12) (w 0xbc21a860c805f 0x1e242ea402f8c1e 0x1814049c4a30942 0x75419d800f03ce))) (q (q (w 0x49416d83ab039e 0x183430182df034a 0x15442ff86090c0e 0x14d40ba8515035e) (w 0x10fc14186330516 0x752007c02f017a 0x69409287390ebe 0x1824303860d0c06)) (q (w 0x14d40ba85150bfe 0x3c11b80bd0516 0xd74049400f887e 0x65c08281428127) (w 0x7540f380930c0a 0x183430181250eae 0x5d428a81cb0c12 0x17fc0d282830c66)))) (q (q (q (w 0xbc05e800f087e 0x184416f81b28143 0x171408340c98c0e 0x3361ae88130786) (w 0x18442ac82d30bc1 0x16e401a83c681eb 0x50c0cb836f0786 0x3d430180930c0a)) (q (w 0x1d5c0ea81e7012a 0x694304860d024a 0x3c05081cb0bfe 0x18cc0ba84eb0a2a) (w 0x10d401780bd0506 0x181c1a18012801f 0x10f400740138c1e 0x173c1188064801f))) (q (q (w 0xb6c19883530bc2 0x181c30682df0c06 0x67c301402f8c1e 0xd630786070c1a) (w 0x210c2e780a900e1 0xdec0bb80c106a6 0x4a032c60d0c0e 0x752009c34305b6)) (q (w 0x222049c09f0246 0x70423884730676 0x180c24a836d054a 0x1544303802f0c1a) (w 0x1a5c1418633035e 0x17fc0d2800f0396 0xa0c31982a4805f 0x17fc0d280290113))))))) (q (q (q (q (q (q (w 0x25a017c00f005e 0x91432d409786ba 0x183c39e812108f2 0x106c1768309012e) (w 0xa942388473083a 0x182c24a836d060a 0x72c304860d0c06 0xa0c31981a50ac2)) (q (w 0x1a5c2ff802f001e 0x44c22886a6805f 0x1834305849506fe 0x1a8c2ff81cb0c12) (w 0x15a4141856102ea 0xbe017800f0422 0x6f204bc0d50401 0x1ad401740a1812a))) (q (q (w 0x86c03a844e8183 0x1942f0405980b2 0x180c01a80470c0a 0xbc307853d0886) (w 0x5d428a81af0aa2 0x17fc0d2800f0c16 0x28438e40658182 0xcec2dc80210c0a)) (q (w 0x15440948193036a 0x32c305860d035e 0x180c09483aa8043 0xbc30380650042) (w 0x54c30681af0aa2 0x182c19682190706 0x3042ff81a5001e 0x3f405f823e8043)))) (q (q (q (w 0x114383866301e2 0x1784154839f00fa 0x110c29e8603008e 0x32c0ba85150c1e) (w 0x182c19682190706 0xb4c06a4047834a 0x7ec02285b880cb 0x11c032860301aa)) (q (w 0xe0c19682190042 0x14d4017860d0c16 0x69400780c10516 0xb440ac40218bfe) (w 0x30a022c60d0b72 0x28c07381c1032a 0xdec30287bd0c06 0x15e42a88607008a))) (q (q (w 0x5d42758203035e 0xcb411080cb02d6 0x18340108611034a 0x3c2ff860b0706) (w 0xddc2c640658182 0x209c01b860280eb 0x1d4307807d85a6 0xe0c20c841100ca)) (q (w 0x182c308820302a6 0x6bc2cf85790c1a 0x8442b4817509d6 0x17fc0d2800f0182) (w 0x98435840218042 0xc0c15884d708ee 0x4a406b87df0e32 0x6bc2a8834301b2))))) (q (q (q (q (w 0xa0c319828b0a82 0x43c1144065834a 0x1374005851d0ace 0x11c303400b894a) (w 0x864005848b00ca 0xe0c19680e90126 0x183430581a502a6 0x15e401783d50bfe)) (q (w 0x3040ba8515035e 0x2e0108237001e 0x44414e84f50219 0x9f42678141090a) (w 0x180c16f874904e2 0x1a43068419046e 0x154402287bd008a 0xa2c2a081af0af2))) (q (q (w 0xbc03e8606805f 0x88420880750c1e 0x5ac20c82030196 0x54c1c1832d01d2) (w 0x18343058611034a 0x6bc2cf85790bfe 0x8442b4817509d6 0x2c010800f0182)) (q (w 0x1b52010c0f30017 0x112c07d82f706d2 0x494000402f894a 0x182c304849502a6) (w 0xa0c10885690ac2 0xcb425486a68003 0x182c04784950002 0x17fc0d282110ad2)))) (q (q (q (w 0x2c21b800f0042 0x182c02f85b88003 0x7e404581ea8017 0x17c2007c0b70ce2) (w 0xb0411340218002 0xafc16081ac808b 0x81c13c824104da 0x183c24a815305e2)) (q (w 0x17fc306860b0c12 0x15840d78579087e 0x9c30386970506 0x5c40c140478042) (w 0x11c025805b0d5a 0x1a5c0ba86a3087e 0x11c3d48020808f 0x32c0ce8366808f))) (q (q (w 0x2dc338805f83f2 0x17e02f810280cb 0x1a6025805b03b9 0x11e2218439008d) (w 0x25405381730b9d 0x1a4032805f0c0a 0x15043d4860b0c0e 0x1a5c0ba86a30516)) (q (w 0x110c2ff843f0042 0x1d6425801480cb 0xbba032c43900c9 0x49c02680d304be) (w 0x90412e8605012a 0x3c02f82f30cde 0x1a435685b9057e 0x1844351826d04ea)))))) (q (q (q (q (q (w 0xc1c0ba82790522 0x18243d48199055a 0x18342f8860b02e2 0x1a5c02380010bfe) (w 0x110c21c8065087e 0x11e0fb84c6801f 0x2dc3ca81310189 0x1c2026c00f0172)) (q (w 0x8405b800f0fda 0x78c04180c880bf 0x173c0fb80a70322 0xb6c01a833b068a) (w 0x1814010800f0c06 0xd6303860d00be 0x197417480bd0c15 0x180c304860f0512))) (q (q (w 0x183a02fc605001e 0x2dc00786090156 0x196144865d0042 0x17a034c7ed02c9) (w 0x180a032c60d00ca 0x1814038c00f0132 0x150410f8095016e 0x1dc0bc407d8516)) (q (w 0x474151818b0092 0x46c33882390e6e 0x90413580bd03fe 0x1bdc046811f093a) (w 0xa04201833704a2 0x1e940a8811906a2 0xd7402680b7000e 0x6dc00781af0b3e)))) (q (q (q (w 0x16e404a80688093 0x1814007860300e2 0x1504010807d0092 0x182401a80650516) (w 0x62400440498c1a 0x1963d28231009b 0xbe400883d90535 0xa82034c5b91086)) (q (w 0x8f406786050676 0x180c2ff83010c22 0x8ec038c5e1001e 0x149c28b86ab0b72) (w 0xfa4145821105f2 0x183430186090c1e 0x8c3ca4077801e 0x2dc0588511018a))) (q (q (w 0x1dc01a4023801e 0x182203ec0210092 0x145c145852700e2 0x1c641382110d56) (w 0x182203ec07d006a 0x3c306860300d2 0x1a54299807d00d3 0x1ad4024c0490512)) (q (w 0x10f411e820080fb 0x35424480838c22 0x17fc007823b0bc2 0x210c0aa408b8c1e) (w 0x23e356808d8b72 0x12401080350116 0x15f414585350c06 0x84435582890d2a))))) (q (q (q (q (w 0x24e306800f00fa 0x178406a83010105 0x20e2ff800f104e 0x14d40248035011e) (w 0x1a542be828b0a4e 0x84435585170512 0x3c301807d0126 0x9c30340358c1a)) (q (w 0x9e00085f10c92 0x12c02c838905c5 0x1e9440887db01be 0x113c30786090292) (w 0x8dc007860303e6 0x9c00080350be2 0xd4014805e804f 0x403b85f08093))) (q (q (w 0x181a013c049004e 0x243d2804980ea 0x20443ed80cb0072 0xd411b80010be2) (w 0x1663d2874c8073 0x192402c80390419 0xe600080350be2 0xe410886ab0115)) (q (w 0xe600085f1004e 0x14cc007808d0c05 0xa242be80598d2a 0xe401386b50d5a) (w 0xae406e40278c1a 0xe60fb88110fb6 0x192401c823b0419 0x4bc397821280bf)))) (q (q (q (w 0x37c0fb80a70fb6 0x7cc22787a51022 0x17e00085f100be 0x1c601a802700e2) (w 0x149c28b86ab0105 0x1c402f828b0422 0x17c2038c035004e 0x1a2032c00100ca)) (q (w 0xa24299869500e2 0x15e402c406580ca 0x1ad435683170512 0x19403885ff0c1a) (w 0x17c03880470102 0x401a85f1004e 0x3da01ac0f3004f 0x18dc30c85c30592))) (q (q (w 0x17ec287884e808f 0x17e4144856d086a 0x3c01380010be6 0x164324801680b3) (w 0x3b4424862c80cb 0x9c3008615086a 0x1a600782890ada 0xc6a038c435004d)) (q (w 0x194038c071001e 0xd402c802300d2 0x80202cc027086e 0x10c06a823d086a) (w 0xe0400785ff0476 0x401385f104ca 0x8c038400180b2 0x601080350002)))))))) (q (q (q (q (q (q (q (w 0x3f404a880b0b9d 0x1e94302800901be 0x1504013818d0342 0x8400087450516) (w 0x71c305404380b2 0x180c06a843d02e2 0x4021800f0bfe 0xa2c275856d0a4e)) (q (w 0x183c01a81750512 0x10e10981008003 0x181c2e7824f0b71 0x175a02cc00f0c06) (w 0x7aa032c5d10132 0x1e9401380b7086e 0x6bc2a8805880d3 0x1e9400488230c0a))) (q (q (w 0x14c02f803900d2 0xd40108001004e 0x1d1405980428003 0xd401087a50002) (w 0x3c04b85fe8003 0x40118027086a 0x9c21b8021006a 0x2007c1ab0003)) (q (w 0x57400040218456 0x9e07280008047 0x201ac20b0001 0x38c000403981c2) (w 0x14e10b80008087 0x202cc20f0001 0x56c000405f82be 0x1c6116800080d3)))) (q (q (q (w 0x203ac6b90001 0x1b240004077839a 0x206249800080fb 0x2041c2050001) (w 0x7bc000408b87a6 0x23e1118000811b 0x2042c0850001 0x9bc000403f807e)) (q (w 0x25e0b080008127 0x204cc2a70001 0x8bc00040a18ef6 0x9601280008147) (w 0x2055c1c50001 0x5ec00040b1897e 0x2fe0dd80008173 0x2060c6af0001))) (q (q (w 0x7c00040c38f8e 0x3563b08000803f 0x206bc1c30001 0x69c26f400184ae) (w 0x11e023862481b3 0x18605980610205 0x13601380430099 0xa841ed848d056d)) (q (w 0xa241e6865d05ea 0x188431582470c5a 0x1fe1a2807e81bb 0x19206fc1350c05) (w 0x1dfc2dc40e180fe 0x1aa071c6090c06 0x15b405080e5829e 0x39e05e86970512))))) (q (q (q (q (w 0x40c04380e500a5 0x38a072c2890ada 0x39c30680e50096 0x2f414585350466) (w 0x3cc05f86050d2e 0x1a5c065820081c7 0x2f605f80bd01c6 0x180c2f081d70c21)) (q (w 0xd424340bf8c16 0x62c15e400f801e 0x17c3a780b90206 0xd602980bd00c2) (w 0x18401a86b30185 0xd605e804d017a 0xd2026c07b0c21 0x4dc30540358d6a))) (q (q (w 0x17e304860f0be2 0xfac0ea824d0309 0xdfc09282ad0546 0x18630486110c16) (w 0x1ee14486950305 0x51a05cc1d10545 0x7d43d881df0802 0x8601081c8817b)) (q (w 0x87409c81150629 0x5c30340c383be 0x344149837881c7 0x34612487470ea6) (w 0x3fc07e801900cd 0x181c42583aa81cb 0x1834145867f0c06 0x3a6072803481cf)))) (q (q (q (w 0x1ea058c0b101cd 0x1e8408140e79086 0x322076c03500ce 0x45c0b140b18162) (w 0x32604780a10362 0x18b2078c05701fd 0x10408140f3868e 0x110c05840f58166)) (q (w 0x181c42581b481ef 0x28c10485b90c1a 0x8414581b10cfe 0x2a010c0b1087e) (w 0x2404b85090d5a 0x8430686110c0e 0xb4276400b806a 0x1b406d830b001a))) (q (q (w 0xb440da855300de 0x442cb84e5052e 0x1ec277867f0d46 0x1ab41458175035e) (w 0x2bc081804b00b6 0x222006c60d00f2 0xd421f8083033a 0x50c0304021800e)) (q (w 0x18342f88075087e 0xa0c2b081750a2a 0xd400686050042 0x2e00580f70162) (w 0x2c4005806301fd 0xe406580488017 0x2c03e81a90c0a 0x110c046400b8162)))))) (q (q (q (q (q (w 0xd405b86570012 0x1aea010c7a9001b 0x150404a80bd0676 0x241458657007e) (w 0xd421f8443010a 0x2c400580210f52 0xbfc1a281da805b 0xb401086050c0e)) (q (w 0x1ea403e800b0162 0x3fa005c0b10016 0x181a010c60d007a 0x173c11b802902e6) (w 0xa2c2a0802100ea 0x2c010c0fd012a 0x834389807c805b 0xb401ec03903e6))) (q (q (w 0x110c02f400b8016 0xa0c2b0843f005b 0x1834058800b006a 0x18141ea80128093) (w 0x183407186070c1e 0x2e024800b0156 0x124005800501e9 0x243d480b08017)) (q (w 0x12400580270086 0x2c01e80208017 0x92c06c80908017 0x49428d85cf03aa) (w 0x14542b08609092a 0x17c430181750506 0x31404a80a90c0e 0x240158097086e)))) (q (q (q (w 0xc6a009c00b006a 0x25c2848021886e 0x2c01a80130012 0xe1c0e983788027) (w 0x27c16282a105ea 0x17342e885d70bbe 0x150403f80e1044a 0xae145867f0a4e)) (q (w 0x17342eb83470bb1 0x17dc04d80c68093 0x18cc139804900fe 0x18aa024c6050506) (w 0xac30a85f701e6 0x10dc024819d0106 0x1d40458605086a 0xd4009800700f2))) (q (q (w 0x25c00440138016 0x12621b800a8057 0x32402fc4350015 0x4c0028003006a) (w 0x189405c86228027 0x25406a8263029e 0x17431040618236 0xec0ce8093027e)) (q (w 0x18408182fb00aa 0xcec0ef849f08e6 0x12941ff831903ea 0x18c202ac437007e) (w 0x5c30a805d81ba 0x214004817d00aa 0x1ca00bc437006a 0x77c03880d702da))))) (q (q (q (q (w 0x42c2de4055803e 0x9cc02382c90b82 0x15402e82830c66 0x18cc13981090582) (w 0x144414582830a6a 0x674025801d0036 0x2cc07c808f0206 0x21421b80170006)) (q (w 0x6fc02c4017806a 0x11e2cd80128037 0x1d3c08c806900a5 0x674152405583b2) (w 0xa0c319805503f2 0x10dc06181f103ea 0x4c02f8017006a 0xd5a02ac0470016))) (q (q (w 0x174c00487cb0a12 0x150404a80a7015a 0x15407e828b0cfe 0x4c02f8017008e) (w 0x10dc06f40178016 0x40c025801d0a22 0x17c00b80050166 0x2c21c800b0026)) (q (w 0x2d402180508027 0x180c099860a802f 0x17c14585270c0e 0x10e400980390196) (w 0xec050400b8016 0x17c02480de8027 0x2c01480ff0096 0x113a00ec00b007a)))) (q (q (q (w 0x6402d81f30276 0xf406080fd01fe 0xaa005c00b003a 0x3c407240198116) (w 0x4c064401d8006 0xa62cd80188027 0x25401dc287019d 0x178201ec00b01fa)) (q (w 0x342023c611071e 0x541bc80d30066 0x19440a833f05ea 0x61c023843d04c6) (w 0x14d42a085270d46 0x181403c828b02ea 0x14c0a7803d012a 0x3f407f87a10096))) (q (q (w 0x25c0158029006a 0x13c21a86ac8067 0x53c01a843d007b 0x25c01980ed00a6) (w 0x14243a780fc8067 0x16e44218144808f 0x14d4024c6030c0a 0xd421a843d0516)) (q (w 0xa601980470052 0xce2e7809d0c1d 0x18142f88067104e 0x20401a80970032) (w 0x10200cc0290016 0x643d28047886a 0x6621f80290102 0x18440a181810c1d))))))) (q (q (q (q (q (w 0x1aa014c2d50b9e 0x15a407386ad086e 0x8f4050814f0422 0x13e00580350032) (w 0x182c30180370c21 0xe3c0188156806f 0x178430888430c16 0x6bc2bc80370c06)) (q (w 0x13c01a80190412 0x2040d080408063 0xc605d800b0062 0x1c07e8087011d) (w 0xc600c8031006a 0x16e430581fb0c19 0x8414585350c06 0x2ac0048509006a))) (q (q (w 0xc43e880190062 0x8406080088043 0xde016860c8063 0x1832027c0770501) (w 0x1584027802d0872 0x6401a80af0506 0xb6018800b0042 0x18142f881430379)) (q (w 0x13c0ce808e809f 0x640188007006a 0xcc2f8404f805a 0xb4302804f0067) (w 0x46c0a782f2805b 0x7640ef86ad00a6 0xfc32b81f50872 0x1ef401a80850012)))) (q (q (q (w 0x34c0228378807f 0xe3c07780950a4e 0x183432b828b05ea 0x1814020860b0bc2) (w 0x10e4356829f0c22 0xb5c00840458f7a 0x3ac08d84370c1a 0x1e5c05682bd0096)) (q (w 0xd401f8045080a 0x4600582d30f7a 0x13fc0fe81630035 0xaf40f080eb025a) (w 0x1c2028797015a 0xb400680110062 0x1e01a80190042 0x1c078800301d1))) (q (q (w 0xc01a80c9087e 0x72001c007000a 0x1c00180b302de 0xac0094003806a) (w 0x3fc03a80fd014a 0xe00180351022 0xb9c083400580fa 0x98c19d83c70786)) (q (w 0x5340808605012a 0x8d41d2800500ae 0x2c0018039087a 0x2540a6803a800f) (w 0xa400580570202 0x14324814d0c0a 0x1f140b34007800e 0xa141e882b305d6))))) (q (q (q (q (w 0x2c274878f086a 0xf2006c003004e 0x340a78023003e 0x122006c43d006a) (w 0xa2c29a8435019a 0x3401a800b087a 0x402006c007000a 0x5c3044011808e)) (q (w 0xcc421819b0c0a 0x63a009c6ad0be2 0x10d435681af0af2 0x340038035087a) (w 0x3602685e0800f 0x5e01c80cb017d 0x1cc200cc6490011 0xecc176820106ba))) (q (q (w 0x2c14585270012 0x1c02180270196 0x2643b640098006 0x181400a838104ca) (w 0x8f4067801906e2 0xc02180270196 0x5c0058009000e 0x1d9200ac0070006)) (q (w 0x8041d986e9027a 0xc01380cb0016 0x1f4009817f0033 0xd4003828b0a4e) (w 0x2c00180150012 0x9400781e48027 0xa2c2938018801f 0x4095800f02fe)))) (q (q (q (w 0x940b180050166 0x1c013800b0026 0x5c0018009006a 0x1812000c003000e) (w 0x2940084007801a 0x40018043000a 0x40401780408013 0xc0218005014a)) (q (w 0x2400b80010016 0x1a3c00540018006 0x10fc00040098002 0xa0c2b080368017) (w 0x240058001006a 0x2e21c80008013 0x2c00487a90009 0x6a400340058002))) (q (w 0x32c03e828b0a4e 0x1400080030072 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521448 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1464,Z2693,Z4056⟩,⟨(R u65 Z437 65),(R u45 Z1867 45),Z3003,(R u65 Z437 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2114 u97 97) u121 121),Z3538,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1152 u55 55),Z2329,Z3831,(R Z1152 u55 55)⟩⟩,⟨⟨(R u65 Z129 65),Z1509,Z2768,Z4115⟩,⟨(R u79 Z539 79),(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),(R u79 Z539 79)⟩,⟨Z926,Z2185,Z3620,Z926⟩,⟨(R u57 Z1242 57),Z2375,Z3874,(R u57 Z1242 57)⟩⟩,⟨⟨Z277,Z1746,(R u127 (R u119 Z2847 119) 127),Z277⟩,⟨Z611,Z2011,(R Z3229 u128 128),Z611⟩,⟨(R u18 Z983 18),Z2228,Z3722,(R u18 Z983 18)⟩,⟨(R u82 Z1323 82),(R (R Z2482 u111 111) u128 128),Z3912,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1800 34),(R u119 Z2891 119),(R u79 Z343 79)⟩,⟨(R u79 Z647 79),Z2054,Z3328,(R u79 Z647 79)⟩,⟨Z1069,Z2257,Z3787,Z1069⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R (R Z3946 u32 32) u96 96),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1473 u61 61),Z2707,(R (R Z4073 u32 32) u96 96)⟩,⟨(R u65 Z447 65),(R (R Z1903 u97 97) u109 109),(R (R Z3016 u114 114) u121 121),(R u65 Z447 65)⟩,⟨Z792,(R u34 Z2125 34),Z3543,Z792⟩,⟨(R u119 Z1162 119),(R u45 Z2333 45),Z3837,(R u119 Z1162 119)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1526 u32 32),Z2788,Z4123⟩,⟨(R u79 Z545 79),Z1971,Z3195,(R u79 Z545 79)⟩,⟨Z948,(R Z2196 u59 59),Z3641,Z948⟩,⟨(R Z1256 u17 17),(R u63 Z2388 63),Z3882,(R Z1256 u17 17)⟩⟩,⟨⟨(R Z295 u66 66),Z1764,(R u119 Z2855 119),(R Z295 u66 66)⟩,⟨(R Z616 u80 80),Z2020,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z616 u80 80)⟩,⟨(R u82 Z1007 82),Z2233,Z3738,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R (R Z2487 u80 80) u128 128),Z3917,(R u82 Z1332 82)⟩⟩,⟨⟨Z353,(R u34 Z1814 34),(R u57 Z2932 57),Z353⟩,⟨Z674,Z2059,Z3337,Z674⟩,⟨(R u18 Z1089 18),Z2262,Z3803,(R u18 Z1089 18)⟩,⟨Z1398,Z2652,(R (R Z4019 u32 32) u96 96),Z1398⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R (R Z4078 u32 32) u96 96)⟩,⟨(R Z509 u66 66),(R u34 Z1911 34),(R Z3093 u59 59),(R Z509 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2151 98),Z3575,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),Z2341,Z3848,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),(R u63 Z1566 63),(R Z2800 u114 114),Z4139⟩,⟨Z554,(R Z1984 u55 55),(R Z3201 u61 61),Z554⟩,⟨Z961,(R (R Z2217 u111 111) u123 123),Z3683,Z961⟩,⟨(R (R Z1285 u81 81) u121 121),(R u63 Z2399 63),Z3886,(R (R Z1285 u81 81) u121 121)⟩⟩,⟨⟨Z316,Z1777,Z2872,Z316⟩,⟨Z626,Z2031,(R u63 Z3269 63),Z626⟩,⟨Z1027,Z2241,Z3758,Z1027⟩,⟨(R Z1364 u59 59),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3928,(R Z1364 u59 59)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1836 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z401 u80 80)⟩,⟨(R Z720 u80 80),(R u57 (R u45 Z2070 45) 57),Z3445,(R Z720 u80 80)⟩,⟨(R u82 Z1109 82),Z2273,Z3809,(R u82 Z1109 82)⟩,⟨Z1424,Z2665,(R (R Z4035 u32 32) u96 96),Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1500,Z2755,Z4109⟩,⟨Z521,(R u98 Z1932 98),Z3112,Z521⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),Z3595,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1224,Z2368,Z3860,Z1224⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),(R u127 (R u119 Z2840 119) 127),Z4161⟩,⟨Z558,(R u119 Z1996 119),(R (R Z3225 u125 125) u128 128),Z558⟩,⟨(R Z966 u81 81),(R (R Z2222 u111 111) u123 123),Z3716,(R Z966 u81 81)⟩,⟨(R u18 Z1297 18),Z2458,(R (R Z3903 u32 32) u96 96),(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z334 79),Z1792,(R Z2883 u55 55),(R u79 Z334 79)⟩,⟨(R u45 Z638 45),Z2046,Z3318,(R u45 Z638 45)⟩,⟨Z1051,Z2253,Z3763,Z1051⟩,⟨Z1370,Z2604,Z3935,Z1370⟩⟩,⟨⟨Z406,Z1852,(R u57 Z2969 57),Z406⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u57 (R u45 Z2083 45) 57),Z3495,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1126,(R (R u45 Z2297 45) u61 61),Z3826,Z1126⟩,⟨Z1436,Z2681,Z4044,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1469 u61 61),(R Z2696 u114 114),(R (R Z4067 u32 32) u96 96)⟩,⟨(R u65 Z440 65),Z1882,Z3004,(R u65 Z440 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3539,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1153 u55 55),(R u45 Z2330 45),Z3832,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1510,(R Z2778 u50 50),Z4118⟩,⟨Z541,(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),Z541⟩,⟨Z934,(R Z2191 u59 59),Z3632,Z934⟩,⟨(R u57 Z1245 57),(R Z2377 u109 109),Z3875,(R u57 Z1245 57)⟩⟩,⟨⟨Z282,Z1751,(R u127 (R u119 Z2849 119) 127),Z282⟩,⟨(R Z612 u80 80),Z2013,(R u63 Z3235 63),(R Z612 u80 80)⟩,⟨(R u82 Z997 82),Z2229,Z3733,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3913,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1802 34),(R u119 Z2892 119),(R u79 Z344 79)⟩,⟨(R u79 Z656 79),Z2055,Z3331,(R u79 Z656 79)⟩,⟨(R Z1072 u81 81),Z2258,Z3789,(R Z1072 u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u119 Z2639 119),Z3949,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1479,Z2710,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u65 Z449 65),Z1905,Z3071,(R u65 Z449 65)⟩,⟨Z795,(R u34 Z2128 34),Z3553,Z795⟩,⟨Z1167,(R u45 Z2336 45),Z3839,Z1167⟩⟩,⟨⟨Z194,Z1533,Z2793,Z4135⟩,⟨Z548,(R Z1979 u55 55),(R Z3198 u61 61),Z548⟩,⟨Z951,Z2200,Z3642,Z951⟩,⟨Z1262,(R u63 Z2390 63),Z3883,Z1262⟩⟩,⟨⟨Z300,Z1765,Z2859,Z300⟩,⟨Z618,Z2021,(R u63 Z3265 63),Z618⟩,⟨(R u82 Z1008 82),Z2235,Z3739,(R u82 Z1008 82)⟩,⟨Z1341,Z2488,Z3918,Z1341⟩⟩,⟨⟨Z357,(R u98 Z1826 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z357⟩,⟨Z693,Z2060,Z3339,Z693⟩,⟨(R u18 Z1094 18),Z2266,Z3805,(R u18 Z1094 18)⟩,⟨Z1403,Z2654,Z4022,Z1403⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4103⟩,⟨(R Z510 u66 66),(R u34 Z1916 34),(R Z3094 u59 59),(R Z510 u66 66)⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3577,(R u82 Z906 82)⟩,⟨Z1182,Z2343,Z3854,Z1182⟩⟩,⟨⟨(R u1 Z212 1),(R u63 Z1568 63),(R Z2802 u114 114),Z4140⟩,⟨(R u79 Z555 79),Z1985,Z3220,(R u79 Z555 79)⟩,⟨Z962,(R (R Z2219 u111 111) u123 123),Z3684,Z962⟩,⟨(R (R Z1286 u81 81) u121 121),Z2435,Z3895,(R (R Z1286 u81 81) u121 121)⟩⟩,⟨⟨Z319,Z1780,(R Z2880 u55 55),Z319⟩,⟨(R u45 Z627 45),Z2039,(R u63 Z3270 63),(R u45 Z627 45)⟩,⟨Z1038,Z2242,Z3759,Z1038⟩,⟨(R Z1366 u59 59),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3929,(R Z1366 u59 59)⟩⟩,⟨⟨Z402,(R u98 Z1837 98),Z2965,Z402⟩,⟨(R Z721 u80 80),(R u57 Z2074 57),Z3458,(R Z721 u80 80)⟩,⟨(R u82 Z1113 82),Z2275,Z3810,(R u82 Z1113 82)⟩,⟨Z1428,(R Z2671 u50 50),Z4038,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1506,Z2756,Z4110⟩,⟨Z522,(R u98 Z1936 98),Z3113,Z522⟩,⟨Z917,(R u98 Z2161 98),Z3596,Z917⟩,⟨Z1227,Z2369,Z3861,Z1227⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),(R u127 (R u119 Z2841 119) 127),Z4164⟩,⟨Z562,(R u119 Z2000 119),(R (R Z3226 u125 125) u128 128),Z562⟩,⟨(R Z967 u81 81),Z2223,Z3718,(R Z967 u81 81)⟩,⟨(R u18 Z1306 18),Z2459,Z3906,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1795 u97 97),(R Z2884 u55 55),(R u79 Z335 79)⟩,⟨(R Z639 u15 15),Z2051,Z3321,(R Z639 u15 15)⟩,⟨Z1057,Z2254,Z3774,Z1057⟩,⟨Z1381,(R (R Z2615 u55 55) u59 59),Z3936,Z1381⟩⟩,⟨⟨(R u1 Z423 1),(R u45 Z1854 45),Z2977,(R u1 Z423 1)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2094,Z3496,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1129,(R (R u45 Z2299 45) u61 61),Z3828,Z1129⟩,⟨Z1440,Z2682,Z4045,Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1470 u61 61),(R Z2699 u114 114),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u65 Z443 65),(R (R Z1899 u97 97) u109 109),(R (R Z3013 u114 114) u121 121),(R u65 Z443 65)⟩,⟨Z788,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3540,Z788⟩,⟨(R Z1154 u55 55),(R u45 Z2331 45),Z3833,(R Z1154 u55 55)⟩⟩,⟨⟨Z176,Z1519,(R Z2779 u50 50),Z4119⟩,⟨(R u79 Z543 79),(R u98 Z1948 98),Z3177,(R u79 Z543 79)⟩,⟨Z935,(R Z2193 u59 59),Z3635,Z935⟩,⟨(R u57 Z1248 57),(R Z2380 u109 109),Z3880,(R u57 Z1248 57)⟩⟩,⟨⟨Z287,Z1752,(R u127 (R u119 Z2850 119) 127),Z287⟩,⟨(R Z613 u80 80),Z2016,(R u63 Z3236 63),(R Z613 u80 80)⟩,⟨(R u82 Z998 82),Z2230,Z3735,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3914,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 Z1811 34),(R Z2911 u128 128),(R u79 Z346 79)⟩,⟨(R u79 Z658 79),Z2056,Z3333,(R u79 Z658 79)⟩,⟨(R u18 Z1083 18),Z2259,Z3791,(R u18 Z1083 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2644 u123 123),Z3952,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1481,(R (R Z2721 u55 55) u61 61),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u65 Z450 65),(R u34 Z1906 34),Z3085,(R u65 Z450 65)⟩,⟨(R (R Z798 u15 15) u32 32),(R u98 Z2145 98),Z3572,(R (R Z798 u15 15) u32 32)⟩,⟨(R u119 Z1171 119),(R u45 Z2338 45),Z3840,(R u119 Z1171 119)⟩⟩,⟨⟨(R u1 Z200 1),Z1535,Z2794,Z4136⟩,⟨(R u79 Z550 79),(R Z1982 u55 55),(R Z3199 u61 61),(R u79 Z550 79)⟩,⟨Z952,Z2205,Z3680,Z952⟩,⟨Z1264,(R u63 (R u45 Z2394 45) 63),Z3884,Z1264⟩⟩,⟨⟨Z303,Z1766,Z2870,Z303⟩,⟨Z624,Z2025,(R u63 Z3266 63),Z624⟩,⟨(R u82 Z1011 82),Z2236,Z3741,(R u82 Z1011 82)⟩,⟨Z1342,(R u57 Z2499 57),Z3923,Z1342⟩⟩,⟨⟨Z377,(R u98 Z1827 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z377⟩,⟨Z704,Z2064,Z3341,Z704⟩,⟨(R u82 Z1103 82),Z2267,Z3806,(R u82 Z1103 82)⟩,⟨Z1404,Z2656,Z4028,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1497 u95 95) u125 125),(R Z2751 u125 125),Z4105⟩,⟨Z512,(R u34 Z1917 34),(R Z3096 u59 59),Z512⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3579,(R u82 Z907 82)⟩,⟨Z1189,Z2345,Z3858,Z1189⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z1571 63),(R u127 (R u119 Z2834 119) 127),Z4153⟩,⟨(R u79 Z556 79),(R u119 Z1990 119),Z3222,(R u79 Z556 79)⟩,⟨Z963,(R Z2220 u123 123),Z3686,Z963⟩,⟨Z1288,Z2450,Z3896,Z1288⟩⟩,⟨⟨(R u79 Z328 79),Z1782,(R Z2881 u55 55),(R u79 Z328 79)⟩,⟨(R u45 Z628 45),Z2042,(R u63 Z3272 63),(R u45 Z628 45)⟩,⟨Z1039,Z2250,Z3760,Z1039⟩,⟨(R Z1367 u59 59),Z2594,Z3931,(R Z1367 u59 59)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1839 98),(R u57 Z2966 57),(R Z403 u80 80)⟩,⟨(R Z723 u80 80),(R u57 (R u45 Z2076 45) 57),Z3473,(R Z723 u80 80)⟩,⟨(R u82 Z1115 82),(R u45 Z2283 45),Z3813,(R u82 Z1115 82)⟩,⟨Z1429,(R Z2673 u50 50),Z4039,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1507,Z2757,Z4112⟩,⟨Z528,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z528⟩,⟨Z922,Z2170,Z3603,Z922⟩,⟨Z1235,Z2370,Z3866,Z1235⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1739 98),(R u127 (R u119 Z2843 119) 127),Z4167⟩,⟨Z569,(R u119 Z2003 119),(R (R Z3227 u125 125) u128 128),Z569⟩,⟨(R Z969 u81 81),Z2224,Z3719,(R Z969 u81 81)⟩,⟨(R u82 Z1316 82),Z2460,Z3907,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1796 u97 97),(R u119 Z2888 119),(R u79 Z340 79)⟩,⟨(R u79 Z645 79),Z2052,Z3325,(R u79 Z645 79)⟩,⟨Z1058,Z2255,Z3784,Z1058⟩,⟨(R Z1388 u95 95),(R (R Z2616 u55 55) u59 59),Z3938,(R Z1388 u95 95)⟩⟩,⟨⟨(R u1 Z426 1),Z1855,Z2978,(R u1 Z426 1)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3524,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1146,(R (R u45 Z2300 45) u61 61),Z3829,Z1146⟩,⟨(R Z1446 u96 96),Z2690,Z4046,(R Z1446 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1471 u61 61),Z2700,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u65 Z446 65),(R (R Z1900 u97 97) u109 109),(R (R Z3015 u114 114) u121 121),(R u65 Z446 65)⟩,⟨Z790,Z2117,Z3542,Z790⟩,⟨(R Z1155 u55 55),(R u45 Z2332 45),Z3835,(R Z1155 u55 55)⟩⟩,⟨⟨(R Z190 u66 66),Z1520,Z2781,Z4122⟩,⟨(R u79 Z544 79),Z1958,Z3194,(R u79 Z544 79)⟩,⟨Z936,(R Z2195 u59 59),Z3639,Z936⟩,⟨(R u57 Z1251 57),(R u63 (R u45 Z2385 45) 63),Z3881,(R u57 Z1251 57)⟩⟩,⟨⟨Z289,Z1763,(R u127 (R u119 Z2852 119) 127),Z289⟩,⟨(R Z614 u80 80),Z2019,(R u63 Z3246 63),(R Z614 u80 80)⟩,⟨(R u82 Z1000 82),Z2232,Z3737,(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3916,(R u82 Z1331 82)⟩⟩,⟨⟨Z349,(R u34 Z1813 34),(R u57 Z2922 57),Z349⟩,⟨(R Z669 u109 109),Z2057,Z3335,(R Z669 u109 109)⟩,⟨(R u18 Z1087 18),Z2261,Z3799,(R u18 Z1087 18)⟩,⟨Z1394,Z2647,Z3960,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1494 u95 95),(R (R Z2722 u55 55) u61 61),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u65 Z452 65),(R u34 Z1910 34),(R Z3092 u59 59),(R u65 Z452 65)⟩,⟨(R u18 Z890 18),(R u98 Z2148 98),Z3574,(R u18 Z890 18)⟩,⟨(R u119 Z1174 119),(R u45 Z2339 45),Z3841,(R u119 Z1174 119)⟩⟩,⟨⟨(R u1 Z207 1),Z1536,Z2799,Z4137⟩,⟨(R u79 Z551 79),(R Z1983 u55 55),(R Z3200 u61 61),(R u79 Z551 79)⟩,⟨Z960,Z2211,Z3682,Z960⟩,⟨Z1273,(R u63 (R u45 Z2396 45) 63),Z3885,Z1273⟩⟩,⟨⟨Z310,(R Z1769 u33 33),Z2871,Z310⟩,⟨(R u45 Z625 45),Z2028,(R u63 Z3267 63),(R u45 Z625 45)⟩,⟨Z1023,Z2240,Z3756,Z1023⟩,⟨(R Z1363 u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3925 u32 32) u96 96),(R Z1363 u59 59)⟩⟩,⟨⟨Z378,(R u98 Z1828 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z378⟩,⟨(R Z719 u80 80),(R u45 Z2065 45),Z3397,(R Z719 u80 80)⟩,⟨(R u82 Z1107 82),Z2268,Z3808,(R u82 Z1107 82)⟩,⟨Z1423,Z2664,Z4034,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1499 u95 95) u125 125),Z2753,Z4108⟩,⟨Z516,(R u34 Z1922 34),Z3111,Z516⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3591,(R u82 Z910 82)⟩,⟨Z1192,Z2367,Z3859,Z1192⟩⟩,⟨⟨(R u65 Z225 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u119 Z2837 119) 127),Z4160⟩,⟨(R u79 Z557 79),(R u119 Z1994 119),(R (R Z3224 u125 125) u128 128),(R u79 Z557 79)⟩,⟨(R Z965 u81 81),(R (R Z2221 u111 111) u123 123),Z3688,(R Z965 u81 81)⟩,⟨(R u18 Z1293 18),Z2456,Z3901,(R u18 Z1293 18)⟩⟩,⟨⟨(R u79 Z331 79),Z1789,(R Z2882 u55 55),(R u79 Z331 79)⟩,⟨(R u45 Z637 45),Z2045,Z3317,(R u45 Z637 45)⟩,⟨(R Z1044 u17 17),Z2252,Z3762,(R Z1044 u17 17)⟩,⟨Z1369,Z2598,Z3934,Z1369⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1840 98),(R u57 Z2968 57),(R Z405 u80 80)⟩,⟨(R u79 Z761 79),(R u45 Z2077 45),Z3488,(R u79 Z761 79)⟩,⟨(R u82 Z1120 82),(R u45 Z2285 45),Z3817,(R u82 Z1120 82)⟩,⟨Z1430,Z2678,Z4041,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1508,Z2767,Z4113⟩,⟨Z532,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z532⟩,⟨Z924,Z2179,Z3613,Z924⟩,⟨(R u57 Z1239 57),Z2371,Z3873,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u119 Z2846 119) 127),(R u65 Z238 65)⟩,⟨Z595,(R Z2006 u111 111),(R Z3228 u125 125),Z595⟩,⟨Z970,Z2227,Z3721,Z970⟩,⟨(R u82 Z1319 82),Z2472,Z3909,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z341 79),Z1799,(R u119 Z2889 119),(R u79 Z341 79)⟩,⟨(R u79 Z646 79),Z2053,Z3327,(R u79 Z646 79)⟩,⟨Z1063,Z2256,Z3786,Z1063⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3939,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u45 Z1866 45),(R Z2991 u50 50),(R u65 Z434 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2112 u97 97) u109 109),Z3536,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1151 u55 55),(R (R u45 Z2302 45) u61 61),Z3830,(R Z1151 u55 55)⟩,⟨Z1447,Z2691,(R (R Z4050 u32 32) u96 96),Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
