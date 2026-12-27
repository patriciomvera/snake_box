import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879653513) (lf 941365585509941392) (lf 3342663)) (node (lf 113809185431687) (lf 100067639189650) (lf 16980336853) (lf 3506559)) (node (lf 100615985488007) (lf 33539064504349) (lf 129758144512170) (lf 128655075131446)) (node (lf 1318945) (lf 50033081294923) (lf 3293443) (lf 1318945))) (node (node (lf 11208351879) (lf 129204361732267) (lf 119861130453138) (lf 3473755)) (node (lf 7674638256168252850312) (lf 31339772796967) (lf 6510338127) (lf 85772107743256)) (node (lf 828750302635262088) (lf 1532063) (lf 203417436569682) (lf 126457662455886)) (node (lf 6509830173) (lf 129206509461643) (lf 3440927) (lf 6509830173))) (node (node (lf 2885902347) (lf 12685025453) (lf 118211661586583) (lf 3359083)) (node (lf 14161436819) (lf 8120639543) (lf 1859683) (lf 113260167282716)) (node (lf 87421711769747) (lf 1745101) (lf 13872528070710125199448) (lf 138553095848026)) (node (lf 160532187676712) (lf 1941709) (lf 3440943) (lf 160532187676712))) (node (node (lf 25839664226315) (lf 3288719377) (lf 53332287234073) (lf 3277173)) (node (lf 47830836371463) (lf 833265998702641304) (lf 1908841) (lf 128653464518686)) (node (lf 10537361557) (lf 127008023044231) (lf 1711438235534458940) (lf 10537361557)) (node (lf 100616656707719) (lf 1712209) (lf 3506491) (lf 100616656707719)))) (node (node (node (lf 9799024774) (lf 15637749897) (lf 6107603027) (lf 3457359)) (node (lf 113811198697611) (lf 7852171315) (lf 16980336797) (lf 86871082516496)) (node (lf 7896026202252887867526) (lf 8389107765) (lf 1941613) (lf 113262180548666)) (node (lf 53328528793629) (lf 58829174300683) (lf 3449251) (lf 53328528793629))) (node (node (lf 13356032135) (lf 837765199746654346) (lf 16443416787) (lf 3375457)) (node (lf 3422740499) (lf 1396146674501828630) (lf 6376087583) (lf 113259898847256)) (node (lf 32437673631771) (lf 102266796621982) (lf 2007157) (lf 138552290541646)) (node (lf 6509830161) (lf 5436448843) (lf 3178789) (lf 6509830161))) (node (node (lf 11476787339) (lf 26941189349391) (lf 14430027926) (lf 3244397)) (node (lf 954862087250813074) (lf 8120639541) (lf 1917155) (lf 126454307012636)) (node (lf 120407060603019) (lf 56630687948871) (lf 136905641238713) (lf 136354475212896)) (node (lf 12081004712) (lf 44535523106831) (lf 3162419) (lf 12081004712))) (node (node (lf 43433863553039) (lf 97318457409704) (lf 1558297154224275482) (lf 3424633)) (node (lf 87421443301523) (lf 33539064422427) (lf 1621361843598065704) (lf 100067235512366)) (node (lf 18144022454287) (lf 5973286983) (lf 1056863) (lf 18144022454287)) (node (lf 1035923583082487942) (lf 53331750395921) (lf 3375425) (lf 1035923583082487942)))) (node (node (node (lf 4764852231) (lf 58827831877675) (lf 5839151123) (lf 3359063)) (node (lf 6420178585566483398790) (lf 7852236853) (lf 15101173917) (lf 117657408552976)) (node (lf 101715094462613) (lf 95509714816837451367415836) (lf 1639378441399271468) (lf 126456320278586)) (node (lf 2214846481) (lf 120410416455883) (lf 3383707) (lf 2214846481))) (node (node (lf 110512261243017) (lf 7315234859) (lf 16443416725) (lf 3539297)) (node (lf 10134659219) (lf 12416639127) (lf 1843297) (lf 126454038577176)) (node (lf 50031738724379) (lf 3825606689) (lf 8389566549) (lf 128657222615126)) (node (lf 88521357598865) (lf 7315496973) (lf 3309861) (lf 88521357598865))) (node (node (lf 13624500363) (lf 1360113478899417102) (lf 53332287348809) (lf 3482023)) (node (lf 17044108140551) (lf 94300641405253634983526424) (lf 1612345848116068390) (lf 138548935098396)) (node (lf 120407194820747) (lf 118211393167559) (lf 136905574121656) (lf 136354877866086)) (node (lf 56628540153895) (lf 12322848423588720590862) (lf 3408183) (lf 56628540153895))) (node (node (lf 25840603750407) (lf 3959857203) (lf 14698569883) (lf 3375485)) (node (lf 100615985504407) (lf 1414163272302936090) (lf 128108541313192) (lf 123156980039726)) (node (lf 10551960966121102950414) (lf 14027399367) (lf 1056893) (lf 10551960966121102950414)) (node (lf 3825541159) (lf 123709085573325) (lf 3506497) (lf 3825541159)))) (node (node (node (lf 9597689991) (lf 58827831861259) (lf 120410819158163) (lf 3490135)) (node (lf 88520417992841) (lf 12416622741) (lf 1135030266031145164) (lf 128652524994576)) (node (lf 720660063086346376) (lf 139100905906333) (lf 130307833036972) (lf 138550948364346)) (node (lf 2214830105) (lf 120410282221707) (lf 3391773) (lf 2214830105))) (node (node (lf 1138699) (lf 7315365933) (lf 12617996333166656897094) (lf 3424615)) (node (lf 10403111059) (lf 1515577) (lf 12987084341976450596896) (lf 138548666662936)) (node (lf 50029859659787) (lf 1441222253261226016) (lf 139104933028021) (lf 123159932829786)) (node (lf 123705863938201) (lf 13758980237) (lf 3309863) (lf 123705863938201))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 66526426882073) (lf 3473779)) (node (lf 30238650327059) (lf 136901614297257) (lf 127558852821190) (lf 117658348077086)) (node (lf 8043618171440365453450) (lf 118210990497927) (lf 68727329366077) (lf 138554169589866)) (node (lf 56628540137479) (lf 936862535504150670) (lf 3211577) (lf 56628540137479))) (node (node (lf 87420906365067) (lf 3691405331) (lf 15101288661) (lf 3383707)) (node (lf 118209782161559) (lf 4094124085) (lf 1630362445917470762) (lf 117659958689846)) (node (lf 10805829775) (lf 14027399305) (lf 3162371) (lf 10805829775)) (node (lf 7046897705) (lf 123709085573265) (lf 3227973) (lf 7046897705))))) (node (node (node (node (lf 1138823) (lf 15637815465) (lf 1728595) (lf 3293515)) (node (lf 113810124972175) (lf 102266662445202) (lf 14698586269) (lf 3539327)) (node (lf 118208171532423) (lf 33539064438813) (lf 129758144315562) (lf 1490998)) (node (lf 18144022470681) (lf 58829174317131) (lf 3326211) (lf 18144022470681))) (node (node (lf 13355835527) (lf 129205167038635) (lf 7852433491) (lf 3490139)) (node (lf 7674638256168252833928) (lf 31339772796951) (lf 6510338079) (lf 86871619387416)) (node (lf 1269787) (lf 1499311) (lf 203417436569650) (lf 128656685744206)) (node (lf 2214797329) (lf 129207314768011) (lf 3473695) (lf 2214797329))) (node (node (lf 5033385995) (lf 15906250925) (lf 14430126278) (lf 3391851)) (node (lf 7748434236364146507923) (lf 66524279136297) (lf 7181492323) (lf 117658213859356)) (node (lf 87421711769739) (lf 14228750536) (lf 13872528070710125199416) (lf 126458870415456)) (node (lf 1417385) (lf 1695823) (lf 3457327) (lf 1417385))) (node (node (lf 25839664226311) (lf 3288702993) (lf 66526963769369) (lf 3342709)) (node (lf 47832447049751) (lf 1531963) (lf 66527500755017) (lf 1294366)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 16980549869) (lf 6936696433977169445004)) (node (lf 127005875364007) (lf 53331750412365) (lf 3522875) (lf 127005875364007)))) (node (node (node (lf 1105927) (lf 1400875) (lf 5704933395) (lf 3490127)) (node (lf 113810124955783) (lf 4094107701) (lf 16980386005) (lf 100065222246416)) (node (lf 7896026205551422750854) (lf 4094009373) (lf 68726792478797) (lf 117660227125306)) (node (lf 18144022437905) (lf 58829979607051) (lf 3482023) (lf 18144022437905))) (node (node (lf 84122371432583) (lf 1417261) (lf 14295916693) (lf 3408225)) (node (lf 5570224147) (lf 1396146674501730326) (lf 6376054863) (lf 117657945423896)) (node (lf 50029859676187) (lf 4094107697) (lf 8389599349) (lf 119861129461846)) (node (lf 88521357631641) (lf 7315497035) (lf 3195173) (lf 88521357631641))) (node (node (lf 13624270987) (lf 26941189316623) (lf 118211594469526) (lf 3309933)) (node (lf 954862087519248530) (lf 3825541145) (lf 1892455) (lf 128653330300956)) (node (lf 102815008776339) (lf 47834057990151) (lf 16712106216) (lf 138553498501216)) (node (lf 1368103) (lf 43435743043599) (lf 3277107) (lf 1368103))) (node (node (lf 25840603750411) (lf 1466419) (lf 1558297154224209946) (lf 3449251)) (node (lf 100615582834835) (lf 32439015923739) (lf 136904835915977) (lf 113261375242286)) (node (lf 17044242358287) (lf 7047028807) (lf 25636634718) (lf 17044242358287)) (node (lf 1035927981128999046) (lf 53331750363153) (lf 3408193) (lf 1035927981128999046)))) (node (node (node (lf 2617434119) (lf 32438747488267) (lf 6107586579) (lf 3408215)) (node (lf 7600842263877932630150) (lf 12416622771) (lf 16980385949) (lf 119856431841296)) (node (lf 101715631349911) (lf 139100906021045) (lf 139104127639757) (lf 128655343566906)) (node (lf 53328528793617) (lf 129206509478091) (lf 3211543) (lf 53328528793617))) (node (node (lf 756688309946753158) (lf 4094042157) (lf 1761367) (lf 3162467)) (node (lf 10403094675) (lf 101717107859607) (lf 53332287299617) (lf 128653061865496)) (node (lf 32437673615379) (lf 1441222253529727024) (lf 8389566517) (lf 1753174)) (node (lf 123705863954585) (lf 14027432139) (lf 3326245) (lf 123705863954585))) (node (node (lf 7453250302387237781643) (lf 1360113478899384334) (lf 66526963769431) (lf 3359091)) (node (lf 30238650343447) (lf 101717107974297) (lf 1612345298024710182) (lf 100066161770526)) (node (lf 120409073868947) (lf 127007486189767) (lf 16712007864) (lf 138553901154406)) (node (lf 30239724199943) (lf 12322848423038629232654) (lf 3424567) (lf 30239724199943))) (node (node (lf 43432789794823) (lf 3557187603) (lf 14698504347) (lf 3391869)) (node (lf 118208171548823) (lf 1414162721943142426) (lf 136355079848104) (lf 1425454)) (node (lf 10551960965571011592206) (lf 15638012103) (lf 8658034785) (lf 10551960965571011592206)) (node (lf 7046766631) (lf 114912858316945) (lf 3522881) (lf 7046766631)))) (node (node (node (lf 11208302727) (lf 10994520702001000833034) (lf 120410953375891) (lf 3539287)) (node (lf 6493974569610265067656) (lf 16443187381) (lf 1135026967093543068) (lf 1179664)) (node (lf 828750302635278484) (lf 1135011022429913260) (lf 138554371571884) (lf 117661569302606)) (node (lf 53328528777241) (lf 129206375243915) (lf 3490077) (lf 53328528777241))) (node (node (lf 1812062219) (lf 11879686315) (lf 12617996333166656897046) (lf 3457383)) (node (lf 12013723795) (lf 3825655861) (lf 106390194929471083827036192) (lf 86871887822876)) (node (lf 50031738740763) (lf 178126521466952) (lf 138554908508340) (lf 126458467762266)) (node (lf 123705863938193) (lf 1712333) (lf 3244331) (lf 123705863938193))) (node (node (lf 112710479126669) (lf 1450033) (lf 66526963769429) (lf 3506547)) (node (lf 47830836371475) (lf 136901614297241) (lf 127558852821158) (lf 119857371365406)) (node (lf 10478020867438799962132) (lf 127008023109831) (lf 1711438235534524524) (lf 2031736)) (node (lf 10847144907794660253702) (lf 114363102478478) (lf 3359035) (lf 10847144907794660253702))) (node (node (lf 96216999387275) (lf 3959840787) (lf 15101288653) (lf 3408255)) (node (lf 100615985488019) (lf 4094124077) (lf 1630362445917274154) (lf 119858981978166)) (node (lf 10671579287) (lf 15638012041) (lf 3187075) (lf 10671579287)) (node (lf 12416524455) (lf 123709085556881) (lf 3293509) (lf 12416524455))))) (node (node (node (node (lf 1204359) (lf 12416524425) (lf 50033618231379) (lf 3342667)) (node (lf 113811198713999) (lf 1482805) (lf 16980336845) (lf 83572547584016)) (node (lf 118209782210711) (lf 68723570860061) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 18144022470673) (lf 58829979639883) (lf 3350935) (lf 18144022470673))) (node (node (lf 11208417415) (lf 129204361715851) (lf 5973385237) (lf 3539291)) (node (lf 1204243) (lf 31339772698647) (lf 6376087639) (lf 100065759117336)) (node (lf 17044376608787) (lf 1499295) (lf 203417436438578) (lf 1687630)) (node (lf 53328528744465) (lf 981897982156300426) (lf 3490079) (lf 53328528744465))) (node (node (lf 5033517067) (lf 1433647) (lf 118211594469526) (lf 3457387)) (node (lf 86321931657363) (lf 66524279136281) (lf 194620672491619) (lf 119857237147676)) (node (lf 120407194837147) (lf 1630279) (lf 13872528070710125068344) (lf 128657893703776)) (node (lf 1482921) (lf 44535523139655) (lf 3522863) (lf 1482921))) (node (node (lf 25840603766799) (lf 3288670225) (lf 1794139) (lf 3252619)) (node (lf 47832446984199) (lf 33539064487979) (lf 66527500754985) (lf 136350046027806)) (node (lf 1302559) (lf 1035945575462789254) (lf 16980549821) (lf 1302559)) (node (lf 127005875298439) (lf 53331750412361) (lf 3277117) (lf 127005875298439)))) (node (node (node (lf 1543626759) (lf 32438747504683) (lf 6107619411) (lf 3244369)) (node (lf 113811198697607) (lf 3825639445) (lf 15101239453) (lf 102264245534736)) (node (lf 1253401) (lf 8389107757) (lf 68726792478765) (lf 119859250413626)) (node (lf 2214846489) (lf 12175328513094859710474) (lf 3514795) (lf 2214846489))) (node (node (lf 92919001391241) (lf 3288703019) (lf 2007253) (lf 3490145)) (node (lf 3422773267) (lf 1396146124410372118) (lf 6376054815) (lf 119856968712216)) (node (lf 32437539397651) (lf 4094107681) (lf 8121131093) (lf 123159664394326)) (node (lf 88521357631633) (lf 7315529805) (lf 3227941) (lf 88521357631633))) (node (node (lf 11476885643) (lf 25841409253391) (lf 53332287348821) (lf 3342701)) (node (lf 1237015) (lf 8120639529) (lf 1612345848116297798) (lf 1277980)) (node (lf 120407194820755) (lf 12027664488512367419398) (lf 136905574121656) (lf 128658296356966)) (node (lf 30239724216359) (lf 12322848423588720623686) (lf 3326259) (lf 30239724216359))) (node (node (lf 43432789794827) (lf 32439284441139) (lf 12765570287405265141786) (lf 3187075)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 136904835915945) (lf 117659421818926)) (node (lf 10551960966121102983190) (lf 5973352521) (lf 8658067577) (lf 10551960966121102983190)) (node (lf 1384489) (lf 12396576851988690042896) (lf 3440961) (lf 1384489)))) (node (node (node (lf 4764917767) (lf 58827831894059) (lf 120410953392339) (lf 3424599)) (node (lf 7600842271574514024582) (lf 12685058227) (lf 16980287645) (lf 123154966773776)) (node (lf 101715631349897) (lf 139100906021037) (lf 139104127639725) (lf 1523770)) (node (lf 6509830175) (lf 113813212455051) (lf 3244315) (lf 6509830175))) (node (node (lf 900812294115631238) (lf 3288702989) (lf 48934106587159) (lf 3309923)) (node (lf 12013707411) (lf 12282290327) (lf 12987084341976450662480) (lf 1245208)) (node (lf 50029859659795) (lf 1441222253529727008) (lf 13724936103172250435636) (lf 136353804124246)) (node (lf 123705863954577) (lf 1679563) (lf 3162407) (lf 123705863954577))) (node (node (lf 86321394720907) (lf 1360112928808026126) (lf 53332287348761) (lf 3391859)) (node (lf 47830836387863) (lf 136901614297269) (lf 128108608643271) (lf 102265185058846)) (node (lf 120409073868939) (lf 113812943986823) (lf 136905574121656) (lf 1917034)) (node (lf 56628540203047) (lf 113813078204559) (lf 3473719) (lf 56628540203047))) (node (node (lf 43433863536647) (lf 32439284424723) (lf 120410684874907) (lf 3416479)) (node (lf 100615582834823) (lf 846779546229620890) (lf 1925227) (lf 102266795671606)) (node (lf 88521357582479) (lf 13490512009) (lf 1056889) (lf 88521357582479)) (node (lf 3825606697) (lf 123709085573321) (lf 3547567) (lf 3825606697)))) (node (node (node (lf 13355786375) (lf 10994736874783114616842) (lf 117661972979858) (lf 3391835)) (node (lf 7674566190327676371080) (lf 16443154581) (lf 6510338139) (lf 136349106503696)) (node (lf 828746454143238280) (lf 1532087) (lf 7852548147) (lf 119860592590926)) (node (lf 2214830097) (lf 129207314800843) (lf 3359007) (lf 2214830097))) (node (node (lf 2885804043) (lf 12684992683) (lf 12617996333166656798742) (lf 3211625)) (node (lf 14161207443) (lf 3825655849) (lf 15101206689) (lf 100066027552796)) (node (lf 50031738707979) (lf 1679561) (lf 2039929) (lf 1785946)) (node (lf 123705863905425) (lf 15906513101) (lf 3309867) (lf 123705863905425))) (node (node (lf 1171471) (lf 3288719405) (lf 53332287332377) (lf 3539315)) (node (lf 47832446984211) (lf 136901614280857) (lf 127558852591782) (lf 123155906297886)) (node (lf 10478020867438799962124) (lf 118211393151111) (lf 14020102025498824900668) (lf 2064508)) (node (lf 10847144912192706764806) (lf 114363102445710) (lf 3391803) (lf 10847144912192706764806))) (node (node (lf 113809185431691) (lf 11289668611578937106450) (lf 16980386011) (lf 3441023)) (node (lf 118208171532435) (lf 4094124061) (lf 1630361895557480490) (lf 123157516910646)) (node (lf 10671546511) (lf 1044949476249747592) (lf 3195139) (lf 10671546511)) (node (lf 15637749927) (lf 123709085524113) (lf 3342661) (lf 15637749927))))) (node (node (node (node (lf 1204363) (lf 15637881001) (lf 5839167571) (lf 3440975)) (node (lf 113810124955787) (lf 4094074931) (lf 14698520733) (lf 85771570872336)) (node (lf 118209782145159) (lf 4094074909) (lf 129207784521898) (lf 138550679928886)) (node (lf 2214846493) (lf 50033081278475) (lf 3416479) (lf 2214846493))) (node (node (lf 13355901063) (lf 129205167022219) (lf 1745107) (lf 3318163)) (node (lf 1812127763) (lf 1396146674501828646) (lf 6376087631) (lf 102264782405656)) (node (lf 17044376608779) (lf 1433759) (lf 203416228479026) (lf 136353267253326)) (node (lf 6509830169) (lf 1053962173263995018) (lf 3522847) (lf 6509830169))) (node (node (lf 10403045515) (lf 26941189349415) (lf 14430126230) (lf 3178861)) (node (lf 99516339658901) (lf 3825639449) (lf 1884387) (lf 123155772080156)) (node (lf 120407060603027) (lf 47834058006599) (lf 13872528070709319761976) (lf 1835104)) (node (lf 1482925) (lf 44535523139599) (lf 3211569) (lf 1482925))) (node (node (lf 43432789811215) (lf 11215841098488869093392) (lf 1558297154224275530) (lf 3375481)) (node (lf 84023517546404981246148614) (lf 33539064487963) (lf 1621353597059530792) (lf 138549069316126)) (node (lf 18144022454295) (lf 1646665) (lf 139104597409980) (lf 18144022454295)) (node (lf 819750800968704134) (lf 53331750412305) (lf 3350935) (lf 819750800968704134)))) (node (node (node (lf 2617368583) (lf 58827026571307) (lf 50033618214931) (lf 3260753)) (node (lf 113811198828687) (lf 7852204085) (lf 16980385997) (lf 113259361976336)) (node (lf 48932092911641) (lf 8389107741) (lf 1639370194860736556) (lf 123157785346106)) (node (lf 53328528793625) (lf 12175328519691929477130) (lf 3547567) (lf 53328528793625))) (node (node (lf 110511187435657) (lf 4094009387) (lf 1745045) (lf 3514795)) (node (lf 5570453523) (lf 12416639143) (lf 6375989279) (lf 123155503644696)) (node (lf 32437539397643) (lf 4094042145) (lf 8121131061) (lf 126458199326806)) (node (lf 123705863954589) (lf 5436448781) (lf 3260709) (lf 123705863954589))) (node (node (lf 13624369291) (lf 1360113478899417126) (lf 66526426882133) (lf 3285391)) (node (lf 17044108140563) (lf 8120639513) (lf 1612345848116297766) (lf 136349911810076)) (node (lf 102815008776331) (lf 12027736546106405347334) (lf 16712106168) (lf 1884262)) (node (lf 56628003282983) (lf 12322848423588720623630) (lf 3359031) (lf 56628003282983))) (node (node (lf 43433863536651) (lf 3691421747) (lf 14698569931) (lf 3219847)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 136904835670185) (lf 119858445107246)) (node (lf 10551960966121102983182) (lf 7047094345) (lf 8658067553) (lf 10551960966121102983182)) (node (lf 3288670247) (lf 12396644407632368042000) (lf 3473729) (lf 3288670247)))) (node (node (node (lf 4765048839) (lf 58827026554891) (lf 118211795902611) (lf 3473751)) (node (lf 1187857) (lf 16443154611) (lf 16980222109) (lf 126453501706256)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 130307900154029) (lf 136351925076026)) (node (lf 18143888220177) (lf 129207314784459) (lf 3375389) (lf 18143888220177))) (node (node (lf 900812294652502150) (lf 7315267629) (lf 48934106488855) (lf 3342691)) (node (lf 14161191059) (lf 828762948696850582) (lf 12987084341976450662432) (lf 136349643374616)) (node (lf 32437673615371) (lf 1441222253529661472) (lf 139104933028053) (lf 138552827412566)) (node (lf 88521223381137) (lf 15906480331) (lf 3211559) (lf 88521223381137))) (node (node (lf 112709673787531) (lf 11745452175) (lf 66526426882121) (lf 3424627)) (node (lf 47832447000599) (lf 101717107875993) (lf 128108608413863) (lf 113260301500446)) (node (lf 6862900449933387776138) (lf 127008023060679) (lf 2072701) (lf 136355146301546)) (node (lf 56628003266567) (lf 114363102478534) (lf 3522871) (lf 56628003266567))) (node (node (lf 43433863667727) (lf 3959873587) (lf 120410617757850) (lf 3359103)) (node (lf 118207768879239) (lf 1548349) (lf 1630362445917470794) (lf 113261912113206)) (node (lf 10805829783) (lf 15638077641) (lf 1056865) (lf 10805829783)) (node (lf 7046832169) (lf 114912858284177) (lf 3178821) (lf 7046832169)))) (node (node (node (lf 10134610055) (lf 10994736881380184383498) (lf 119860996235410) (lf 3440987)) (node (lf 7674638256168252850316) (lf 1499191) (lf 6510338135) (lf 138548129792016)) (node (lf 828750302635278472) (lf 1532079) (lf 7852417075) (lf 123159127523406)) (node (lf 53328528777233) (lf 120410416439435) (lf 3408159) (lf 53328528777233))) (node (node (lf 5033287691) (lf 15906218155) (lf 12617996332616565440534) (lf 3342697)) (node (lf 14161240211) (lf 3825655833) (lf 15101198496) (lf 102265050841116)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 66528305946681) (lf 136354072559706)) (node (lf 725166411895472272) (lf 14027432077) (lf 3359023) (lf 725166411895472272))) (node (node (lf 17043571204107) (lf 3288719401) (lf 66526963769417) (lf 3178869)) (node (lf 30238650327047) (lf 136901614182553) (lf 127008761233574) (lf 126454441230366)) (node (lf 86322065875085) (lf 127007486173319) (lf 1711438235534524476) (lf 138555109113976)) (node (lf 127005338443943) (lf 113813011087502) (lf 3440955) (lf 127005338443943))) (node (node (lf 87420906365063) (lf 102266796671155) (lf 15101288605) (lf 3473791)) (node (lf 118209782145171) (lf 8389107771) (lf 129758144512202) (lf 126456051843126)) (node (lf 720663361889681550) (lf 1663051) (lf 3227907) (lf 720663361889681550)) (node (lf 12416589993) (lf 1008921229322191048) (lf 3211591) (lf 12416589993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d861ef837107b5 0x17a43b1c6790b39 0x170633585c08ecb 0xcda3b3c6790bd1) (w 0x118c35a47698eca 0x5b23b5c75b0e8e 0xfcc1ed476d8276 0x17ce2c785f28edf)) (q (w 0x169419c858d0be1 0x19a633586688ee3 0x4ec38745ed8bda 0x1dd633c85be8ee7) (w 0x1dde39d813b0e21 0x15aa3bcc7630c51 0x19da3bdc5910cee 0x15ac314877d8cf2))) (q (q (w 0x176a3c0c4bb0eff 0x162c31d45db8cf2 0x199a3c2c4d30f07 0x1d9c2df477d8efa) (w 0x1e1e0fe84f28b7f 0x1e261f983f70685 0x93a3c5c58f0b4d 0x1a042b5478d83aa)) (q (w 0x15ac2c786828f1f 0x19442d145a78b4e 0xbf436647918b86 0x1e561a283dc8f27) (w 0x5ba3cbc0f70891 0x1e6e0ca87998276 0x1a523cec21504a1 0xf723cfc1950322)))) (q (q (q (w 0x19b42e447a187f2 0x1e8e16082a68b93 0x11223d2c2ff0665 0x8fc2b347a786e2) (w 0x176c2f447a9847a 0x78e0f184da8bb7 0x18ae33986750c55 0x18b22c8c5910ce1)) (q (w 0x1eae2f8862d8c5e 0x182a304c6510c11 0x16242e9460b8c5e 0x16462c8859c8b13) (w 0x17aa2cec7790971 0x1b6a3d6c6730cea 0x16342f047af894a 0x177633a85dc8f63))) (q (q (w 0x1ec431147b38b3e 0x5040a180088f63 0xcec2c285fc8f6b 0xfd41a147b78b66) (w 0x1eee247848b0f73 0xd6c1eb47bd897e 0x1ee623d87b88f7f 0xd0a33ec67d0ad5)) (q (w 0x1caa3e0c48f0916 0x170a3e1c4a70956 0x17bc12987c58b16 0x1284255872c8bdf) (w 0x1c7c04786f08f8f 0x1c6c04786ec8de3 0xd0a378c6f1093e 0x19e42e747c987e2))))) (q (q (q (q (w 0xaac3e5c5e90b9f 0x185633586148f9b 0x19e430847cf8b42 0x16862c485a08c23) (w 0x15ac2e186510cfd 0x17123e8c2530b87 0xb0439a45c58b1e 0x12141a147d38df2)) (q (w 0x1f5e13b82ac8fab 0x1bf437c84530e09 0x1f6e33a86728fb3 0x1d222c6c58d0b49) (w 0x16aa2d2c6fd0582 0x17660e085d90cde 0x16ca3eec5f70675 0x17f42c2c1c10b0a))) (q (q (w 0x1492146c33b051a 0x1b722c3c5870caa 0x1c2a2d9c4ad093e 0x111a3efc70f093e) (w 0x9dc17747e18836 0x1f962f783368fc7 0x184c30ec6750c39 0x17062e085d28c27)) (q (w 0xf741eb804b0121 0x1ebe3d786d88ba7 0x1ebc25684a90e55 0xbfc17e86d08e57) (w 0xcdc3b386768f5f 0x1dc40b846778ad6 0xb462ec82d08ecf 0x2cc21781610195)))) (q (q (q (w 0x1cb425186d88167 0x130c37045b38b66 0x1b6626187448bb3 0xa0a3b8c417088d) (w 0x18bc34047e7852e 0x169e2d381708d03 0x19023f4c3bd0a35 0xd7c1ee46418cf2)) (q (w 0xc1410a82f08fd7 0x1fbe13083388fdb 0x15a413085ef0671 0x195e33586568bdf) (w 0xecc1d345df8bbe 0x194e33c86528fe3 0xcd233cc52b0abd 0x17ba3d6c55f0f5a))) (q (q (w 0x19d42e847f383aa 0x199c2a345d18caa 0x40c07e80088a8f 0x1fde1f083dc8feb) (w 0x1fe619a85db05dd 0x15e22f7c1a90bdd 0x42d487fb8cda 0x83c10b87fd8382)) (q (w 0x195633a86548fff 0xcda400c21504a9 0xbfc2dfc2510b7e 0x2401c56904c2) (w 0xd922bcc57b0af2 0x9c1ee457b86e2 0x201e0a68008900b 0x15ee1ef857b07b5)))))) (q (q (q (q (q (w 0x1ada404c2770551 0x1bda405c2bf0582 0xaaa406c6fd0942 0x9dc179480f83aa) (w 0x163e2c785e29023 0x134a2f1c2bf0d55 0x162c2ea481383aa 0x13402785068b17)) (q (w 0x205e1ce83de902b 0x2066024804b0a0d 0x206e38f849f0e35 0x9dc2b482fd0ff1) (w 0x207624087d48ff3 0xaa240dc7c71035 0x111240fc3350f96 0x1944322444581da))) (q (q (w 0x162e2c5863a9043 0x107231dc6750c85 0x163c17646438852 0x209629587289047) (w 0x223dcc4790f71 0xe7423b48278116 0x20ae130869a9053 0x5e425f482d8de6)) (q (w 0x20c61a88448905f 0x111c419c4270685 0x18e63358638906b 0xf6a335c35b07bd) (w 0x11ec1a14837808e 0x20ee04783da9073 0x112a41ec35107ad 0x1704127483f86ba)))) (q (q (q (w 0xa6c29d45c18556 0x20e2420c54b0aa6 0x5e41ed484388f2 0xd441dd8834908b) (w 0x13442c582aa906b 0x211e294854a8b17 0x13c2424c427083d 0x212e2a5854f040e)) (q (w 0x1f22426c2030aa5 0x1fec2fb47c987ea 0x1ff22fbc33b0002 0x111a136c26d04ea) (w 0x129c37b47fb884e 0x129c356484f8df6 0xeec25f48518d52 0x1c74252871a90a7))) (q (q (w 0x1edc0e047c38f86 0x1ccc25587248f6f 0x215e252873c90ab 0x12843a248598e66) (w 0xe741eb47238e46 0x1ba4032868a90b7 0x21761da84768dd3 0x217e25680d502d9)) (q (w 0x14ac2b5877d0a89 0x21863bf84b68efb 0x119c431c61d0cf5 0xe1c2fb48658ad6) (w 0xdc426e48678702 0xc3c19a486986ee 0xdd401b486b8ae2 0x10142fb486d803a))))) (q (q (q (q (w 0x1944310486f881e 0x191627e84670c8a 0x5b2328c7790975 0xd6c22548718252) (w 0x20de027883690e7 0x188c290862f0cb5 0x160c2f3860490eb 0x13fa1c6c001071a)) (q (w 0xaa2302c3930a26 0x19440b648778b42 0x21e602a80528ca3 0x186243dc3e50975) (w 0x15aa340c56b0d02 0x19d433d487d8cf6 0x156c339c56b0ce6 0x17f62fe833a8cf7))) (q (q (w 0x186243fc4c10a0d 0x163c34146198c5e 0x220e2b582f31103 0x1a0c2ebc5f50bad) (w 0xb142fac56b0552 0x9c223488581ae 0x8c1eb48878886 0xd8c221488987b6)) (q (w 0x22241b2488b910e 0x38c0b6488d87ae 0x136c0fd8552911f 0x17e419d489189da) (w 0x224e1af84de8bf3 0x1e1e26c878709bd 0xbca44ac02107b9 0x7f427842f38276)))) (q (q (q (w 0x226609d846a912f 0x13a219dc5fb0675 0x7ce26684d303e6 0x15aa2fdc62f0c45) (w 0x38c15446239102 0x13fc02883a49103 0x188c177489b8a02 0x15ac43184688c47)) (q (w 0x22761ad844290c7 0x209a44fc06702dd 0x1bc42d94827810e 0x1bc607687708b67) (w 0x1e6a3b6c4a90ed9 0x1274430479b8946 0x194625186509143 0x22c0c5810001))) (q (q (w 0x15f400045838b06 0x62bf80008afb 0x7022bfc5a90381 0x16b40e045a98b56) (w 0x16b62d781c08b57 0x15aa0e0c5b10381 0x19fc2b545af8d06 0x166633a85988ad7)) (q (w 0x18ca2cdc62f0b35 0x19b42da45b18cda 0x15f6337857c8b6b 0x22d4c66f0b51) (w 0x19942d540018cca 0x17e633285f88b57 0x16b2307c64f0c1d 0x189c30145ad8c9e))))))) (q (q (q (q (q (q (w 0x160631385808c07 0x173219dc6270675 0x179c2c145cd8bce 0x16ce3e385b28b07) (w 0x223a2f3c5710f49 0x15bc4504627895a 0x18ce17e83348c5f 0x193e27184e50f6d)) (q (w 0x2232332c77b0bd1 0x4ac313466d8722 0xf5c02583a68cdf 0x36c2c1467587ba) (w 0xc342c2467f81c2 0x1e962c186368d07 0x217a3e3c6650671 0x16340b6488f8256))) (q (q (w 0x104c43348a18f1e 0x229633283349147 0x146a453c51f0abd 0x13fc28388a9847e) (w 0x22b606684489157 0x219a457c0d70875 0x18fa1a3c34b068e 0xcec32548b18b06)) (q (w 0x139a325c2390a1e 0x131231ec5a90c7a 0x1743ca47a58f4a 0x160c300834e8f2b) (w 0x1806158854e869f 0x22ce15c85290a9d 0x219243ac87508cd 0x3cc2234865870a)))) (q (q (q (w 0x125424b8342916b 0x22de2608526892f 0x107a45cc5850c99 0x22ee2248443017a) (w 0x192428748bd86ae 0x22f619f88bc8a1f 0x136245fc177088d 0x3cc22448c186ae)) (q (w 0x23161b087969187 0x1372463c0f90891 0xee404e48c986ae 0x232e1a284488773) (w 0x8a2466c5850c7d 0xdcc26d423d847a 0xd8422448cf89be 0x234e1ac844891a3))) (q (q (w 0xce246ac59d02d9 0xbfc33b48d78bd2 0x236e1a4843891b3 0x22ea29fc53f0abd) (w 0x149246ec33f06e2 0x2c406548df8806 0xbb2058c11f0242 0x120c1a148e18416)) (q (w 0xf0445448e3890e 0x872454c4ff0a0e 0x234210ec5ab0b76 0x1dfc25c48e58206) (w 0x211e27588468eff 0xc1425c862b0ac1 0x136401481e68c57 0xd5c22448e789b6))))) (q (q (q (q (w 0x23ae15c854e91d3 0x10fa476c529066a 0x1362477c41101b6 0x13ac46048f189d6) (w 0x194606a86509183 0x157a479c42d1081 0xcd2476c2ff11da 0xbfc19b48f585fe)) (q (w 0xcfc1bb884091ef 0x19f432b852091f3 0xb6016811e91f7 0x23f627f83b51135) (w 0x212c27881c50a75 0x14161bf85048a77 0x236a451c4091145 0x5b2340c681081a))) (q (q (w 0xeec1a148db81a6 0x240616d854e91ff 0x136202cc0590135 0x8fc114490386b6) (w 0x99c2d485c6920b 0x16a629b884a84cf 0xcfc2d445c78686 0x241e21388ba8b53)) (q (w 0x152a484c07d0011 0x115445748f391e6 0x242e2168342915f 0x243622183511039) (w 0x14ce299826f0a45 0x243e19f83511175 0xf5a488c04907b5 0x744267491386a6)))) (q (q (q (w 0x147c154491589ca 0x24660718170922f 0x1dba48dc3a107b5 0xe4c1eb476f8726) (w 0x2476071876c8727 0x224a48fc3b51065 0xd7c26e489383ca 0x2f444e492183ca)) (q (w 0x154a491c35b0892 0x23c2492c4ed05be 0xb6c19448f186a6 0xef61de8342924f) (w 0x10ea1aac35507b9 0x5040bf4929881a 0x24b63e484be9257 0x10342338613087d))) (q (q (w 0x24be23784428c27 0x153a498c35107ae 0x163c17849338a72 0x24de0988468926b) (w 0x9449cc0bd0011 0x24f61ae84489277 0x8d41d784250519 0x56e0ae815b03ea)) (q (w 0x106c22583d508ed 0xa361678704846b 0xb3e1ef83f3074d 0x20fc1ae847507bd) (w 0x4cc09b8582875f 0xb24184833487e7 0xcd4147855e8593 0x97c2bf44258612)))))) (q (q (q (q (q (w 0x4e42c0444b84ba 0x12341a14475826a 0xb1c19a44918922 0x97c0e0483f85f2) (w 0x2241ef493f84ba 0x250e01f838c9283 0xe92047c08f07b9 0x1e3a1dbc501076e)) (q (w 0x80443649458aee 0x7aa436c09d013e 0xd4c1a141eb83fa 0x149a4a4c485128f) (w 0x67c35d494b8ca6 0x3fc0838008833f 0x253e1a88442929b 0xaaa29dc53b1081))) (q (q (w 0x14a415c85210ba2 0x1d1a2e8c54b0aa6 0x207a420c6e30946 0xbf440fc569057e) (w 0x2ee05d800892a3 0x23fe23b842711fd 0xcd23f8c7f107b9 0x15a417e82bf0f9a)) (q (w 0x8be11787fc8f9b 0x2102403c151100d 0x7f40f34953864e 0x112226cc4d909be) (w 0x9dc153495586b6 0xce42f485cf12af 0xcda2e7c1d50ad2 0x46a4acc2fd033a)))) (q (q (q (w 0x2fc223495b818a 0x1cf424e874692bb 0x9840d185ce92bf 0x3a400445cf857e) (w 0x130427e496181de 0x25961bb855292c7 0x137a4b3c4890d8d 0xf0428d436186c2)) (q (w 0x141c48284fe8a37 0x1c6c0118448920b 0x25a63a384a1093e 0xbf44b5c4890d81) (w 0x15a440185bf0e52 0x23a41a1496d84c2 0x140c28383c1098e 0x6a44b682150e46))) (q (q (w 0x1e402580490d1e 0x257c20a841b0012 0x1bac24f871b00ba 0x2104190870912a6) (w 0x111c4b487470942 0x1d1c24f84a10e36 0x137a38dc84102fa 0x5f4420472386b6)) (q (w 0x2104413871a92d3 0x1cc443f8526904f 0x17a410582150ca6 0x9842b488f71006) (w 0x20741ba811890ff 0x2dc13b887f0e6e 0x1741ea84770806 0xde408c43758df2))))) (q (q (q (q (w 0x2dc1a1846f07ae 0x23fc1eb40b78832 0x1b0a43fc33d0722 0x16fc39b82fd0912) (w 0xe7439882151006 0x200e130856908ee 0x1aac1ba887f016d 0x1a443ef81a91006)) (q (w 0xc9419082350b66 0x127c4af8827029a 0x1c6c041805d0e8e 0x1e9205bc9691082) (w 0x94429382150426 0x17a43ba865304ee 0x1fcc19c840303a6 0x9842f188030bde))) (q (q (w 0x1a4437c87df034a 0xc9411a83210b66 0x257c2b480a5029a 0x20c02e8747093e) (w 0x4344b488410e36 0x21c0458009016e 0x203205bc8410e36 0x7408f42358ff2)) (q (w 0xae415f86a90892 0x1c2436081a1046a 0x128400483af101a 0x48c19083250e8e) (w 0x257c0bf8151028a 0x32a11ac841016e 0x46c2a78431053a 0x51415c87d30bc6)))) (q (q (q (w 0x127c37c895f02fe 0x1fe442083250e8e 0x1be43ef86c30342 0xc840918145046a) (w 0x257c420817f064a 0x8d605b8747093e 0x17a426f864112c5 0xbf40ea83350e5e)) (q (w 0xc843ef82150f9a 0x254c37688410ad2 0xe74398837f0336 0x127c40d895f07be) (w 0x178a1bac0b70e8e 0x17021d7c747093e 0x21a4397882d03aa 0x85447186ed07ee))) (q (q (w 0xf7c3ef839d0e62 0xdd4361832107ba 0x9401386ab075e 0x2dc4af884101de) (w 0x254c376881b019a 0x23fa1bac747093e 0xf7c1ed83af86e2 0x17061cf81510b67)) (q (w 0x2408083750df1 0x257c420881b0b82 0x8d405b8747093e 0x40c2e080088203) (w 0xbfc244872886eb 0x9dc4a8881f0d82 0x1aa41908709034e 0x4140798375101a)))))))) (q (q (q (q (q (q (q (w 0x210411a80cd0202 0x2dc3a384a112be 0xbfc24487368203 0x9dc4a8881f0d86) (w 0x1f7c37c86ab034e 0xc8406680fd01d2 0x4040a6832502fe 0x127c4af8841016e)) (q (w 0xd6c26c40b78e8e 0x75c0e787fc8203 0x73e13b8524820b 0x75e4208177016d) (w 0x8d61ed883507bd 0x1d421bac5c5049d 0x149615c82c50aa6 0xd0a2e0c3a10991))) (q (q (w 0x178e22384151062 0x75c2f183910469 0xdcc22441d792be 0x75c2508724846b) (w 0x11bc22341d78e8e 0xa9c12382ec8bc7 0x21040bc81d68bdf 0x109c20e40b7816e)) (q (w 0xc003810883af 0x194e0eb84768c83 0x2dc399849f0e8d 0x1a460e5824e816f) (w 0x1aa625f848d0f91 0x1f02361c3f9097d 0xdcc1b246ed86a6 0x1be6261852286cb)))) (q (q (q (w 0x1b0238dc0770b4d 0x1cbe38486d70252 0x1c5437181290d99 0x1cde41185ae8e63) (w 0x16042de477585fe 0x11c4424421b8436 0x1e9628a850088e3 0xf9c39247cd8442)) (q (w 0xd8c19f841e8fa7 0x30414147df8892 0xf361c283cc8507 0x1bfa24dc8530935) (w 0xe0443747f98986 0xf0428c4387870e 0xff41a145198ace 0xc642b343fb87f6))) (q (q (w 0x200e01781188acf 0x107c45d800506c5 0x203627684da86c7 0x15aa40dc2b50891) (w 0x13ca3c2c4c30f0a 0x1164357481f86ee 0x11543a4445988a6 0x1aaa22cc4590d6e)) (q (w 0x242a355c72d08c6 0x1cb625f885306ee 0x1cd2141c2970505 0x222a22cc4590d56) (w 0x107a355c44306e6 0xde401a44298852 0x208e0c188da8e6b 0x209e22183730aa5))))) (q (q (q (q (w 0x1e7c34481a90db9 0x11c605f84708f3f 0x2262418c57111ed 0x15b433c48358952) (w 0x210625289288cf3 0x1e6243fc4af113d 0x12b447747998952 0x223e0c1888e9133)) (q (w 0x2462164c56d0591 0x128c4a2489f895a 0x1a06253868091b7 0x19b23bec56d0ef9) (w 0x15c43d6466d867a 0x10962b884248f5b 0x219224fc49f115d 0x15bc3154865894e))) (q (q (w 0x22be2b888d88c57 0x184a3bac5710ee9 0xbf433b44a5894a 0x13c23983a68c27) (w 0xc0028156809f 0x11ce18787ac82af 0x16ca46cc4c3099d 0x135c0f548ef873a)) (q (w 0xecc1d241eb8052 0x136c46784f289af 0xc1d0857a89b7 0xdee1bd803689e7) (w 0x17922bdc52b0eb9 0x10b429d45e58b5a 0x49c09285828a77 0x49e2ec8522824b)))) (q (q (q (w 0x19ce2b686730cf1 0xf7247bc181097d 0x4a4362482f905e 0x7542c5490b8276) (w 0x1bd410a87008b17 0x24a62b9877e9233 0x2516098813b0d75 0x254625384a90dad)) (q (w 0x1c2a4a9c12b0d7d 0x257e35386d501aa 0x258e0c5818f0d29 0x19412887910f31) (w 0xdd61ba85ae8f23 0x8ba4b4c0e30555 0x25b6129824f007a 0x1e92411c1291045))) (q (q (w 0x63419a47a58446 0x9d4156496f857e 0x7c414781c084eb 0x984032876692e3) (w 0x73e20681ce8ecf 0x1cb62a7872d0aa5 0x1d6a0ffc1ff04d1 0x63436f49738aea)) (q (w 0xb043e349758d62 0x25de0d984be8f8f 0x25e609d806502dd 0x1e424bdc5710ac1) (w 0xc243414791842a 0x25f601e821e8d07 0x94a1d1c3a30a0d 0x21ea4bec24f12fa)))))) (q (q (q (q (q (w 0x4c0ed487b88be 0x260602e83dc92ff 0x13e23f5c0810fd5 0xe7c49d49839042) (w 0x261e09b8578930b 0x143a0efc1df1019 0xb742a7450f8b56 0x203649a85ae8b57)) (q (w 0x24d625181951149 0x262625f848d07f5 0x15e2336c3f10cd9 0x82c12c498b81be) (w 0x14d24c7c05d131b 0x16d42bf44238846 0x16d629488de8a6b 0x188a181c3030afd))) (q (q (w 0xdac27448df84ee 0x154a4c8c4cf09a6 0x4cc4c3499389d6 0x262a4cac57f130f) (w 0x85439b498b81b2 0x148c21185268e6f 0x131429785228847 0x1602297c6350382)) (q (w 0x93a4cbc07100d6 0x15dc49a4999841a 0x206402685b2926b 0x90c281499b8a0e) (w 0x854176499d8476 0x26862618526933f 0x4724d1c0eb0011 0xf8449449a5805e)))) (q (q (q (w 0x22e645c85109253 0x14624d3c3ab0a21 0xae42a945198a72 0x21f431d84fc9353) (w 0x18fc4c849ab8986 0x6f425f49ad8b0a 0x26c623c8342935f 0x12fa4d9c0770f31)) (q (w 0x24fa4dac3f90376 0xc9439549b7932e 0x26e603482508e57 0x4fa4ddc2c10d79) (w 0x158209fc0010b2a 0xaec49f833b075a 0x26f62c0893e8b2b 0x114422683e90bf9))) (q (q (w 0x9961328338937f 0x21dc31349c1857a 0x1794188487781c6 0x145e28b85028623) (w 0x154a2f2c2bb0afd 0x27161a189c389de 0x227a28bc2230a2d 0x1f4c34d49c780ba)) (q (w 0x272603884748fa7 0x1a924e5c0670b4d 0x5c2146c80b051a 0x273606a880b80ee) (w 0x1f422d5c5390b55 0xb0434547d183aa 0xc3c3ae49cf8d3a 0x4ac39e49d18d9a))))) (q (q (q (q (w 0x4ec45049d38d9a 0x1634124879893ab 0xbfc3c788af101a 0xb0445249d78276) (w 0x26fa452c6e50da6 0xeb432549bf8b0a 0x11aa2adc55b0abe 0x21f43bf861d0752)) (q (w 0x276609d86f48c97 0x1e42063c0c7022d 0xb5c016479184c2 0x39e2c980e6805b) (w 0xfba2c9c57113ad 0x228c23443ef8c1a 0x6a4343460d88d6 0xf42c048a38342))) (q (q (w 0x26ee4dd86ce93af 0x276e37b82c10e4d 0x13b616f84ed0a99 0x153613b840d0a4d) (w 0x184e2bb81a10c25 0x17da4e2c5a91389 0x85417945f7880e 0x4e41c5846c85e7)) (q (w 0x277e0ea88d893bb 0x27860c481930d0d 0x1b3c37281290fd9 0x1d524f1c7170ebe) (w 0x1b9a4f2c715042a 0x1a224f3c7190f32 0x1b520cfc9e1033e 0x21c24f0c70900ee)))) (q (q (q (w 0x61436349e98312 0x27b60d386b493d7 0x27be0ca81a70d45 0x27c638a89b30e79) (w 0x27ce258876b096d 0x6960c981a50d45 0x694344818f0d09 0x58c21780c8831f)) (q (w 0x6961ce89048193 0x1cba217c81909e5 0x20660b8816d00ee 0x1d024f3c9e70e81) (w 0x1a324fac7190276 0x5b403286930276 0x278c3ab49f782e2 0x22f44c287be93c7))) (q (q (w 0x240c3c3881f113a 0x151a1adc4db06b6 0x4ec38e44db8ef6 0x5c40b6807713c2) (w 0x1e1e01481e88a8f 0x1b123dfc10506e9 0x1cca40fc8710eda 0xda22ac6b508aa)) (q (w 0x261604d809f06f2 0xdea027c3b5009d 0x129c1e6437b8412 0x127624e8936879b) (w 0x27724f0c4a313d1 0x128443d49dd8952 0x21ee0db89888943 0x1d9a255c4ab1399))))))) (q (q (q (q (q (q (w 0x128c46a47678322 0x1c6e257871a8947 0x157a250c5730941 0x12a44bc48d58ade) (w 0x1f1e2ba87c692f3 0x1652306c4a70c19 0x8fc0e445958ae2 0x1b8c0c186cc847f)) (q (w 0x1c2c229870e939b 0x1a544f586dc8e17 0x1cd4090419f833e 0x273435a4121897e) (w 0x25540fe835a8e6b 0xbba0fec9030e46 0x240e182835b8252 0x1d1a4e6c7fb07f5))) (q (q (w 0x27a63ad873308a6 0x1f82385c70b0e2d 0x69c35349eb81fe 0x27ee19286e293f3) (w 0xbfc33c49fd832a 0x19c43ae87150cf3 0x1f524ffc31d0ef6 0x1f448d47d586a2)) (q (w 0x3140db81169237 0x280e01784969403 0x114c502c4470e65 0xbec4de87be940f) (w 0xbcc17882870152 0x16bc2c7875513ca 0x246a179c7150276 0x1c434d82f31252)))) (q (q (q (w 0x27543cd89790e4a 0x1c54379873d13e2 0x1efe3c7858d0072 0xbf430982491019) (w 0x122439886cd02de 0x163419286e30f7e 0x27fc38a86f30f1e 0x20d2309c74f063a)) (q (w 0x192c17984f5071a 0x1e6c09d807100d6 0xc9437189f113aa 0x163405287150e7a) (w 0x281a179c78f0bf6 0x1dac4f489a30836 0x2425882f310c2 0x1d3c18e86f30c26))) (q (q (w 0x8941d142f393fa 0xbce19182f2844b 0x1aea1c6c1b702c5 0x1b7a1d1c1a1032a) (w 0x344eb44b1832a 0xbcc3ad46138382 0x1dae039886685e7 0x2442332c6650fdd)) (q (w 0x10344d0405180a2 0x1efe3ef84468f37 0x1a12132c2cd04c9 0x17da3efc1a9034e) (w 0x12b437145f78822 0x244619284ad8e66 0x246e1ce88ff10b5 0x112420a83591071))))) (q (q (q (q (w 0x2dc4888107088e 0x1c72395c72b1073 0xc944a886db095e 0x1cac083844906ba) (w 0x41c49e472b9072 0x244623e80b69073 0x12be37184af0e49 0x24a639d84a70e41)) (q (w 0x254639e84a70e49 0x267a4bcc4a70d25 0x12a437149a18f5e 0x1f0405b44a98e7a) (w 0x27ac39580089347 0xd0a395c4a9095a 0x12b405b87c9107a 0x11e423d872b073e))) (q (q (w 0x462395c4af016e 0x1cac254442b8856 0x20f647c84008e57 0x1bba491c9230011) (w 0x1a3a253c6eb094e 0x1f9c2a746eb92f2 0x25e620a87c88ddf 0x1f8a395c3250e55)) (q (w 0x24c41a145df8bbe 0x2dc257847908f6 0x12bc3dc80b688f7 0x11ee25484ad08f6) (w 0x212a254c3510f81 0x227442544ad8a76 0x1f24257c427085a 0x7543d1453b87ea)))) (q (q (q (w 0x26f60ce86849263 0x1cac05b89770519 0x68c34349d788f6 0x21c0bf49f18332) (w 0x1c0c498874e93fb 0x14ac4e887ac9263 0x6bc0c089ff8eba 0x2dc23d81b3051a)) (q (w 0x1d6c05b84bf0e56 0x6744ff49a39346 0x1a824ffc6cd0d36 0x22fc25f49bd937a) (w 0x1122503c0b708f6 0x282623d835702ee 0x1fcc03485cf0e11 0x213c1908327094e))) (q (q (w 0x6d437581810e56 0x282449480b708f6 0x11ec4bb84bf10a2 0x2dc4d187c313ae) (w 0x173e0bc83dc894f 0x11ec2538351105d 0x215c39989a3016e 0x27442bd855e894f)) (q (w 0xce42f587db0eba 0x5dc11a45698ad2 0x1d6c416856882ef 0x6d40d78181064e) (w 0x2dc23d81b3051a 0x12fc25389110e56 0x24c437944a7816e 0x1af43f686f48ad3)))))) (q (q (q (q (q (w 0x5dc42145eb8e02 0x11ec4a8847d11e6 0x5de2538855016e 0x243c503891f1089) (w 0x215c399847b02ee 0x210c1b985ce8dd7 0x1bac23e847b11e6 0x12fc2538177016e)) (q (w 0x27fc3ad4177816e 0x5dc05b895107f2 0x1244086872b051a 0x25440bb80b707ea) (w 0x129e21387c8821b 0x11ec08686b5116a 0x1ef44a88177016e 0x25440bb80b7097a))) (q (q (w 0x53c004410d90b2 0xc9c080414b8296 0x14ec05b414f8992 0x21640bb8951021a) (w 0x1a6c0ce8472821b 0x11e423f83fb0d9a 0xb042bd8177016e 0x43439587030eb6)) (q (w 0x43405b847d0eba 0x11f447c884288e7 0x43423980b702ee 0x4361908714816f) (w 0x22d20bbc35f102d 0xa640654473884e 0x26f223dc119023e 0x7c224453b93e2)))) (q (q (q (w 0x61c343457b8046 0x4ec23445cf8322 0x258c36e4687816e 0x1d120c7c18f0d5e) (w 0x6a434746eb832a 0x65436d468f8e3e 0x1bae37586e08e57 0x12623e1c1a70d65)) (q (w 0x1a5219ec33d067e 0x1f7e3ef86af0346 0x218449a87db0a7d 0x95229fc0b710fa) (w 0x170e05b81d50b86 0x21fa395c72b0e71 0x167605b83e70b3a 0x1e5a3f6c3fd135d))) (q (q (w 0x1f0c3a2479786b2 0x1b1c0c386dc8f87 0x3b408c43a38746 0x68436247f3818a) (w 0x21164a282ee905f 0x2dc1e983850ea9 0x21462b8875c909f 0x1c0a42ac4271115)) (q (w 0x58a42bc74f03aa 0x6d425f41118222 0x674344416387fa 0x65437241b58d76) (w 0x65436943fd8e92 0x2dc43148598dfa 0x6d62e781b490c7 0xd8e445885506c5))))) (q (q (q (q (w 0x5b22e7c8250e4d 0x2dc0b8416d816e 0x10e605b843882e3 0x12da25dc0b70975) (w 0x2dc0b744b7816e 0x5ce05b817282df 0x11a2235c0b708d5 0x2dc2334469816e)) (q (w 0x12e605b84b888cf 0x10f225ac0b70969 0x2dc21f443d816e 0x10ee05b843a887f) (w 0xf3a236c0b708d9 0x2dc1e843cf816e 0xf4e05b83d287a3 0x21822d3c0b70b4d))) (q (q (w 0x2dc3be4825816e 0x215605b88708efb 0x22122fac0b70be9 0x2dc3bd4861816e) (w 0x16be05b85ae8ef7 0x21f233ec0b70cf9 0x2dc3c74871816e 0x15ae05b856a8f1f)) (q (w 0x220a43ac0b710e9 0x2dc450487d816e 0x18ae05b862a9107 0x22ba322c0b70c89) (w 0x2dc3c04885816e 0x1dd605b87748f03 0x1e12445c0b7126d 0x2dc47d4785816e)))) (q (q (q (w 0x1dfe05b877e9143 0x19ca33dc0b70cf5 0x2dc3114673816e 0x208e05b88228c47) (w 0x1cda3e3c0b70f8d 0x2dc33b4737816e 0x22be05b89aa8cef 0x22921bac0b706e9)) (q (w 0x2dc3e848a5816e 0x192e05b864a8fa3 0x1d9a406c0b71019 0x2dc4e54767816e) (w 0x244605b89f291f7 0x237a2c9c0b70b25 0x2dc40f48df816e 0x24a605b89f6903f))) (q (q (w 0x206226dc0b709b5 0x2dc2a34819816e 0xbce05b82f28a8f 0x2752332c0b70cc9) (w 0x2dc4054931816e 0xd8e4218362816f 0x162e06b82bf0b15 0x10fa405c6190879)) (q (w 0x641be49378f9e 0x187423440238046 0x1db44a949518b3e 0x19c0b8476d82da) (w 0x1de63bc84b892a7 0x17f24b1c47d11b9 0xb82230c45d08c2 0xc8c37949a38536))))))))) (q (q (q (q (q (q (q (q (w 0x25643b2816e9357 0x1f41ee47658252 0x272e03b83d0937b 0x153c15b831d0505) (w 0x27561f184b88507 0x5ba278c23509e1 0x33c2c149d78252 0x93e0f8824e93e3)) (q (w 0x10400981f1045d 0x5bc1298251014e 0xa2c3c585c502e2 0x8be20d8872814f) (w 0x17cc19c80a7066d 0xdcc44b8282814f 0xb6c22484470aa6 0xaec17c83328507))) (q (q (w 0x83410985810382 0x94c12881cd03a6 0x12d2145c5f30b8a 0x15cc229878f0c5a) (w 0x27ce3c585ae912f 0x2cc08c49f782e6 0x281e3ed887093ff 0x21f2504c1630921)) (q (w 0x252c3144a0b842a 0x283620688629297 0x11b2507c40d08cd 0x177c0e74a11881a) (w 0xbc16d811e839f 0x1ad4381869b037a 0x223c337887f019a 0xe922efc7c102da)))) (q (q (q (w 0xc9c379488f876a 0xb6c19281be9427 0x285e2bb8746942b 0x214450b847d1175) (w 0x12a64288a170952 0x12a419f84af12e5 0x21443dd8a168953 0x286616f81be895f)) (q (w 0x1cf250dc54b12e5 0x22c250ec733081a 0x134c0f9843f0026 0x196c1c587830c32) (w 0x130c29086450cb2 0x1ccc39e87550e9e 0x29450d8529143a 0x22341b2800906ce))) (q (q (w 0x19d41d383451112 0x123c105853d00a2 0x12a44b984af142e 0x1bb433a41f390a2) (w 0x12bc50b848f03e6 0x15243d441f390a2 0x32c27781c9023a 0x8c00f80190b56)) (q (w 0x5e42e981bf000a 0x25cc42883dd04ae 0x5e649381be8047 0x5e40d9832505c1) (w 0x6fa0bcc1c30446 0x72411482df0642 0x28640e4417982f2 0x14e40bc8221064e))))) (q (q (q (q (w 0x8c1b9854b0aa6 0x12fc02889730f82 0x7cc428848b0926 0x214450b87bb142e) (w 0x19d41b987c08047 0x285c24789730aa6 0x264c263417990a2 0x5e428a85010f82)) (q (w 0x21444b98a170046 0x4c417e81ce8047 0x7244e187c082f3 0x285c42889730046) (w 0x8e42889731266 0x17543e2898104a5 0x1bcc41681d50556 0x13ac1b9874f011e))) (q (q (w 0x6fc38180d70a96 0x14e416e82d50d6a 0x8c15c84bf12e6 0x123c1a184a90e66) (w 0x214450b84930916 0x1bcc2eb880e811f 0xdfc21f883b0c36 0xd4c252874f143a)) (q (w 0x6fc1be80d7068a 0x81410387030d6a 0x23c0e482d905be 0x12a4399873d0686) (w 0x123c24584bf12e6 0xae44288a170926 0x2544337408f8046 0xb840d986e313a6)))) (q (q (q (w 0x1b3439e81810e06 0x1ccc50e8a15039f 0x8c04781c70386 0x12a442884bf0926) (w 0x1c52011ca1712e6 0x122c428408f84ee 0x8c1fa83f10686 0x11f450b4023942e)) (q (w 0xb742aa41f390a2 0x8e0f98022840f 0x11a20f9c7cf0875 0x8862cf861d143a) (w 0x1ad439e873310be 0x604371812b0952 0x1cf425f87ed02c6 0x123c24983430d9a))) (q (q (w 0x214450b847d0916 0xbc2011c4af0046 0x1c0a114c2390462 0xc9438142398646) (w 0xb660c684aa85ab 0x10fa16ec0230e49 0x1dc4d542df881a 0xe9e0b187c08717)) (q (w 0x259419281fb03cd 0xddc1b884dd064e 0xf440348a1287e3 0xc5618a81c8894b) (w 0x12a619381d50de5 0x12ae30b86090949 0x12be0bf83270125 0x32c0598005000e)))))) (q (q (q (q (q (w 0x1ad408c811f0532 0x12ac21f80cd01ae 0x8c25e8379143a 0x11f4249848b0f82) (w 0x285c1d3869b0e66 0x287421f40b390a2 0x35c25286070c2a 0x11f405989770d6a)) (q (w 0x285c1d3869b0e66 0x8140e740b390a2 0x73e50b84bf06fa 0x94065c0cb0231) (w 0x7ec17083f1000a 0x73c25e837909ba 0x152c2a98539143a 0xd141a4874f09d6))) (q (q (w 0x1f044b987030166 0x1ccc23e84930916 0x2ce1928851142e 0xc94379858b0e05) (w 0x73e3a784e1064e 0x285c247847d1135 0x158c263802310a2 0x25dc35a81cf0a96)) (q (w 0x1ccc50b80b307c2 0x21d2170c85112e6 0xb843aa83850986 0x1d3c0e7854b0a52) (w 0x1ad4399873d12e6 0x287405983e112ee 0x73e4288a1708fa 0xc9438a81790e05)))) (q (q (q (w 0x13ac2a585290642 0x11f439e8973039e 0x1f0439984930d9a 0xca0bcca1710a2) (w 0xdf426e82050036 0xd243a784eb0aa6 0xf844bb8179068a 0x1f044b983a70166)) (q (w 0x2ce3998a1710a2 0x274c0c382210bbd 0x25cc39980b30dc6 0x124c366847d0e7a) (w 0xf42059c851142e 0xe0403985f907de 0x1874304846b0c1a 0x6fc2cf85a3012e))) (q (q (w 0x111c066811302da 0xd9c2bb84030812 0xdcc2a983450e7a 0x12fc0c0848b1176) (w 0x25cc05987c111ba 0x124c23e86e313a6 0x1d5204bc851142e 0x195c29084c31136)) (q (w 0x274c04b84690c3e 0x124c39e848f0dc6 0x14a445e84c70e9e 0x22ec1b9854b0ac6) (w 0x1f04245847d0046 0x21444b980b3142e 0xf4c10585048047 0x1bcc416806904a2))))) (q (q (q (q (w 0x14842618755064e 0x187c2e286090cae 0x25e34d86250c42 0x1cf404b888b0219) (w 0x131c3a784930d9a 0x158c2948345117a 0x11f445d83730a96 0x25cc05987c10916)) (q (w 0x214450b8023074e 0x25c20188be812f 0x2cc46e84bf0046 0x214450b87c108fa) (w 0x1dec46b402385ba 0x2ce3bd85e8812f 0x5e60118113866a 0x8c38786330d8d))) (q (q (w 0x207c3b6870c839f 0xb760c6885e8443 0x21c2170c619087d 0xf2c21f43818b0e) (w 0x1bca1f7c46d02e6 0x8c3c743f1863e 0x5b4234c58d0813 0x32a255c0cd094b)) (q (w 0x13542a540cb867e 0x7140e38268897b 0x152c4d1855284d3 0x13be410856a89a7) (w 0x26ba282c1b30f79 0xe444a3452187f2 0x15263c483db07ba 0x1f02140c0c10501)))) (q (q (q (w 0x14a437c45558fda 0x14660e385188ac7 0x26422c3c1f70c79 0x182c3c742a18542) (w 0x175616081128b17 0x15822efc08307b9 0x11442fe4561940e 0x15bc3bf4607889a)) (q (w 0x185e01186768adf 0x158230dc80b0f1d 0x14ac33d456185fe 0x1886261874e8c3f) (w 0x26400c81150065 0xdf426e83dd03f6 0x13ac1a984bf0aa6 0xce0c386328033))) (q (q (w 0x72208ac3130629 0x21c20fdc2d305ae 0x13bc27e43158046 0x13be160871686fb) (w 0x1afa312c023012d 0x18ce35d86c5106a 0x18f639e813b0e29 0x1b8a322c27710f9)) (q (w 0x240a32cc78b02e2 0x1f2c47a465b8f66 0x26540b7466f9012 0x37c15d82bd05f6) (w 0x169c04b86770f16 0x15fa33ac0230b5e 0x5ac4c582ef05f2 0x17d44c385e48cf7))))))) (q (q (q (q (q (q (w 0x163c136867b1106 0x1cc2f2c0230b5e 0x19d417d82bd00da 0x1dec2f483370672) (w 0xb9419a46758046 0x8c0f781f5054e 0x1bb61ce899a8cf7 0x200a1dcc3b30771)) (q (w 0x12341ff46f9836e 0x12361ce876087ff 0x26608e80990235 0x227a3b6c07707a5) (w 0x1b723e5c0e3126e 0x1f3e4f786af031a 0xb7a36cc6d90e85 0x16a43e442df8692))) (q (q (w 0x115622a87469007 0x153a405c9d1066d 0xe6c28144298852 0x1f4e3e987468737) (w 0x170639185c10cd5 0x1c6436889d70dcd 0x207e4f98798901f 0xf7241ac2db0aa5)) (q (w 0x21521d9c3df0766 0x1e1c44a465b8cb6 0x147c46a41e983d2 0x18743ed82ef0d0e) (w 0x1e6409d859f0bba 0x1d8c2f483348a3f 0x114c25b46878046 0x174e4de85d28f0f)))) (q (q (q (w 0x623ccc4890745 0x15c447a401987ea 0x15ce2b982f29077 0x2062132c57504c9) (w 0x5942a3457582ca 0x16760c9859c8a8f 0x32a3b2c1870ec9 0x15c433740cb86f2)) (q (w 0x174e00185d28cdf 0x202a1ffc33f07fd 0x15dc29f480b8046 0x165619585948a7f) (w 0x15ca40cc023066d 0x15b430f45738a7a 0x15862b885608adb 0xa0a1ffc34107fd))) (q (q (w 0x1da40b7428381f2 0x1bca2b8c06504c2 0xb04369461f80ee 0x1d841de83da8ed3) (w 0x1a6034869a877b 0x2146023804b11fd 0x1c2243ac9f90e1d 0x21f636b871d0276)) (q (w 0x1bd2445c7690dc9 0xb043ad44ef89de 0x16340b7488d8e06 0x226e160883a912b) (w 0x1c92458c1b70fe5 0x235637188bf80ee 0x1c6246bc0ed0185 0xc3e3d786bf061e))))) (q (q (q (q (w 0x8fe27f823f0a0d 0x1a5211ec23d0a05 0x1a5645186c7033a 0x228e01581b10231) (w 0x19da42ac0e310a9 0x8b410e48f5905a 0x87617782ed0082 0x211635d82fd1089)) (q (w 0x210a0adc36d02b5 0xffc1fd436d8fda 0x1ec43f143ff897e 0x1b0e36181b48f63) (w 0x4623f6c3270dc5 0x1afa08cc11f0532 0x242c386812b128a 0xa6617e86c08257))) (q (q (w 0x1082356c2bf0d59 0x276437d48ff817a 0x1a6c0c880a69217 0x1b32493c0231056) (w 0x1d3a49bc6e3030e 0x1ccc39e87550f36 0x12e40ad84b6928b 0x17a43148337066a)) (q (w 0xbf42cf87630b32 0x1a742aa8748928f 0x6640ce81a10d6e 0x112c4cc857e8d6f) (w 0x170a4a8c2bb057a 0x9d24b9c21300de 0xeb427b427581ba 0x68435743a98752)))) (q (q (q (w 0x66436343ad8d42 0x1c421d6c3ad034e 0x1c02357c7130986 0x114c3c047018ff2) (w 0x260610a878c8ff3 0xf4a4c8c0230b5d 0x16f410f43d38c16 0x23604686f2843f)) (q (w 0x1b8a2dec3f91055 0x25024c9c69b0322 0x3bc0bf49998742 0x4ec236499b80fe) (w 0x19405349a3881a 0x1e6c37049af84c2 0x1b8a36dc6df0db6 0x25a3cdc69b00ca))) (q (q (w 0x6543a349bd905a 0x26be4d785ae9387 0x3d415b80050ddd 0xd0a377c31d05b6) (w 0x4744b2854f0862 0x3d408ec1e90766 0x794010832305b6 0x1bbc00d802903c2)) (q (w 0xece3ba875c83d3 0x1ad2218c31d0e29 0xb76371863d05ba 0x7a401184551049) (w 0x20fc4ca885e8ddf 0x1ad4371825f04ba 0x27662d785f30cee 0x1ad2377c6ef0e8d)))))) (q (q (q (q (q (w 0x194637187470ca2 0x22c48d88e302ad 0x13ac18e835f102e 0x55e44984c91242) (w 0x1b8c22a863d0ca1 0x246e19287ce8ca3 0x164c36684950eb9 0x1b8c34d879b0eca)) (q (w 0x1bcc41687150e7a 0xfe43e483231326 0x55c18e83250046 0x1f3c328873293df) (w 0x8c1f089ef03d2 0x55c41c831d064a 0x103406a81f28ca3 0x1cf437186b505ba))) (q (q (w 0x1ccc19281e908aa 0x55e0ab8839063a 0x12442168901037d 0xe4c3f58343097e) (w 0x1324192865102ae 0xd7c490889309d6 0xa400d811c82af 0xc8c15b802103c2)) (q (w 0x1f9c16d80f502ae 0x6e00282db0a9e 0x24a4010c1bb1311 0x1024441858d0256) (w 0x27d442f40298046 0x158207ac6b90dce 0xbfc4ec411d8a12 0x8c204858d0016)))) (q (q (q (w 0xdfc2498632837f 0x276440182fd1112 0x16342fd81bf01ea 0x55c011800b0812) (w 0xc8c379801b0e66 0x257c01486d481eb 0xc8c379801b01ea 0x60435487348053)) (q (w 0x20e4192801b0052 0xcdc1b687348037 0x11f418740298046 0xcda014c47f0052) (w 0x11f423f830f036a 0x2041aa89b081eb 0x206379882d0b7a 0xc9401180b30051))) (q (q (w 0xc8c0ab866d0102 0xa641c831d0036 0x8c2d785f301e9 0x55c3368081064a) (w 0x20e418e801b0646 0x7c402401b8052 0x6c41c86ee8053 0x2040f4891a8103)) (q (w 0xb4c063401b8036 0x2ce4e684be8103 0xe8c1fc88f70745 0x14402940c7836a) (w 0x1f441b839500ae 0xd1402e87ca80a3 0x50c03c817e80a7 0x110a07ac1ad00af))))) (q (q (q (q (w 0x20fc4ca4157897a 0x78637681a4837f 0x18b44ea84611049 0xb2c04b41e98f1e) (w 0x2ac236409784be 0x1e3c2fd81351106 0x240c3d989d683e7 0x103c06d83ee85a7)) (q (w 0xcde0d0877e85bb 0x17521c9c9f108c1 0x116c41243958d06 0xfac1f481c10676) (w 0x17a4164826504c6 0xb9c2fa433b8ef6 0x44e01188830226 0x17e4139840b0a4d))) (q (q (w 0x22e432386490af2 0x4411b81f70a22 0x9541ba836b007e 0x1e0c2d785c511b2) (w 0xeac43886550ad6 0x15b2139c4c306fa 0x162c1e643ab8a12 0x20f44b18400879b)) (q (w 0xd2c1e843e98776 0x1134233886700ea 0x255a1a5c4510966 0xf8c25a43eb92a2) (w 0x119c1e284b487df 0x18642fd834b0872 0x1dec3c786290c16 0x16c436434b8aee)))) (q (q (q (w 0xd0c1a885de8803 0x13042a6440b8f12 0x10e613b85ee881f 0x32a236c32f0662) (w 0x35c38144b381de 0x34c35a44b58d6a 0xa5e14b827e897b 0x19da288c8950f1d)) (q (w 0x8c38a8793126e 0x218c33888a68aef 0x162e011877b0c46 0x144601180770a21) (w 0x21ba06bc0d70d69 0x1a5a2d7c3e5027a 0x8dc28745bd8322 0x1a240c686848bab))) (q (q (w 0x68c0c886a28bbf 0x4d416e41a38bbe 0xd1e1a383ce85bb 0x7d413b82bb0439) (w 0xf9c3bc8952843b 0x1ec43c43cf8046 0x1a6034872487cf 0xcca19cc0230671)) (q (w 0x8c25d43338046 0x12de01184b68977 0x15022a2c0230a89 0x8c2a145418046) (w 0x1576011855c8a87 0x157a25cc0230971 0x8c19a455f8046 0x169e01185a6866b)))))))) (q (q (q (q (q (q (q (w 0x17d22efc0231049 0x8c43045ef8046 0x17e6011877a8beb 0x15aa319c0230cf9) (w 0x8c432456b8046 0x192601186808c8f 0x16fa328c023107d 0x8c3c045bf8046)) (q (w 0x19de01189588cdb 0x228233ec0230f09 0x8c3bf46818046 0x128e01184a28d07) (w 0x25ba311c0230c45 0x8c39b46898046 0x1ae601188ae8d47 0x22921bac02306e9))) (q (q (w 0x8c3f746ef8046 0x1de601187d08e6f 0x1c6a2adc0230ab5 0x8c325471b8046) (w 0x1dee011880c8c97 0x1d9a3bfc0231381 0x8c47d47678046 0x1e1601189108f03)) (q (w 0x237a3c7c0230fc9 0x8c26d47b38046 0x1996011866489b7 0x24c2179c02305e5) (w 0x8c2ce47cb8046 0x170e01185c28b3b 0x27523e8c02310c5 0x8c05347e58046)))) (q (q (q (w 0x1f9e0118a0c814f 0xca145c0230515 0x8c3b240338046 0x191601186448ecb) (w 0x1e1a1bec02306f9 0x8c4fb47878046 0x186e011861a8fdf 0x15c21c0c0230701)) (q (w 0x8c47a45718046 0x20360118a0a9007 0x251a40fc023103d 0x8c4b948258046) (w 0x25e0118096906f 0x26f241ec023135d 0x8c0f4483f8046 0x6fe01181be83d3))) (q (q (w 0xcda0f9c02303e5 0x8c1ca43378046 0xcee011833a872b 0x9ca3fcc0230ff1) (w 0x8c1e642738046 0x217e01188ec879b 0x1c52011c02307dd 0xafc0bc43ef8f26)) (q (w 0x15ac261898290c3 0x219617f855c90c7 0x21b6389867d0e21 0x9c44cf82910701) (w 0x1fda148c9910b1e 0x198421147f780ba 0x21c613b85ee90df 0x1ad43818879857e))))) (q (q (q (q (w 0x203613b880c9107 0x18ca444c5550d15 0x210642088958c2a 0x12ea450c03f1421) (w 0x66c37e48a58c52 0x66e24b87c10d7a 0x60c34581630da5 0x1bf424986bd032e)) (q (w 0x58e352819b034e 0x6840ce88890df9 0x6a437e418382c6 0x66e0c186bd0926) (w 0x22c402b87970011 0x220cec02f01e6 0x1a9602b86f9018a 0x152c4b285650221))) (q (q (w 0xf841bb88970e0a 0x258403c8055013a 0x124c37e87b50d4a 0x125c0ce8733005e) (w 0x3bc0b086f88223 0x216424b81111336 0x1af4249819b0d16 0x4460c081630306)) (q (w 0xc6a0b0c1ff0135 0xae431241638482 0x1adc36741838aa6 0x67624783428337) (w 0xc6e35f81a10e1d 0x198431f82a10845 0xaec15e85ad0b0a 0x159612f89ac8543)))) (q (q (q (w 0x73a330c2fd0f65 0x17b419a41cf8b4a 0x12e22f6c2c10a86 0x25fc153468b8c52) (w 0x43c42046a58552 0x2642087c8090d5a 0x35c08786ad8bae 0x1ad443a82d50e66)) (q (w 0x35e24987cf0912 0x124c06b83210f9d 0x15c06685ee81af 0x43e20f844680af) (w 0xcbc21c46b78fea 0x26442eb858f0516 0xc9c0bf86f300ba 0x1fd435b80a50282))) (q (q (w 0x60415f827700ae 0x1f7c190887505aa 0x122406b87cf0d6a 0x14ea02bc493092a) (w 0x15c39a83ad074e 0x25dc259800880af 0x35e2458181033a 0x32a1d3c08f0bdd)) (q (w 0x125600383a7019a 0x1ade07489ff095d 0x44424a80d7000a 0xc843de82b905ae) (w 0x6744bb80310162 0x122c02b81810392 0xb041d340318d2a 0xa6c14e812081af)))))) (q (q (q (q (q (w 0x35c0cd4121838a 0x4640788111019a 0x122c0ce897706f2 0x60402b86950062) (w 0x4640778121040e 0x25dc1bb818106f2 0x1a54018848b033a 0x22018c32100ae)) (q (w 0x12ca06bc1c70d6e 0x4143884119800a 0x9bc13b82790556 0x13744c885ef0bae) (w 0x44419386f303ce 0xe406580cd01e2 0xc8408c80d7000e 0xdc41bc80b10572))) (q (q (w 0x6744bb87bd06ee 0xc40e381c30456 0x1a5424580570302 0x155402b4031836a) (w 0x74c15640318062 0xc601883a28163 0x156a065c47d0f31 0x19c425c84b708ba)) (q (w 0xa5413f40d78c52 0x41632b863281e3 0x1c0c1f787b10939 0xcd2088c7150d9a) (w 0x1eac3c341198582 0x13942a141218232 0x676484879e8337 0x81e03e878907b1)))) (q (q (q (w 0x20e405e890907bd 0x604496879e8457 0x1b8c11580cd0b4e 0x242115c42700ba) (w 0x1942d342958646 0x8ae11583de80cb 0x1ffc12482c70671 0x7cc1be80710bd2)) (q (w 0x130c2d385f9012e 0xe7c1d086930d32 0xdfc34280090d2e 0x206c2e0406580ca) (w 0x8ac0d180651246 0x2f4371883901f2 0xa52032c9ab019a 0x8ac41c80650096))) (q (q (w 0x1704179874680cb 0xf741fc82b50852 0x1f41588839017a 0x24115839f00ca) (w 0x1322032c0bd1072 0x8ae00f84df102e 0x1f3c39a80210345 0x75e05e81d68347)) (q (w 0xb84204406580ca 0x19422081d6852b 0x75e416881880cb 0x9c00f846f07bd) (w 0x42e03280bd0216 0x96612c825b0c2d 0x42e05e810b0841 0xa6e0858441120d))))) (q (q (q (q (w 0x1d1c25c86590c61 0x70c3f48489033e 0x131c281886903ce 0x1bb44cc804910a2) (w 0xf8440b805d073a 0x7c3c4800910b6 0xa6c20a881710b6 0x110403280bd019a)) (q (w 0x7c00440498216 0x11041ef801f817a 0x64c0b8419f8216 0x64e34d87470f36) (w 0x1bcc204858d0dc6 0x3340cf82071282 0x67e08584150882 0x163406681930de5))) (q (q (w 0x8c410d41938812 0x1d5412284fd09ee 0x195c293827904ee 0x79e18a863b0c66) (w 0x154c38982b90225 0x1acc2318757063e 0x1abc2928808840f 0x81c26186b1063e)) (q (w 0xec0f386d90976 0x3dc0c785a7094a 0x17e431480cd0016 0x132439189910bae) (w 0xf841bb87030012 0x100c00f819307ba 0xd0c1bf8441017a 0xe7c49d84150722)))) (q (q (q (w 0x42c0328049033e 0x1e2400f83dc8093 0xe7c20a84410092 0xa6c371810b033e) (w 0x19616081128093 0x247a07bc97907b9 0xf741ef818f87ea 0x1240858441003e)) (q (w 0x110425385d2803f 0x64e0858049003e 0x2244a0818f07b9 0x1104024801f0326) (w 0x25dc084401f8216 0x3dc20f4049817a 0x110425f8175084e 0x3de253801f017a))) (q (q (w 0x3dc024808b1009 0x7c19284a7003e 0x3de30888a48093 0x1d1a085c325003d) (w 0xf8407b41758092 0x42422c80290876 0x2f420180cd0e66 0x24e2014c10b0092)) (q (w 0x10a207bc01f0206 0xaac15c828d017a 0x16243818857019a 0x7c0858a130c66) (w 0x7c081810b029e 0x3de07b839f0742 0x22c012822b0fe1 0x4243208027003e))))))) (q (q (q (q (q (q (w 0x9607b80bd0216 0x1074321833f1095 0x9405e81750052 0xe74210402581ee) (w 0x9605e80f7004a 0x7c01280f30841 0xe7c49c4027817a 0x7c01280ef004e)) (q (w 0x5ec0be85b2804b 0x21240128027803e 0x127c3a34025817a 0x1ccc35a84090c32) (w 0x100c49c810301de 0x42c3818049003e 0x1f7c1fb891e8053 0x190422083df07ba))) (q (q (w 0x21c012810b0092 0x23fa012c01f0052 0x7e00f802501e6 0xa400f839f004d) (w 0x2642012c443003f 0x1ab415540278b8a 0xd04243841e8053 0x15e418083028093)) (q (w 0x9dc097812d0d46 0x22e0e681d3101a 0xe1c1e280e50879 0x18641f287d108d6) (w 0xf42077c4090bf6 0xa9431240f7868e 0x227400f89548213 0x20ec10e88308217)))) (q (q (q (w 0x1e0c2b5412d85fe 0x53e17e835a825f 0x4e6036813902dd 0x5d61c088b30bdd) (w 0x12620bdc68702d9 0x6a43e3417d8ff6 0x63e3ad87030d36 0x1408080ff045d)) (q (w 0x1d6c44d871481ff 0x5e20c9c75d0e06 0x1bc2bc419f911a 0x1044c5406f80ea) (w 0xc8437140758a22 0xb9438a807503cf 0xa1c225806f04aa 0xaac15387c70152))) (q (q (w 0x1c0c42b875b111a 0x1f1431985890e4a 0x432037c19f0ad6 0xc841f7420785ca) (w 0x514235873c8437 0xec10d81ad02fe 0x170c0068579007e 0x20fc3a78083040e)) (q (w 0x33405483150c3a 0x112c42b888d0556 0x18cc2c48569050e 0x1c0c12287c7033e) (w 0x1040b742078eb6 0x1b8c4c5899704aa 0xa1c225893f040e 0x16342b482ab0152))))) (q (q (q (q (w 0x67c3e385890f8a 0x215c319856b0812 0x22343ad8703048a 0x3344aa8732840f) (w 0x1c0c2d3889f0457 0x15fa117c4090b1a 0xaac153898b050e 0x97c117824b00d6)) (q (w 0x67c3e3858904ba 0x22343ad87030c66 0x6b44954207840e 0x7a404b8584845f) (w 0x5c44e4816c812f 0x4d4008834e83d3 0x129414a84510076 0xee20688410b4e))) (q (q (w 0xa1e19f84651175 0x15643db81ef0665 0x4fa146c50d0a16 0x17f44c380ad024a) (w 0xf2c1c181730fba 0xa3443184f7008a 0xa2400b84c30a62 0x169c1e48682802f)) (q (w 0x11f424487470062 0x149c39280170eba 0x100c066801f0d02 0xa1c39e84430892) (w 0xdcc15c88d9099a 0x152c2a7836709c2 0x1d3c3aa84c31096 0x18e418a86550c76)))) (q (q (q (w 0x26443c585f30c66 0xda42a040178dc6 0x119a018c4e3099a 0x103422b844f10ce) (w 0xaa42d0816c808b 0x49611a88c8815b 0x6e43f982050235 0x16444bd4173818a)) (q (w 0x1b8c49b89d102de 0xec428742878eba 0x2744143815d084a 0x7d42cf87db0b32) (w 0x202c366875d10d6 0x1b8c0b787630bd2 0x17a44058287046e 0x576371816f0ec6))) (q (q (w 0x2812143c3ef02f1 0x53c2f0858d0c4e 0x2fc05c8123126e 0x51c366814d0dc6) (w 0x1c0c0a9871504ee 0x163412489d68173 0x1b8c20485770ef6 0x24dc1f786cd0e2a)) (q (w 0x54c146c1230513 0x51e3798147029a 0x8b40fa861313ad 0xa1c2bb858d04e2) (w 0x102425286230ef6 0xfbc36687150dc6 0xdb434d414d926e 0xc8c05c41538e8e)))))) (q (q (q (q (q (w 0x6240c281528173 0x54e36686e30e6a 0x1d1a05cc0b9028d 0x12243ae414788fe) (w 0x9c624483ee8313 0x17cc38181930242 0x4863ad87870c62 0xa6e30d83c90cd9)) (q (w 0x1ad406a85a708aa 0xa763a381950e66 0x46c33982db0eb5 0x12240db875d05fe) (w 0x1774493814f0d9a 0x1bcc46a83151322 0x2d413586e30646 0x1c5400280070176))) (q (q (w 0x16743a342a5864a 0x19c169875d08fa 0x1b3419386e30e62 0x60434d87250e2a) (w 0x1d1c07183ce8553 0xaa40d581b90dc6 0x1c9434d811b0302 0x196c36642a98e06)) (q (w 0x196a15ac181036e 0x238c169c6cd02a6 0x9ac15a8117005e 0x1400380bb016a) (w 0x269440e42b58dc6 0x1b8c07182b50eba 0x2d413582a9064e 0x1c5400280070176)))) (q (q (q (w 0xaa613f82930e06 0x54c3ae8a03022d 0x38c05b82b50302 0x1c05d80b50dc6) (w 0x6c408d4117800a 0x1c05d80b5022e 0x1b3208bc725000a 0x1b8c0d5882b0cee)) (q (w 0x1a408d8181113e 0x17a42c681170d36 0xaa437985f90812 0xa94381827f0526) (w 0x1400380bb016a 0x1d6a034c7330e2a 0x1ad413585f50a9e 0xa4c39980690e06))) (q (q (w 0x45e19180b584fe 0x10242c682d913f5 0x1ad405a81170de6 0x2d6392873300d2) (w 0x1c08bc0bb088d 0x2d2149c0c1000a 0x1400380bb088e 0x7642c040b58182)) (q (w 0x38c44082ad12e2 0xc9c37182390177 0x19542c486f30a46 0x18cc4f282190422) (w 0x1d3c35c84c3062a 0x1d5438a826b014a 0x11dc1bf87331052 0xfba10cc0b90182))))) (q (q (q (q (w 0xa9635187750312 0x1c5419186f313ca 0x1d72154c8290eaa 0x1c54351827105fe) (w 0xb4c37142b58eaa 0x1d1c0ca812085a7 0xb4c471847f11e2 0x1c0c37180e30e2a)) (q (w 0x5ea090c7330552 0x9c40658731111a 0x4843ae84890a32 0x1bcc19386e301c6) (w 0x1c0c078827f056a 0x132413582190552 0x30405c80b51052 0x51a05ac2930e66))) (q (q (w 0x4863718153032a 0x23540a3c0e30b4d 0x65437142198dc6 0x1743a3889f04d7) (w 0x1b8c1eb85b30f92 0x100c20c843f068a 0x18642c680b908ee 0xf72138c6e301c6)) (q (w 0x11fc3dc8153138e 0x1fdc44f427f8dc6 0x9fc3a3826b0972 0xaa6371862d0b1a) (w 0x19c4405859510d5 0xc7c37985f90bd2 0x54c3a384b908a2 0x238c421875d0d9a)))) (q (q (q (w 0x101c21e862d103a 0x1b8c0718619087e 0x27a215ac7330e06 0xad4478835304fe) (w 0x38c30c858d087a 0x132439987030dc6 0xd14154427f873a 0x9c4381873304fe)) (q (w 0x1d1a138c7030e66 0x9fe1f087c90972 0x1a6a138c32104e1 0xfdc13f87470352) (w 0x9fe1a9885b0f92 0x140c182858f11c1 0x1b341e0875d0cba 0x238c1a1881d0a4e))) (q (q (w 0x1c0d2827f0982 0x11bc20c84030e2a 0x13ec2ac875c84ff 0x1ff436680430912) (w 0x8cc0e681d30116 0x1f14410879d1002 0x1a8c2b583810522 0x9fc3aa89e5101a)) (q (w 0x100c23785b300ba 0x1c5413b80b9014a 0x1426c40438de6 0x11dc1ea88290992) (w 0x2004218408b8172 0xf5404584df0396 0x1d5423b86f300ba 0x20a42b587c50992)))))))))) (q (q (q (q (q (w 0x14742af408b8172 0x120c3ae830f1342 0x1a4215ac7150902 0xd0c2a488cf105a) (w 0x19c43e285dd056a 0x17e42b5831506fa 0x2174379808b13ca 0x13243aa847706fe)) (q (w 0xad605c8829063a 0x26aa169c7310299 0x1d3c261837d13ca 0xb5e05c88290eaa) (w 0xc7416b83230569 0xad605c847706fe 0xb5e40e88e30f5d 0xf843e488970e8d))) (q (q (w 0xd4c47883dd0eb6 0x1c5404582d7067e 0x18a402180ff0e66 0x1d5426486a30bf2) (w 0x10e379871504ee 0x100c13f84c11295 0x1c0218829034a 0x10e38a82770172)) (q (w 0x174045c46f0b65 0x2e404540ff8172 0x9fe4c985a68117 0x38c045808501fe) (w 0xc9c37183230e06 0x2642042c41b0e66 0x1bcc371879b124e 0x216a045c321010a)))) (q (q (q (w 0xa52029c8ef00a6 0x100c07185a70f2a 0x1e2419086e30242 0x1c0c20d87330832) (w 0xdd2045c08b063a 0x131c42b81a513ca 0xc94381882b0086 0x22c04286f3000e)) (q (w 0x214379879b01ff 0x9e013879c85af 0x24216cc6f30eaa 0x20ac16c88ef01fe) (w 0x1bcc05c8007000a 0xb5c0458715010a 0x5bc070898681ff 0x11fc3a3819502e2))) (q (q (w 0x1c5405286e305a6 0xdd216bc4090b1a 0x15ac3e28801136e 0x92c16b844a85b3) (w 0x72c15b82b90c4a 0x11fc3a3819505b2 0x29419286e305a6 0x106c39980c1017a)) (q (w 0x100c3aa829113ca 0x22c04287150de6 0x10c3108526817b 0x195405e870304ee) (w 0x2142018755062a 0x572021c08b0e2a 0x238c0a980bd8e62 0x20c263894906a6))))) (q (q (q (w 0x23bc0d2885b00ba 0x3fc3c4804309ea 0x1c20c80850116 0x21615a80438172) (w 0x21438182770549 0x20a43aa86f313ca 0xc9c38a80b90086 0x22e2ee8314810b)) (q (w 0x264c0ca89b50e8d 0x1624156800f0b4e 0xaec2bf89870c66 0x21c438a86e3057a) (w 0x20a43aa821104ee 0x22c17782ed0e2a 0xbfc0428277019a 0x2e402184890eba))) (w 0x8b8e2a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(11,9187577555674732355742),(12,1121523315909451977),(13,136903090692231),(15,14161666199),(16,15100780689),(17,1585320401054589005),(18,118211393142935),(19,481917598943272974),(20,30790016876566),(22,6752269527285920612497),(24,113652235457531251960594505),(25,1441184320109928477),(29,252569087823042508302728814614),(33,120410684907667),(34,856691080549234782378760749062),(36,116012235333778),(39,15705137307),(40,936862535705043083),(41,39050514738930727418244461215384600607),(43,16979787809),(44,53199119357155448965939336),(50,4464377808454443851798),(52,66196584758208284836700307),(55,9150621001736144674848),(58,963141228878316783729903919127),(64,55315034689386229911437448),(66,986402130331164819),(69,66196326413703315557867575),(70,113809051148334),(71,12482699315),(75,29319365945431425695350809),(76,6789090952341408063631),(83,15975096566455256473614),(86,16926990841650492131721238),(88,11437229051170372370439),(89,1013428124396994705),(90,1098998718085357715),(91,10551893420373096783894),(92,14698111123),(93,51509958133631061579194132508788801546),(94,76169189536171568104996878),(99,113810057953313),(100,465519862336850895076083253388),(101,139102919049249),(107,1020100375583138363670851223577),(115,118477903405421912725274630),(119,240187873930778820820139958298),(120,103916332564659),(122,716158662482206859),(123,826971452515142071626267508750),(128,69823804979453883109982342),(130,371),(132,247724370401951767),(133,15503909071),(134,1302586),(135,981902930495062162),(136,56221765929537961191948314),(137,2176968032515577339926),(138,139100906021032),(139,968389380619190406),(140,1441218405239021600),(142,15905824827),(144,14698135585),(146,1040449724912812182),(147,111834272102212214442049566),(149,8043618172539943247899),(150,792376530431646556752827498528),(151,359),(156,10551947481160811274251),(159,27202970889757340920266758),(163,391843406298734606),(165,102815008776326),(166,837756402578702354),(167,1414162721943052317),(169,120407127719969),(171,9187577554025263587538),(173,5760424705247028911307156286054426),(176,458090409155144555102364336264),(177,1135011022429913265),(182,1288047087694594070),(183,1288047087694594062),(184,1288047087694561294),(185,68010010214469245141696659),(186,1121441390883389462),(187,8671010166567827783815),(188,4026990624),(189,2213861508018545573910),(190,9298167939327342510230),(193,136904767307808),(196,14698127484),(199,1116992772810481712),(201,11807051250632135983136),(205,13872496542763081728041),(206,67707483562114764608946209),(207,136351656149024),(209,10604445729),(218,86871888756769),(223,6490517163392830109954608512311302),(224,222104838832168),(231,792356586808438597562869219360),(235,1441247547934343200),(239,1121523315976298665),(240,8670987648569691291822),(241,1044962122311065775),(243,1531934),(244,122414291183444772564230166),(245,128106460790951),(249,409868250168680467),(253,101717107900569),(254,1117019716349255887),(255,101716705263788),(259,9150517405741515800607),(268,7600770174941906984992),(269,10671587389),(270,777458383419313632872713560110),(271,14905446625006609326090),(272,86446239720617418101612566),(274,1058470171944280203),(276,1414190210337841178),(277,127007485247511),(279,5866771763054372855950),(282,128107534688406),(284,1433654),(286,71335294236808805858263178),(287,1058470170803470504),(295,11142090152090762821673),(300,6457126129003991105568),(306,1441218403963764753),(307,1918682085339255078928),(308,12148154542),(309,10603995169),(310,17833685210871661313736710),(312,1062222377253576809115333083283),(313,307042076919425948391274004518),(314,11437373171306787553299),(319,711647908042293262),(320,116010692018355),(321,1121522765482352793),(323,102265050824736),(324,837756402578874394),(325,130868396936808676827742222),(326,837756402579759151),(329,14429872275),(330,47834259308566),(331,134702658142387),(332,927827290380279867),(333,29319698144468330805903375),(334,1008923974476357663),(336,7505377955900374479693146971627564),(340,129665374759927248891600951),(346,986403781008089235),(356,1441220608355901472),(359,579421832554398342737652990090),(360,36269877760486248263516184),(361,102265185861650),(362,1302582),(366,856757880895007686586643243027),(367,12618036867212570648598),(377,1117019163707097185),(391,138550948626493),(392,37478951172067865624117276),(394,416),(397,1008908581581832225),(410,175925887434784),(411,6510215197),(413,37783396411916696785518609),(414,138553499271369),(421,240187873893862813572924710930),(426,936862535436583047),(432,1040455773166289031),(433,1035951623783432392),(434,1049465171377447046),(438,123709756219537),(445,128103306305670),(446,58830449360938),(448,7785300018),(453,100610615795727),(454,56825306493165181198278796),(457,240187269024894923367306575878),(458,15089999668771979329568),(461,1062978718434410635),(465,123155906789409),(468,1630361895557537869),(469,15905824889),(470,123155772538913),(471,986403230916862106),(473,138542424932394),(475,71032730812578762820239498),(476,7564079388915934544008),(478,1067469673812541582),(486,481935193277063238),(488,1504246261309030414),(489,1932087675817869326),(499,61057211016662830317445259),(500,9187491976835042492560),(501,117277242844064256618782758),(503,12483526717),(504,1531950),(505,1842004685268148230),(509,123709286916241),(510,1117015863494377505),(511,1013423176594727057),(512,515045021133498247701884706958),(516,428),(517,7933054828629254725777),(519,13651612981694099316791),(529,112443752373287389384572978),(530,1711543788650274848),(533,7859263322892843270280),(535,8671005666816961405067),(540,777520038636113978410867761199),(541,1540279456911474710),(546,968389381894381715),(549,213308745850927),(560,1837521980254421017),(564,287),(565,190221619118106),(566,94912114086816708009779233),(568,1728667),(569,118211795476633),(570,1824007878944710662),(573,64078972100324597892792456),(582,1058466322848489614),(584,15101132957),(587,16980181149),(589,9298172442926768193692),(592,12987052816778052313120),(593,3579028655864109285398),(594,17594266632214),(596,87418087071783),(597,83015275634714),(598,138555177091272),(599,510079659085119510680716787846),(600,1035914782559707169),(602,100065759387671),(603,193520556769312),(604,193520556703776),(606,83566574952471),(617,1121523862779265176),(619,981899631557959818),(620,8523413684433464967302),(621,66527433523256),(630,1121530463137374361),(631,1116994974383554617),(632,1049465171444301974),(633,8671005660219421343883),(642,1139534414675697817),(647,4021867631414115401768),(648,355810211233259546),(651,1058458625931436205),(652,1139547610627408053),(653,16913375404),(655,309514329630048393312789061646),(656,123708950913169),(663,1000367381845491118793814278184),(665,1666400588180938805),(666,162181455118376),(669,85772108693537),(671,4612231007312640475167),(673,1693419988130267192),(674,1693419988130136120),(675,708167596529302768272017711126),(678,13651032017342168522807),(682,139103321661585),(685,114852565071884035514048584),(686,1711436585663037500),(687,208915598835772),(688,8389492795),(689,1666466559482978354),(690,7261399774850182154168361883631654),(691,1139544861982433437),(693,424),(694,8389599340),(695,68725986951200),(696,2213820975621899239441),(697,1035928528602734689),(698,708163969013839053447290413078),(700,213856219643910),(701,14429577351),(702,216055242899462),(703,213308745809960),(704,222652312666118),(705,224851335921670),(706,224853617901608),(707,3874275662226906292268),(708,3449143),(709,562999985227391002),(710,3514655),(711,3547451),(713,4612095878432226017311),(717,3514653),(722,1117015865104793657),(723,17594266599438),(724,139104932905173),(725,139104932503705),(726,220455571390504),(727,16118735363592692296108777290500104198),(728,3187043),(729,986402131404865678),(730,203426094538802),(734,1035907085977788447),(735,2213825487468602064910),(737,463901001343385614),(738,3547439),(739,1139547610359103688),(740,3186995),(742,3350835),(743,1135043459364593742),(744,75264192001658714507755542),(746,4021867631414115442728),(747,3547447),(748,1053929181136314398),(749,2629947),(750,3416379),(751,6510280736),(753,120410953310358),(754,1196798353319429846262175928238086),(755,1441220604195176496),(757,6369256027706776000641441565368346),(758,4464634540573118095392),(759,30790016974870),(761,3547457),(763,3210107309380807507974),(764,413),(765,3514715),(766,224306009833544),(768,136905573720215),(769,3318091),(770,1139539913509298381),(771,1837521980254511180),(772,3481935),(773,3514703),(774,12765556770008641781766),(775,3285329),(778,3449175),(779,4026925088),(780,3514711),(782,3416411),(783,95662813470735),(785,32989308665882),(786,3758489632),(787,10551929453568162258970),(789,37782916796570231252451357),(790,3514721),(791,563003285842886688),(793,420),(796,3449191),(797,3416427),(798,119859249930267),(802,32439284351002),(803,58829979664463),(804,463920795304517711),(805,436899196801646618),(807,36573880323514957748928556),(808,1441184319908610073),(809,986405979695562898),(810,3416435),(811,3449203),(813,37781108803955435071840278),(816,32439284244506),(818,30789479956497),(820,3449209),(821,1040449725315760270),(822,53332220182560),(823,4611951761595419590678),(825,8389599292),(826,2914851306263915266079),(827,1441184319573041169),(828,208915598876731),(829,792375319070627035314632597536),(830,58830784872486),(831,1842020078430904330),(832,7785431122),(833,6510215200),(836,1441184869798633497),(837,226505905537056),(839,1008919575892967457),(842,123155772473377),(849,481918149437308975),(850,767611684168065468537604784168),(852,123708950970525),(853,1049465171444646094),(854,311),(855,1053968769124950074),(865,8301967166263698620449),(877,916146359718113004724490223646),(884,6715398548333900587023),(885,1053965468711075873),(886,1058470171944542347),(887,9150404802557564420126),(888,118211795427475),(892,7416298266895443984529),(896,1053968768856514614),(901,9150593984536695742522),(909,355810211233259542),(917,1008926173902356513),(918,136904298660000),(919,7600896314770914394139),(920,102265185861659),(922,86871888822305),(923,1441182670238515217),(944,113813011112078),(945,3383583),(946,2176931990524217401358),(947,252227419736555537),(948,819742001720664094),(949,225330477507074490446970503183),(950,12322780866295170981919),(951,1058459725644046478),(952,118211795402899),(953,8264979067335235330075),(954,68723436568618),(955,8486484160886587252763),(956,463901001410535438),(957,32989308600346),(958,68727597629496),(959,1441182120080048145),(960,355801964828868625),(961,3481959),(962,1585403418477600800),(963,1585333595798167584),(964,116562259992721),(965,3547423),(966,11142297321521979711530),(967,2213825487468333629454),(968,32342123247850964247633937),(969,10469482555),(971,118210990121095),(973,86871082655759),(975,123155906691105),(976,1013423728900579470),(977,1396182408629731366),(978,1139539913509134509),(979,118211527385238),(980,139104596893867),(982,563013729122713632),(985,32989308706842),(988,123709756678351),(989,139103322120399),(990,139103322103968),(991,69521278376644494559953030),(992,16980385992),(993,1053965468308422689),(994,3481903),(995,66524144861216),(997,409860003831472150),(998,1139539913509036205),(999,123155906756641),(1000,6107578394),(1001,123159127916625),(1002,9335038907827156017351),(1003,1396148323769171990),(1004,9150593984536427307062),(1006,213310893555784),(1007,123155504037921),(1008,120410952876179),(1009,1414163272303042586),(1010,1585320400450592800),(1011,6107619354),(1013,1040445877024596103),(1014,1433630),(1015,17044175241230),(1017,7932820613957418115208),(1018,118208171532426),(1020,544988887064903712),(1022,1918659564040838266886),(1023,32340684347767820887670790),(1025,95667175784480),(1027,120407194820742),(1028,1396148323836420118),(1029,1441290429693034528),(1030,481917599413035034),(1031,708177871660773688811612012558),(1032,1414162722278686746),(1033,13208332681418425950255),(1034,129207784136843),(1036,175925887369248),(1038,16980336840),(1039,409860003831472142),(1040,3481963),(1041,10551803352778528759833),(1042,10588867979910878306330),(1043,1121514518809747640),(1044,1058466323049865370),(1045,9664077871),(1046,11678122033),(1047,981870487184031777),(1049,14161641672),(1050,136904768413849),(1051,3800385095994014294027),(1052,118211393020039),(1053,1441220604195176480),(1054,25840670990353),(1057,15101288648),(1058,94906506713487256041439262),(1059,136904701452405),(1061,136905574105288),(1062,136901547139241),(1063,12323478933583866413070),(1064,986403230782185611),(1065,15101173920),(1066,86441406101657428185833501),(1067,126456051392551),(1069,1058466322915647686),(1071,14020966784797604536352),(1072,32989040082969),(1073,59380809392170),(1074,1711436585663037499),(1077,1441220603993653277),(1078,8634112156669644849190),(1079,120906233110589793607516210),(1080,32439351566358),(1081,1040449725517127830),(1082,1008908581313396769),(1083,26296202859679909463449626),(1084,32439284211734),(1085,123705595469969),(1086,8043708259925788049435),(1087,10551893412126692425745),(1088,11437373169657520209951),(1089,100065759158294),(1090,68723436552224),(1091,14430126215),(1093,1116992773749678110),(1094,16644489273),(1095,119860593516682),(1096,136904701657257),(1097,1040455772629557383),(1098,343),(1100,1540278906014392339),(1101,11806479223651947700256),(1103,10551929453568162258958),(1104,12765556774403601195019),(1105,5866753748655930482823),(1108,138554237534410),(1109,1135036313881903306),(1110,14430027799),(1112,7932807100959110078600),(1114,118211594150041),(1115,203424885522482),(1117,119861197570246),(1118,127008224501961),(1119,113252852031503),(1120,1121523315976626377),(1121,118210788843673),(1122,127008022667399),(1123,118210789040281),(1125,14429634631),(1126,198465338834984),(1128,127008022642823),(1129,118210990096519),(1130,113260301246479),(1131,64987511238522682488291475),(1132,1612347497450889254),(1133,28723388447),(1134,119861197545673),(1137,14698479773),(1138,127008022716551),(1139,8560329705972183711912),(1140,127008023060630),(1141,16712106041),(1143,1058466322848104590),(1144,1121523315976560841),(1145,16913473768),(1147,15101198369),(1148,138555176919241),(1150,1062978719844090062),(1154,8670987639222433071242),(1157,8043618185727237677083),(1158,1139531116678103247),(1159,119861197529289),(1161,1040445877025063113),(1162,13208413748962376736809),(1163,11437508292489815449622),(1164,8633913996085943459883),(1166,86441553801713007995387935),(1170,136904701190297),(1171,1950137806642995214),(1175,120410953310406),(1177,139104932528309),(1178,53330340937759),(1179,10604478497),(1182,118211392749703),(1183,222104838873135),(1184,932356186829086859),(1185,32039412254177976394047494),(1186,13651644583316341571634),(1190,118209782145162),(1191,118211594543305),(1192,117276946601783268303298598),(1194,127008023109782),(1195,1396148323836420134),(1197,6789122481387425939603),(1198,118207903088787),(1202,136903225057464),(1203,1139533865724674076),(1204,11437373169657520111647),(1205,1139531116073041948),(1206,6125438744705404038538038238920710),(1210,1035914785915191329),(1211,123709018071193),(1214,747805852612901954708832616486),(1216,91277847448039477437923375),(1218,435805674616520401644369838214),(1219,1751932692720738310),(1220,123705796829329),(1221,1751930493697449994),(1222,792729752825872427),(1223,792729752825061391),(1224,432),(1225,10604380193),(1226,17833574498879822037737478),(1227,1823983689688825871),(1230,129206173704365),(1233,12765556774406822780959),(1235,1639378441399263276),(1236,16712007737),(1237,1499182),(1238,886401339703391376240919511078),(1241,86441553765684210439553055),(1242,123708950945937),(1244,11142189231282564972561),(1245,1116992773615460380),(1247,240187269430948487815101743121),(1249,15032655903),(1250,9335174024061777281193),(1253,12322785372643577421855),(1255,1116992772810154000),(1257,119857236664347),(1261,1117005969499996217),(1262,12765628834200420605963),(1263,13208350699117684908079),(1264,10551974491763392094230),(1265,6369300612288459074867893543829551),(1266,128655343083563),(1267,708177872841491411418101317646),(1268,136354475982937),(1269,120410953146515),(1270,10201341985),(1274,9298140900131283918875),(1278,7637672709877644050571),(1280,55616380669045303061651592),(1281,1139497027656360073),(1284,123705729720465),(1287,190221619224650),(1288,1558295504688332826),(1289,1302574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306069818d0cdd 0x30205ac2970169 0x30c06286b5057e 0x21437187150116) (w 0x12243ae829f016a 0x21416980b90086 0xad43814085814a 0xc7c042c043010a)) (q (w 0xd1419082a88117 0x9c43a788570cfa 0xc7438187550e66 0x22c20486f3010a) (w 0x30605c80431052 0xbdc19086890dc5 0x1ad42fc85e90e06 0x215c33e8345088a))) (q (q (w 0x22c080874f0de6 0x1d542648005063a 0x10c05c80851052 0x45c17a40ff8182) (w 0x130c1be820b01fe 0x22c06081010e9e 0x21418e847706fe 0x10c41487550992)) (q (w 0x10e05c8007000a 0x1c0c02181210431 0xc7c3798321063a 0x33438d40858e66) (w 0x21420d84470242 0xc8418f86e30de6 0x26aa042c0430e4a 0x1ad406a818d0e36)))) (q (q (q (w 0x2d4149873300d2 0x1b8c04280430e4a 0x22e261875480d3 0x214052847f05a5) (w 0x1b8c14e8724816b 0x3fe1f186828183 0x1cc14d85830c0e 0x45e25285a7026e)) (q (w 0x1d1c39280a5032a 0x21438a8043016a 0x486371873301c6 0x280412d805903f5) (w 0x249c05381b7005e 0x14379809511aa 0x16607586e3000e 0x106402c84870685))) (q (q (w 0xb4c06280c30646 0x1c0c07581951322 0x2d43a380c10242 0x21402180b9014a) (w 0x27ac02cc0690dc6 0x1d6c41388e2812b 0x17bc36682b9058a 0x1b8c35a80d31046)) (q (w 0x1c0c13b84090b1a 0x235c06282d2814f 0x2e40528095014e 0x106c03480850e2a) (w 0x11b4145405980b2 0x5fc193805d0de6 0x20ec0c440698302 0x1c542fc85e9050e))))) (q (q (q (q (w 0x3941564095810a 0xbb410982470b02 0x1bcc145893f0656 0x26440bf832700ba) (w 0x18cc2c483150bba 0x1f4c25c40a78576 0x29c0d881b30e8e 0x3063f08732816b)) (q (w 0x9dc0348095016a 0x18a44c88043014a 0xc542ee87150bf2 0x3a404286330b12) (w 0x16416a80b900b2 0x1661928058812b 0x2d641582bf0c49 0x220c06684b50181))) (q (q (w 0x21438a809500b2 0x216438870280b3 0x1d1c04ac1310221 0xb8c0d581b30d9a) (w 0xb8c04a86cc8173 0x2e4396874712b6 0x3a404282b9111a 0x16439e8733081a)) (q (w 0x15540494085821a 0x25600380050f7a 0x1443d86a90125 0x20c0bf40b9800e) (w 0xae44ad40c18362 0x2e43a381a90e6e 0x17e42f486770d9a 0x1bcc190817f0e2a)))) (q (q (q (w 0x3a4060882d0d36 0xaec18589be8173 0x75c3bf84b70972 0x1bcc2f486290e6e) (w 0x1b343a385f90d36 0x2e40c081ab0366 0x1ccc38180e90182 0x6ac10d81d68173)) (q (w 0x1f8a061c1810362 0x1cf436683ef0262 0x3ae38a870300b2 0x3ba053c2a3014d) (w 0x10d407b80230b5e 0x182c072834b080a 0x181c2ef40238812 0x1f9417c858501df))) (q (q (w 0x1d1c0538023066a 0x97412f80eb10f6 0xc544c885dd0516 0x5fc38a805d0126) (w 0x17a431480c30642 0x1bcc05c87250bf2 0x1cf40528007000a 0x1c0c39980e900b2)) (q (w 0xcda011c327010a 0xa1c09885df02b6 0x1c5439e86cd07de 0xae441d875c810b) (w 0x31445880991406 0x21602c8715010a 0x24c1ff80950935 0x2563788007000a)))))) (q (q (q (q (q (w 0x2543a380690109 0x26442ee85890516 0x17404983150c66 0x30c190817f0e2a) (w 0x142fc85e90b2e 0x3a402c80a5000e 0xc9c37980230e06 0x15e41f58714810b)) (q (w 0x162403080630642 0x15ac31987790f8a 0x2944aa874f10ae 0x20b438186f301d2) (w 0xc9c04280c10d36 0x8e19280e90046 0xc9438183ef0f65 0x48c0a581410e2a))) (q (q (w 0x22da011c0050046 0x18643981010806 0x18442b82bf12ad 0x8c35a80050de6) (w 0x19544c885d704ee 0xc941938703062a 0x8c25a888280c3 0x184031c733064a)) (q (w 0x33407d888280c3 0x2d2030c02300c2 0x3f40bf822f0302 0x8c35a814100c6) (w 0xc9c37983250e06 0xfbc09887b280c7 0x16439e82e30d9a 0x25a042c3250e06)))) (q (q (q (w 0x28243a389ed0ca2 0x26442f4828b04ba 0x18c02e80930bf2 0xc9c38186f3010a) (w 0x2940038005064a 0x18439280230d6a 0x6e43544023821a 0x18e2c989aa80c3)) (q (w 0x216371873d0e2a 0xc8c049c83d0de5 0x8434d80230dc6 0x1ad443d8992812b) (w 0x8c3718095031a 0x6e43548724812b 0x25c033827e812f 0x1c0c071887b0d36))) (q (q (w 0x19e01186e3012a 0xd404bc379097d 0x1ccc07687f302e6 0x140dc887b00ce) (w 0x1aa43c08724806b 0x62c04a8703097a 0x1b8c01a86b50d36 0x2b2033c0210046)) (q (w 0x26638a863d04ee 0x6ec34d876707e1 0x60435a82bf0132 0x1c0c01a84bd00ce) (w 0x16401186e3012a 0x1c543c987e2806b 0x1b8c01a89d3063e 0x167c2ee80590046))))) (q (q (q (q (w 0xd44e984a480cf 0x24dc02c80230dc6 0x2ca04ac023006a 0x1ccc25e80cd037a) (w 0x8c371809501c6 0x21fc03386f2814f 0x29c34d81850a22 0xd44e986cd0e4a)) (q (w 0x19e01186e300b2 0x294049831f0299 0x1b8c0c2805913a6 0x1a6c01a86cd0046) (w 0x25425e80670a42 0x212033c0230dc6 0x164011875d126e 0xd40338703063a))) (q (q (w 0xfbc2b889aa810b 0x274c0338703126e 0x155434d8059006a 0x8c37180d50d6a) (w 0x19c381831d010a 0x16437189d3094a 0x2160118035126e 0xd44e987d10e79)) (q (w 0x100c02c80230dc6 0x1ccc003894d088e 0xd60338703010a 0x1c0c44680e302f5) (w 0x1bcc42b802880cf 0x6540f340298e06 0x59409540858e8e 0x25617482508127)))) (q (q (q (w 0x17140b780a79032 0x10244c8858d0be6 0x1bcc0a8828c815b 0x1d9434d40b58646) (w 0x20ac37187150d9a 0x1f404380890de6 0xe7c2d940b980ba 0x2d605a80b90187)) (q (w 0xf5a05cc94f11c5 0x7c47183510f4e 0x1c329839f0172 0xc7405a8149073e) (w 0x2e6238890c816b 0x3561cf87611039 0x1ecc38140e98112 0xd140e5886d01d7))) (q (q (w 0x250426386ed04b2 0xc7c074830f0246 0x19ac05a804d018e 0x5240a88089073e) (w 0x3de044839f0b66 0x13447981eb04b1 0x25040aa8149061e 0x31c1cf8089016a)) (q (w 0x1d8440e814902a2 0x19a07dc39f0112 0x3a418786ef061e 0x2d407b873301f6) (w 0x54406381550246 0xe7c04485b30292 0x1c001819c80cf 0x6d2044c0c3010e))))))) (q (q (q (q (q (q (w 0x21c03e808908fe 0x1e9c42840898186 0x30c1cf801f07ae 0x17cc415880a803f) (w 0x30c03e86f31322 0xd4447180670112 0x11dc20a801f0faa 0x1d8c345401f873e)) (q (w 0x14e029889f07c2 0xe7c003801f0ca5 0x1f626386ec803f 0x1c1a044c0e30e05) (w 0x52409185eb0172 0x7c0aa89910b1e 0x19c379807d016a 0x30e40687148173))) (q (q (w 0x30c38986610d95 0x129404487330172 0x19c37981490246 0x2d400f815500fa) (w 0x1b8440686d48113 0x54c04440b98da6 0x1bcc05a807d0172 0x5540a4812300ce)) (q (w 0x54a03ec01f02a2 0x22600f81510292 0x11e4373862b0db9 0x140c28483bd103a) (w 0x19c379880d0dc2 0xf843b0804d0246 0x2d4369808907b6 0x52435d8047073e)))) (q (q (q (w 0x7c0aa81510daa 0x7c02380d48173 0x1c1c182877a8187 0x1bcc48c86bd0dea) (w 0x31c07184a4818f 0x52409180670186 0x1ccc05c808902aa 0x11c1cf807d0cd6)) (q (w 0x196a061c0b5003e 0x1b1c387874b04ee 0x38c40e84790946 0x1d840aa81490246) (w 0x2e404483db07c2 0x140c1de866b0e66 0x11c1cf80c3009a 0x5ba063c07d003e))) (q (q (w 0x3561fc86e908d2 0x1bf43fc854b0e09 0xef421680c701aa 0x30c376850309aa) (w 0x1ccc1f080890172 0x1f433583df07b6 0x7c091804d008e 0x7e1cf80b500ce)) (q (w 0x26e2023c18110a5 0x4bc46c404d84c2 0xb0448b854480cf 0x22614d85a680fb) (w 0x189418682cd0afd 0x17e42f482c90c2e 0x2e62068294816b 0x1fb2061c7310511))))) (q (q (q (q (w 0x1c5417c857f1316 0xbb402082ee818f 0x1d1c43d86b481ab 0x24dc4c98195031a) (w 0xac00440e98dc6 0x6dc08d811f018a 0x188c15184a481ef 0x1e0c32b82a081f7)) (q (w 0x18cc31284c305f6 0x1f1c44286170ad6 0x34c04c41018eaa 0x21dc115410d857e) (w 0x18f438a82770132 0x18f43d987148223 0x17c07b869a8237 0x5b4066898b0072))) (q (q (w 0xaf42bf846902de 0x43435a863d0572 0x46c1f782fb05f2 0x1b440f405f8e2a) (w 0x1ccc24b890f0e4a 0x9dc04c88771316 0x15fc39e863d0e2a 0x1c5417f875d07de)) (q (w 0x4360ca86d481ef 0xbb2090c1950dcd 0x16242c78809065a 0x4ae13b86331322) (w 0x1022097c27310c5 0x1c0a098c34907a6 0x176c08c414b811e 0x166c0ad414d8fc6)))) (q (q (q (w 0x177c34189350c2e 0x1cc306415191b6 0x213c39e415382de 0x39e2be80e682ab) (w 0x262c2ef845b0fb9 0x4e6204858d0272 0x17ec2c683e502a5 0x7bc13341538812)) (q (w 0x1f1c3d182f905f6 0x7941b0415b8232 0x5b6356895682bb 0x5ce10682130ff9) (w 0x5ee34681970d7d 0x1dec106821304d9 0x6164c8858f05de 0x62634f81970da1))) (q (q (w 0x62e36781970d39 0x65e34c81970d95 0x12420cec57d0bfd 0x262c3f741a591ba) (w 0x6c6118850e8357 0x5b20dbc13b0b15 0x10ac223416d83aa 0x261c0d541bb88f6)) (q (w 0x8340e681d30afe 0x171412882530426 0xd5c1a141ab9322 0x1d14013870e837b) (w 0x221c215841e804f 0x5140028449003a 0x40c2bd817f0d2a 0x6a43a141d78302)))))) (q (q (q (q (q (w 0x23941b141a98d2e 0x27943c641e58f2e 0x1cec1e6874c83cf 0x26442e281e70e42) (w 0xee41f0825b133a 0xd0c0b0809d0136 0x10ac1a2815f028a 0x1124451811f0376)) (q (w 0x1e5c0bf8005116a 0x1bcc0f281d70056 0x1c0c190893d064e 0x604081857b064a) (w 0x2841df809a800b 0x40c46880048057 0x28624887de800b 0x57e43a880d0f85))) (q (q (w 0x5860cb880d02f5 0x2cc0b088d30141 0x1c0c002815f0d6a 0x5fc0918321064a) (w 0x40c2bd83270de6 0xd6424840a18302 0x1f7c29d81030892 0x10041d2415f800a)) (q (w 0xeb40a2844909ae 0x284482815f0166 0x5fc1938321127a 0xc0c084c70af6) (w 0x1647280050206 0x1c3a050c4b10e85 0x1407440b3821a 0xcc40d586f2800b)))) (q (q (q (w 0x157c43883e7051e 0x19c40b481670416 0x9dc2fc86230eea 0x2cc1d186dd05fe) (w 0x14004826b0f3e 0xbcc01386f2821b 0x17403d825b0a06 0x274051823b0486)) (q (w 0x1e9c0e4835705b6 0x2040168449023e 0x604086870301f2 0x1f3c471802f00aa) (w 0x1400481490f3e 0x1be447140278746 0x1f3c01380ed018a 0x1d2a013c79f0746))) (q (q (w 0x1ee244802d8242 0xe8a013c3a3004e 0xdc4497407b80f6 0x120c1a1802f013a) (w 0x60402a804b0732 0x2063cf83a30f9e 0x24471802f0fe5 0x1f3c00281810102)) (q (w 0x9e013879f0746 0xdb40da402f88fe 0x9c01780818e6a 0xbe07e87e0804f) (w 0xfa40c486730315 0x12fc23c87b907f6 0x11fc23e86b50302 0x11fc187844701e6))))) (q (q (q (q (w 0x1440340a388fa 0xbc002800881db 0x11241d784be81f3 0x12e079817f0096) (w 0x12c29d83fb097d 0x3b423f818101f2 0x9a025c0a3082a 0x1f4c1e840a381f2)) (q (w 0x1024461860b068a 0x5fc07a805d0d1e 0x3b60c0801f01e6 0x1f7c07a80cd10f1) (w 0x21d419287030d6a 0x9c02580a301da 0x5fc03c80088147 0x28c1d6869501e6))) (q (q (w 0x12c0c0802f000a 0x140138807004e 0x2fc45a83ac804f 0x1a2017c02702b2) (w 0x12e4c8858f0bae 0xc943818009014a 0x3cc18d8005005e 0x104c293402f875a)) (q (w 0x7340e984c102e6 0xcb43658957102a 0x175c32b81a105f2 0x1ecc32289910c66) (w 0x20bc091880d04ee 0xc9c379831b004e 0x1e40bf83250e06 0xeb40798695005e)))) (q (q (q (w 0xc9407540a38302 0xbc03c817f0246 0x6041d680f30d2a 0xc6c05186c705fa) (w 0x3cc43c86b4805f 0x1c0c07a80a3819a 0x2205fc70f064a 0x1405f87f50ee2)) (q (w 0x105c00440bf805e 0x2fc4f68005116a 0x3d407989ec81d7 0x2fe05f802f01d6) (w 0x1407a822f0011 0x14420540838106 0x14604187f50f12 0x27404f8201006d))) (q (q (w 0x15c24c833d0776 0x3cc3fa807900aa 0x1c4a01bc0050302 0x12c384870d0c8e) (w 0x3c446b8403047a 0x2940a080c5071a 0xc9c44783c10012 0xc94381800513da)) (q (w 0x2fc028803701ea 0x146017805b004e 0x1fca02dc027021d 0x126402b805b1406) (w 0x9c0c0803700a2 0x12a01bc0bf005e 0x3d400480a50282 0x1c3c1928703000a)))))))) (q (q (q (q (q (q (q (w 0x1c3c051802f006e 0xde1928703006e 0x6a2025c14313f9 0x20ac37987790216) (w 0x240a0817f00ba 0x1bcc02583250e06 0x3cc0028181064e 0x504257404b8fbe)) (q (w 0x1400480050302 0x22d2028c7df01e6 0xd5c24b817d0092 0x14400387bf0892) (w 0x1f7c07980050096 0x16013802f006e 0x1e9c419402f808e 0x69429d80f3116a))) (q (q (w 0x9c0c0802f097e 0xbfc3394027800a 0x1ad40cc86cc805f 0x1401381811312) (w 0x9c00283fb08e6 0x21c2002c00511ee 0x722013c7b3065a 0x3a201bc319062e)) (q (w 0x14ac4324005800a 0x12611c86f2808f 0x692025c0850009 0x184361405188fe) (w 0x6d202dc1810346 0x1860d184930aaa 0x60425f8051126d 0x644445404b8096)))) (q (q (q (w 0xc840254051939e 0x80c0154005800a 0x26a42788209138a 0xae15c800500de) (w 0xaa025c8cb09a1 0xc9449e816d0996 0x2403f81ad0206 0x1d7a015c3270de6)) (q (w 0x13840c282ff0aa6 0x18cc31c802b0096 0x5b415c82c1057a 0x5fc091800b03aa) (w 0x2403f81ad0206 0x162a015c3270de6 0xac381404b85fe 0x20343a6402b864a))) (q (q (w 0x5fc09186f311ca 0xc9c081807f035a 0x82c1db89048107 0x20c4688645098e) (w 0x5fc09181450056 0x40c03f893d035a 0x20e19083270012 0xc9404188e50dfd)) (q (w 0xe92015c0090056 0x7443689050772 0x75422484c7068a 0xac37a88e50e22) (w 0x40c49e817f028a 0xc940d6800900fe 0x8c19386f30642 0x154c10284d2803b))))) (q (q (q (q (w 0xbdc0cf402b86f6 0x50c02a80050192 0x3d407981ad000e 0x9a44c2407f864a) (w 0x7fc4264083838a 0x26c0b18241006e 0x20c064807f0056 0x3d40a1805501e6)) (q (w 0x74001800700f2 0x6b41928321064e 0x1fac1af82ce800f 0x38c404401d8006) (w 0x1f2c3f281388057 0x129201bc5f90c52 0x4433e4055826a 0x7d41274011801e))) (q (q (w 0x1fe275881c80f3 0x10ea041c2ff10c1 0x19a42c4861500fa 0x76c2c085b880fb) (w 0x9dc206870c810b 0x2763b987388137 0x192c508894302dd 0x27e20485fb0b1a)) (q (w 0x2024051c32b0439 0x1b409b87ee814b 0xb0c0ed85b70afa 0x175c13b8809055a) (w 0x38c3eb40bf9322 0x32602c8008818b 0x19d2075c9e90bbd 0x1c3c37e80e3014a)))) (q (q (q (w 0x175c18a85dd0e3e 0x114c2ef40ed9322 0x3ce38585de81e3 0xec325867f0c0d) (w 0x17ec4ee40f58bbe 0x251207cc40901ea 0x3f618a86550296 0x17742fc85e90259)) (q (w 0x228440f4103862a 0x1bf437a890b01ea 0x272086c4090bf6 0x43407186270076) (w 0x43639984090b1a 0x112a087c5350d49 0xf1c23541218592 0x10242c6816f0d06))) (q (q (w 0x4d613b815a825b 0x14b417c85ed03b9 0x17f422585b709ce 0x160c2bc857d0c7e) (w 0x1db20a0c25f0026 0x180c2c0838f002a 0x50e12a82eb0a5e 0x1f8a0a2c5550979)) (q (w 0x526382875f05fe 0x1a9a0acc2ff0299 0x1cca0afc68d0a42 0x58e07881618216) (w 0x1c9c37b889b0e51 0x1df438c416d8e12 0x1bca0b9c71709de 0x4ec0bdc3230a22)))))) (q (q (q (q (q (w 0x1cf40bfc72502fb 0x262c2bf41818e2a 0xdc22f85de830b 0x1c54392875b0e06) (w 0xde39e87470302 0x1d720bfc17f0e29 0x5340ac87930926 0x5fc38a813b0e06)) (q (w 0xde39e875b006e 0x1ac4aa80f50e65 0x1f2c19186f3019a 0x4ec1e184cb103e) (w 0x1c5401b874701eb 0x124c06141598e7a 0x1d740b283230de6 0x1cf438a815900c6))) (q (q (w 0x1c0c446811080c7 0x3a201bc063006e 0x50a01bc03702ca 0x182c09b81330282) (w 0x26442e285a70812 0x3fc288825d04be 0x118425b40638942 0x4463f282c70b0a)) (q (w 0xb1c0ee893f0f1d 0xe4c25b41418596 0x20ec2f8862d0fca 0x15f42c085b70282) (w 0x19ca0a0c2ff01a2 0xb420a1c719061e 0x18c3944159884a 0x29c01785f90c52)))) (q (q (q (w 0x18e4c885c50be6 0x1ca44c381211109 0x1d2a090c07700e2 0x484031817f805e) (w 0x1c1a031c9910be6 0x1eb20c4c8850f8e 0x18a0c5c2ff0a56 0x18e28883150caa)) (q (w 0x65e0b284890e61 0x1e4a0ccc03702f6 0x1c0c0cb814d0912 0x1c540cc875b006e) (w 0x18c3ad414d8e4a 0x18e26583230de6 0x1d6c446818b0eb9 0xdc27a846500c6))) (q (q (w 0x18e392814d0e2a 0x18a41f987e50c0d 0x2242fc84a500e6 0x3c439940898b4e) (w 0x1f6071807c829b 0x18c3ad81630e8d 0x11fc23e814280c7 0x1b34094817a8287)) (q (w 0x58e01b847f0e4a 0x50a0c5c5110e49 0xdc031875b02c6 0x112409484aa8287) (w 0x210c23f83570d9a 0x58e0318715006e 0x1c5438180e300c9 0x50c3ad81630e66))))) (q (q (q (q (w 0x210c3dc891280cb 0x18c0328143873a 0x1cc05f4063806e 0x270c03140658266) (w 0xd4c1fb83d6817f 0x59423f808082c7 0x2fc01b80630103 0x144438868c80c7)) (q (w 0x1dc40740518e06 0x1bcc4f186730e52 0x26442c6858f0646 0x2fe18781650812) (w 0x65e0b2873102f5 0x1b04397829902a1 0x1c540b281970e3e 0x1f6442a86ce82a3))) (q (q (w 0x16340e785df0f0e 0x17e420485e90c52 0x19cc38341978e66 0x26ec09487e30292) (w 0xc3c4c881790b1e 0x19435e4149903a 0x169c2ba86cf0d82 0x112406689e1094a)) (q (w 0x522032c4090b1a 0x17a40e7806506ae 0x54438a85f9032e 0x1e12032c0370996) (w 0x5261ab8747118e 0x1ccc3a387870eb5 0x5262fc86290292 0x5242fc85e90325)))) (q (q (q (w 0xdc032848911c6 0x654244817e80cb 0x19405983fd0746 0x20ea032c03702ca) (w 0x5262f486290222 0x1c1a0a8c607096d 0xb341334135826a 0x17f422d84b6832f)) (q (w 0x3220ccc7e50942 0x68601b801f1126 0x68e03184c900ca 0x18cc229807d0e05) (w 0x1bf42d2802a80fb 0x68c38a875b00fa 0x7f439986330b12 0xae03280630992))) (q (q (w 0x4a417e80fb0065 0x136a019c5f90bd2 0x37c0b840658b0e 0xac23e803680fb) (w 0xac23f80be81f7 0x2fe07d803700c6 0x5bc05389870895 0x5c409084a4814f)) (q (w 0x10242c685f90bd2 0xac04080368243 0x13240d040bf817e 0x64a05fc063017e) (w 0x2fc2fc85e901f6 0x21c41b686a681f7 0x634381888d00a2 0x1ccc07181650322))))))) (q (q (q (q (q (q (w 0x3ec05f8703000a 0x4b2015c0370056 0xde20485fb0276 0x15ca028c98d0de5) (w 0x18f40c540bf9072 0x263c32240498092 0x96c0e5863d02de 0x1bcc3ad87c70f46)) (q (w 0x12414f827700de 0x18cc2c484090b1a 0x20e40a640498056 0x92c02840fb8ae6) (w 0x26540b7864500ba 0xbec0e5801303de 0x1e8c12d811305f2 0x9dc3e382c10232))) (q (q (w 0x17a43ad80fb0e06 0x1624204858d0bf2 0x1243a3802b0c66 0xc8c38240138e2a) (w 0x14632880e68093 0x144405381370266 0xc8c379871b11aa 0x59414f85730016)) (q (w 0x10242c685f90bd2 0x10cc39289910b8a 0x21fc09b80c681cf 0x255c0ad82fb03a2) (w 0x52c37981190226 0x39c0378703111a 0x17a4392874f01d6 0x1624204858d0bf2)))) (q (q (q (w 0x1c543ad802b0c66 0x131c19181e0818f 0x1bcc24480c281cf 0x1cca075c1650646) (w 0x44c44080cd127a 0x22340a587030012 0x7c31985890086 0x4c06380eb0e2a)) (q (w 0x116c2ad40138e8e 0x14ac341862f0942 0x1c5c38c870d0e12 0x31e2fc86710c52) (w 0x1cfc3af813b0095 0x1dec16681b08097 0x20ec164855d07e6 0x14ac3f2819905fe))) (q (q (w 0x18a42f4817d0e82 0x1ca2075c5f90ce2 0x15cc00580eb0cf2 0x17e433880c70096) (w 0xb24114819681d7 0x21fc023883b110a 0x1d243a5871f1366 0x17a439c809d0e1e)) (q (w 0x10242c685f90ce2 0x3ee00989910b1e 0xdc3a0889b0df5 0x31c075804b02da) (w 0xac2fc85e901f6 0x178c48240378026 0x15cc1918003020e 0x66c1ca404b898e))))) (q (q (q (q (w 0x66402586f509de 0x1c4438480f30a56 0x199c31487170e32 0x12e01580130bf2) (w 0x1bcc12e811102b1 0x20ec44281f50646 0x18a42f4875f0e4e 0x31e14f85f90ce2)) (q (w 0xfcc16682290b09 0xbfc41d82c90aba 0x3ae3a9852b0332 0x4cc053813100a1) (w 0x144403b837f026e 0xc8c37989050242 0x1714204858d098e 0x2c0758003053e))) (q (q (w 0x19c44c8858f0ae6 0xe2fc85e90c52 0x1ca42e782ff0abd 0x17e433880c70006) (w 0x1c6c03a844a8007 0x9dc08182bb0eea 0x1d7c382883b110a 0x21fa028c5f90bd2)) (q (w 0x754133857f130e 0xbe417d81d903de 0x1c1c13b81190f46 0xb342ea40758ea6) (w 0xbfc41d82c90aba 0x62403a852b0fca 0x12c001816d00a2 0x17e433886290bd2)))) (q (q (q (w 0x18cc2c484090b1a 0xac27a80370026 0x1d2433c874a8007 0x19c400180378e1e) (w 0x1cfa001c0130bf2 0x122025c75f036e 0x12c0f082450206 0x13d438b875f05fe)) (q (w 0x116c22f855a8093 0x17e433886830c5e 0xe741d584fe8097 0x1c64295804b0e1a) (w 0x612025c4f5098e 0xbe417d803d0cf6 0x62438381191022 0x1f2c0788733017e))) (q (q (w 0x5943a089f513ce 0x10242c685f90bd2 0x26442c786330b12 0xf417f853e807b) (w 0xbe406f8994807b 0x294408826504c6 0x11c38381350232 0x141c0c485090416)) (q (w 0xe74073824509fe 0x124025803d03c2 0x19c42f484f5098e 0x163c31985890bf2) (w 0x19c401b802b1322 0xe00180130bf2 0x1a0c285833b07d9 0x183c0cc80b50ada)))))) (q (q (q (q (q (w 0xde2e585cd0b92 0x116c32783a90d05 0x4640b98543061a 0xdc13e829f0582) (w 0xb240188523015e 0x199c31c86570c76 0x18cc18a85f30c5a 0x14ac20486810bf2)) (q (w 0x1c6438886af1322 0x13e2018c7170e26 0x1d6a01bc2110a1a 0xc43ae82ff0a7e) (w 0xe00180130056 0xc387817f0e91 0x269c1be40038026 0x198c21182e509f2))) (q (q (w 0xbe417d85850c9a 0x13e2009c6330cae 0x19a018c211046e 0x189400981f703de) (w 0x1602009c4c302f2 0x5bc1be800d007e 0x9ec17382e5094a 0x16140e086630846)) (q (w 0x10242c682f905f6 0xb4a006c6330cae 0x594366814f04f6 0x1c5424989910b1e) (w 0x1c52001c75d0006 0xe001875b005e 0x44a01ec47d12cd 0x51434d403f81c6)))) (q (q (q (w 0x5ba023c7030e8e 0x3840224049904a 0x163432482dd05be 0x11620485fb0c32) (w 0x12e00287e70e65 0x594395809d0006 0x1cfa028c003032a 0x1c32033c75105be)) (q (w 0x19c3bb82df0cf2 0x24c43e849313ea 0x19c4399816502ce 0x1420486190bf2) (w 0x1ccc3f3873e80cf 0x21ec4ba4075800a 0x1440c385bd0d92 0x24e015800302ca))) (q (q (w 0x1ccc04980450e79 0x1440338075000a 0x116392802b0006 0x19e0c6819102bd) (w 0x144033813b0e79 0x1cf2022c0450006 0x11600180450096 0x5940c3803d0059)) (q (w 0xbc0018045032a 0xc0ca870f07fa 0x114001808102ca 0xbe29b83428007) (w 0x1cf431e81530e49 0x14dc300403d8e8e 0xf441a288bb0892 0x1c544d985a30c12))))) (q (q (q (q (w 0x1bcc392873d00ee 0x3e404f40458646 0x10d44e5871d10fa 0x182c0b2866d086e) (w 0x16342a380db01c2 0x26ac3a387330812 0xfba022c4cb008a 0x1c5438187b3092e)) (q (w 0xf402288bd0c7a 0x1dac40f404b8006 0x163437d82dd1346 0x14620485fb0c32) (w 0x1c54028863d0c4d 0x114422684090b1a 0x43438e40518cda 0x19c028874680cf))) (q (q (w 0xf4022804b0e66 0x147a01ec4cb0006 0x1c5417f83230c3e 0x1d1c39e87250eba) (w 0x1c0c17f87b2808b 0x12e31e875d0e2a 0x1f201ec03d008a 0x19ec07b404580e6)) (q (w 0x19d432282f905f6 0x17a4381805f0236 0x4ec31985890bf2 0x60438a873d0e4a) (w 0xac4092881c80a3 0xc0288553055e 0x17e001805100fe 0x12639880490d99)))) (q (q (q (w 0x13d40b288e30179 0x19e001838b09d6 0x15443b1852901ad 0x137406682b3016e) (w 0x13d4471835711d2 0x1ad405e88e306ce 0xc8c379883500ee 0xc27a81650eba)) (q (w 0x19e028805f00ce 0x1260b288e30091 0x50203ac15d0191 0x13ac024407d819e) (w 0xc8c37980770006 0x522024c0510e2a 0x97c12e80b70ec6 0xbfc01c85bf00fa))) (q (q (w 0x27943ae80750d6a 0x1dc26484cb053e 0x13240f186f3106a 0xc02f80670092) (w 0x54201cc71500a2 0x2243f280e107e6 0x1ccc0bd85f90c52 0xe639287150072)) (q (w 0x97435a80d1037d 0x144438d80ad04be 0xc8c379828300ee 0x1c5400185f90bd2) (w 0xfcc07740498072 0x3fc2d3816f01c2 0x3ba02fc4090b1a 0x1cc036858301fe))))))))) (q (q (q (q (q (q (q (q (w 0x18641a4889900be 0x1ccc3a7805f8812 0x1c9401c87150092 0xc415040398e8e) (w 0x17da018c4c30026 0x114414a806d0fca 0xd24071889f008a 0x1c4438486f50bbe)) (q (w 0x10242c685f90c52 0x189c09981168093 0x19e204858d01c6 0x1742036c1030eb1) (w 0x110c06681cb0806 0x13ac1ab88e909ba 0x1d6460881c80e7 0x149c294840302ad))) (q (q (w 0x1d4260807d8a46 0x1c0c319865704ee 0xc02880390e2a 0x19e03387248103) (w 0x20439987030e2a 0xd6445640818072 0x16433a8009014a 0x26442c786330b12)) (q (w 0x13d41228225103a 0x261c42b83ea8113 0x171431985890a22 0x10242c680451322) (w 0x5c2b187548127 0xc408040178e9e 0x2243a787550063 0x155c29e80930de6)))) (q (q (q (w 0x18ec31986570c72 0x25ac00184c7062a 0x14438187150066 0x1bda044c0810072) (w 0x12403386ff00be 0xe404080890e66 0x17e01c87028093 0xaec11681330ff9)) (q (w 0x1dd43d980d5057a 0x1d7433a82ff1076 0x26442c785f90bd2 0x9dc204858d008a) (w 0x12402f80458e2a 0x114381405f8e4a 0x7c404240458e4a 0x2061ab881c80cf))) (q (q (w 0x111c22484150379 0x4cc03382ac810b 0x252033c2771012 0x100c029408982d2) (w 0x3640ce834c80a7 0x87a04ac0e301be 0x1de4020822d0b02 0x36406f816b0b86)) (q (w 0x1c3416f87088083 0x49a04ec8950e22 0x42c42586df0a52 0x27e3198657121e) (w 0x242052c4c50a4d 0x9141944091848a 0x2b612b86f2814f 0x2412057c24511cd))))) (q (q (q (q (w 0x91426c40b5848a 0x2f612281e0816f 0x1bca05fc1df0de5 0x91440140c78f9a) (w 0xa61228028819f 0x13ca002c0050e65 0x10340ba4087810e 0xe00186e281a3)) (q (w 0x1d3c2eb84a90f45 0xc38a82771322 0x16d435540d78eb6 0x141a06dc5530a9e) (w 0x243c1ce848d015a 0x131c30285a90686 0x38644086e2815b 0x26442eb871504ee))) (q (q (w 0x174477863c81cf 0x1ccc313889f0246 0x1e2c05686e301d7 0x1d1a077c0d71322) (w 0x3be07786e30092 0x3ba076c04901d9 0x29a077ca1301d2 0x3ce07780f1853e)) (q (w 0x15e207bc90f0b8d 0x25443f3800b027a 0x1cf4004895704ea 0x21c011871510ae) (w 0x2f430280f70e66 0x175c2e2829f098e 0x3bc07980d71322 0x9d407285788047)))) (q (q (q (w 0x20dc15c80db0e66 0x52c4ab82ad12a2 0x1d3c38a88570e4a 0x26442eb85c5053e) (w 0x3bc01186330cae 0x284c073402381ae 0x1b540718220810f 0x1a9c28281b908fa)) (q (w 0x26443c58087057e 0x35c05687330f7a 0x247442240e78046 0x1eec35086c512ee) (w 0x185c17e849308fa 0x9dc04382bf0146 0x39c4c8858f0f16 0x35c27a80ad0e66))) (q (q (w 0x8d42a540878046 0x100c1c085291096 0xae440480cd088e 0x175c38a827701b6) (w 0x35c31986571322 0x11f404e40ad810e 0x284c36a409d81c6 0x1ccc0438023013a)) (q (w 0xfc3714087815a 0x189c0078994807f 0x1aea04ec89f018a 0xbec17e809d0926) (w 0xfc15d80a30c2e 0x26442c785d70f16 0x21c509803f057a 0x8c27a80ad0e66)))))) (q (q (q (q (q (w 0xfc5098060807f 0x186078803f8046 0x6cc08f80970f81 0xae415f80cd0d6a) (w 0x9dc42b8957055a 0x8c14f80610e2a 0x8e01f89910bae 0x8c27a81030eb9)) (q (w 0xe74454403f8e2a 0x2f402586e280c3 0x21e2638023053e 0x1d1c043805f0dc5) (w 0x48c0604097807e 0x33c3d986b5019a 0x215c17f8083055a 0x9dc011829f0eba))) (q (q (w 0x20e4c885d70e2a 0x97c15d850f0ac1 0x221441d87e504ba 0x25c041875d0e4a) (w 0x1c542fc85e90c52 0x8c27a803f0e8e 0x82c08e85008107 0x2cc13b802d0eea)) (q (w 0xb604184c70046 0x37403440979426 0x163c2eb8005019a 0x18dc20880a4813b) (w 0x28e2c2857f0af2 0xaf415d81d503a6 0x48c04e85ef055a 0x1dd43d980d5041a)))) (q (q (q (w 0x1c5413b875d05fe 0x175c2c78657005a 0x1404b89910c66 0xb601184f50106) (w 0x20e25f88f90959 0x6cc18788610d69 0xfa041c083035e 0x1c9201fca1301d2)) (q (w 0xa7c04386e30126 0x8c041803f0e2a 0x3a4016c0d7005a 0xab40ea874e810f) (w 0xbfc3d98123013a 0x21c38a82770eba 0xfc4c885d7005a 0x17402940238046))) (q (q (w 0x1cf2016c8ef1052 0x48c016403f8b26 0x17a442f402d8c4e 0x1b8a029c5f90ce2) (w 0x21e01180631426 0xbec17c81ef021d 0x175c0bc862512ae 0x63a049c2771322)) (q (w 0xa1a04bc7471056 0x1b8c14f8097000e 0x21c160802300c6 0x27a42ef8746812f) (w 0x64a04bc75b012e 0x17e414385e90926 0x1d6c04b829f0582 0xcbc126828a812f))))) (q (q (q (q (w 0x1a409186230c8a 0x163c06680dd12ae 0x144c885ef0bae 0x10e42f3406984ee) (w 0xbfc2f985d70b1e 0xb040348714814b 0x8c03180870dc6 0x104429340ad812e)) (q (w 0x16c40e984c50b02 0x2740e0857f055a 0xbb406a8123041a 0x175c2c786570c46) (w 0x18cc19682bd0576 0x1c5c13b80691322 0x1b8c04b8005015a 0x8c03184cb09ea))) (q (q (w 0x3940584063810e 0x25e10680a2810f 0x264403480a50dcd 0x97417c806480d3) (w 0xb043e3817913d2 0x1fe41b784da80cb 0x1ccc032874713d2 0x163401640658582)) (q (w 0x13d414f88db01da 0x1d4016c733014e 0x1d614f80630046 0x1d4051c0930da9) (w 0xa7c01180a70996 0x8c085804880eb 0x1ccc07180988093 0x132c03a80a30092)))) (q (q (q (w 0x12614f8023014e 0x236c01e858d01d5 0x24cc0e440758046 0x2fc06380490572) (w 0xa7c0318023014e 0x18c039881c8093 0xb2039c4c10046 0xb60248073053e)) (q (w 0x154a024c4cb0125 0x1b5402482b900fe 0x18c01180a7005a 0x42c01e402d853e) (w 0x109c0ab403d8046 0x12645e83430a6e 0x1b8c016803d00e9 0x1fc057402d8e8e))) (q (q (w 0x18c14f8891007b 0x211c29140738046 0x195c38a8277103a 0x284c03984c10c66) (w 0x1ce0318023005a 0x199414380070d35 0xd0c29b854f0572 0x42c47e8a130a26)) (q (w 0x12d40684075917a 0xa7c0e4873d0b56 0x18c448808f00ff 0x1ea2047c7330046) (w 0x14041da84eb005e 0x70c28a823f015e 0x1d4047802f838e 0x8c0168a13053e))))))) (q (q (q (q (q (q (w 0x1f2016c07300c6 0x18cc32b871504ee 0x1d626080630046 0x1ccc38a840f0e79) (w 0x195c039802d00ea 0x284c065402d8c66 0x72201ec891007a 0x2fc06387cf0b56)) (q (w 0x52c03f40739426 0x8c14f80051122 0xf4039802f00c6 0xb40118063053e) (w 0xf62d58056805f 0x148c13b84890635 0x2074275854b0a52 0xbc31986570982))) (q (q (w 0x15e0318023005a 0x1418d840f105d 0x148c04d868080e7 0x159a03ac6330cae) (w 0x14a427681c90a2a 0xf40d386b500ea 0x18cc32b805700e6 0x8c031802f0982)) (q (w 0x103a01ec02d000a 0xbc02b8739020a 0xb4002803d0e1e 0xbe27587c0805b) (w 0x22440e485390a96 0x31c01780ae807b 0xb2017c03d0386 0x14a403a403d88fa)))) (q (q (q (w 0x1ccc3e084eb0a96 0xb401784c10092 0xf414f802300c6 0x23ca016c02d091e) (w 0x284c059402f89aa 0x1c54029875c807b 0x25a024c02d00c6 0xaec15e82ed01aa)) (q (w 0x195c0438069065a 0x264431985d70b1e 0x122029c277000a 0x14c509805781d2) (w 0x13d402b81650e2a 0x12401680230996 0x24f41ae80248047 0xb60218008804b))) (q (q (w 0x382012c01f004a 0x26442eb89650572 0x12604683548087 0xae41ee83650aa5) (w 0x1ccc44f888100ba 0xd0c02180490dc6 0x175c3c584850902 0x9439980031322)) (q (w 0xb2021c71504ee 0xdc211402d803e 0xaec32f85e50986 0x22044c3813700ce) (w 0x1e2c071889f0c4e 0xc5431d89910bae 0x19ec319865704ee 0x1d7437181010eea))))) (q (q (q (q (w 0x17e42f4806d0e9e 0x12613b89910bae 0x10c024800b0059 0x8c01287330e2a) (w 0x112005c0030a7a 0x1d1a012c6e3053e 0x10e00586e300be 0x18f4009832b0f65)) (q (w 0x18ec3a787550202 0x155c29e8023062a 0x1b6c04f8732808b 0x9dc0218003008a) (w 0x8c31986570e2a 0x10c14f804a808b 0x1b8a022c6e3008a 0x10e021804500a2))) (q (q (w 0x38c05d8137004d 0x9dc00289910bae 0xc5431d80370dc6 0x130c29384110a46) (w 0x1413b86330cae 0x130c2a6872b00f6 0x1437580a1007a 0x8c31986570086)) (q (w 0x18e4018874e804f 0x18cc32b83150c76 0x9e50980268063 0x9a01bc08b0e9d) (w 0x284c005403d88fa 0x2c01e80248017 0x124c365400b9426 0x284c01186e10066)))) (q (q (q (w 0xc2012c0270e2a 0x284c01280030a7a 0x9638a80230aae 0x3f40c98083002d) (w 0x2c38a8277004a 0x195c2fc85e9053e 0x2e01380230c66 0x2e0058a1301d1)) (q (w 0x1ffc2d6827910dd 0x960118754802f 0x7544c0832b12ad 0x943a782770d46) (w 0x26442eb85c50e2a 0x3c033400b8016 0x227c313800f826e 0x222a012c0c501c6))) (q (q (w 0x24c14f802b1426 0x9437140278996 0x3c25240258e66 0x175c13b82ad0b4e) (w 0x111c06686e31322 0x153c29483810806 0x9404982b904ee 0x2c2658715004e)) (q (w 0x284c4c885d70f16 0x29c007ca1301d2 0x1c4154025853e 0x1b343ad87c700ca) (w 0x132c14f819f05fa 0x13244788496804f 0x1cf41c28a0e8057 0x1a6c00387330912)))))) (q (q (q (q (q (w 0x1b340158725009a 0x1d5410a86a305fa 0x17ec4c885c5004e 0x1b32003c2770812) (w 0x1d5435182fd0926 0x8c007800b000e 0x1e38a8277004a 0x1c3aa82150765)) (q (w 0x8c007871504ee 0x22404e86e2800f 0x1a8c0958123065e 0x9dc3aa89e5101a) (w 0x3c4c885c50e2a 0xc42003c0070046 0x2334274400b84de 0x8cc12f800a801f))) (q (q (w 0x175c0bc8625054e 0x9743c6400b9322 0xc242b24023841e 0x17e42f483350c4a) (w 0x26b2012c6330c72 0x1c3814027857a 0xa018c9ab0057 0xaa001c02b064a)) (q (w 0x29c0184033864a 0x1b8c4d1873c807b 0xc5405a861d06fe 0x181407b8733085e) (w 0xc426380bd0006 0xfc3ae40438e2a 0xc426380bd008b 0x10e38a80430dc6)))) (q (q (q (w 0x207424681630121 0x1cf2024c01f073a 0x1b8c3a3804b81ea 0x6c01880490e2a) (w 0x1360218003007a 0x1a0c1f0802f10b5 0xc01880bd0e8e 0x1d02017c04d0086)) (q (w 0xc401f874701ea 0xbc0268043007a 0x1f02017c6e30e2a 0xbc00180430032) (w 0x1c5402286e28033 0x10c0a180310032 0x1b8c4e18019805e 0x32200cc01900b6))) (q (q (w 0x7c01e80030036 0x1e400682f0805f 0x1d5401b863d0026 0x18ec2e2874f13ca) (w 0x14f418a89910bba 0x1c5401880190006 0xfc38a400d805e 0xbc3718031001a)) (q (w 0xc00d802c801b 0x3438a87470096 0x30a006c6e3007a 0x1cf43c8869b136a) (w 0xd43aa8009003e 0xc01e801b0e2a 0x1b8c00680310032 0x1bf2001c03301d2))))) (q (q (q (q (w 0xc00386d300be 0xc01c86e2800f 0x249a003c033000e 0x1b8c46a80c30042) (w 0xac19280031322 0xcc07480070062 0xa003c2e30007 0x88c001400d8626)) (q (w 0x6611380028027 0xa00dc2f50005 0xfc4001402b863a 0xbe1908002805b) (w 0xa018c00712f9 0x1c09f40338a2e 0xe63d28002806b 0x102001c1150005))) (q (q (w 0x1c005403d800e 0x2ac3808526800f 0x1b4a005c0d90152 0xd1405c403f8f8e) (w 0xfe01f86e48083 0x1b8c021c20700dd 0x25a2025c02d008b 0x1c0c3718857111a)) (q (w 0x18cc2c4804b000a 0xf40b74005805a 0x25b430b403d8b4e 0x7a402a82bb127e) (w 0x1ccc0f680e312d2 0xe439e80f70392 0x2354038860511de 0x1f142c4803d00ba)))) (q (q (q (w 0x10242b586330b1a 0x1c0c3718005098e 0x13d401688570e9e 0x37c18387fe8073) (w 0xa40bc825f0016 0x8c15080070c4a 0x19543e28783025e 0x1d5418a856b0cfa)) (q (w 0x1d3c42b8039006e 0xb42ab86e30e06 0xa9a003c0050a7a 0xc2005c26f0576) (w 0x16ec49f8617061a 0xdfc0f98001132e 0x1843b7873d1156 0x17446a807100d6))) (q (q (w 0x1a6c3ae84f5007a 0x15ac3e286e3107a 0x8c01380248003 0x4011c0370eaa) (w 0x1f143c185890016 0x10242b586330b1a 0x1c0c3a7875d10ae 0x14f401684c7000e)) (q (w 0xaaa002c0e9000a 0x2c3e3844b1316 0x1dc319858913b6 0x83c007400780d6) (w 0x3e3bc85c303ee 0x13c2012c0430059 0xae42a582ab019a 0x9e29c81c51266)))))))) (q (q (q (q (q (w 0x9c39988eb12d1 0xb4319858903aa 0x14012874f0a72 0x16340ea8000804b) (w 0x131c012874f0812 0x1b8c0168005050a 0xdac04a40018e06 0x3428c8042804b)) (q (w 0x14f4011875c801b 0xa140ea800d008a 0x1d3c2b587830f8a 0xb400087030dc6) (w 0x22000c0e9000a 0x33440a893d12ba 0x16343138733094a 0x5bc46a81230812))) (q (q (w 0x16340008123098e 0x1c0c371802d0812 0x204c01284ce800b 0x7542b58783006e) (w 0x12940b7806b0e9e 0x4006c1230a22 0xb400284090b1a 0x148c13c87fe8047)) (q (w 0x170c007852b122a 0xdac31986570a66 0x1e0c4ef81d50cfa 0x5415540258ad6) (w 0x162400780250ed2 0xdac31986570a66 0x1e0c4ef81d50cfa 0x13c1ef40258ad6)))) (q (q (q (w 0x9240c1803e804f 0x9c36b83cb09fa 0x1764410802500ba 0x1e0c4ef84e10dce) (w 0x1b8433e83450ad6 0x401186df03aa 0x19f2011c02d000a 0x1e2c0064025825e)) (q (w 0x5a006c02d1322 0x9243e3862503f2 0x18e44ef86570022 0x2c012820f0c66) (w 0x464c885d703aa 0xaac13c80150b01 0x24fc00782c10f46 0x1714005801104a6))) (q (q (w 0x9410b89910bae 0x18cc31c89df06d6 0x1b842ec81d50cfa 0x8c2ab800d0dbe) (w 0x1c0c002802d0002 0x1ccc4aa87248003 0x1dc2528627019a 0x1d1a002c9910f16)) (q (w 0x2e4e9803b0926 0x81c478881d0e7a 0x1324265810b0e66 0x4002816b00ee) (w 0x3601688bf005a 0x1e2c25286270455 0x92c3e3400f9322 0x1e03b8727000e))))) (q (q (q (q (w 0x11241a2808102a9 0x334204860b0e4a 0x169c07187330216 0x5608482528023) (w 0x1b8c000800d0021 0x5dc024400d8e06 0x1cf424280848023 0x11c07f84a10272)) (q (w 0x5439982610eb6 0x18a42e280cd01c6 0x17e44c885a70e4a 0x5e3718001005a) (w 0x5a011c1470e65 0x1e01686e3000e 0xc0e480130035 0x16ac49284470502))) (q (q (w 0x34c0b781230d6a 0x26442d3878b019a 0x1c00086e3001a 0xb446a86e30046) (w 0x132c005800e8007 0x4439e80e30786 0x42c399802300ba 0x1b8c000800d005a)) (q (w 0xe6a001c7030006 0xe5c019851b0032 0x1ad446280850012 0x169c06680d300b2) (w 0x24fc2628532800f 0x1d7439e84750c6a 0x195c06f801502de 0x18cc2d385c50f16)))) (q (q (w 0x51c39980071322 0x401684f50996 0xb446a86e30006 0x112c15d886a800f) (w 0xe241c2898b006a 0x1d5422483450eda 0x37c06c80cd002a 0x1d740b785f30c16)) (w 0x10242c6889f0e66 0x1c4c885c50b4e 0x2354392802d0006 0x3c6e3005a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126456052301856),(1,139100436021280),(2,69817495436279719643004943),(3,927841589400100896),(14,70730683825116388485349511),(15,14698537099),(16,15100780689),(21,183),(22,46),(23,159),(29,252569087823042508302728814614),(32,109407514583062),(44,1794195),(91,8523413684433464639535),(116,1294369),(133,15503909071),(176,15503843414),(695,68725986951200),(723,17594266599438),(973,86871082655759),(976,1013423728900579470),(1013,1040445877024596103),(1143,1058466322848104590),(1257,119857236664347)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0x2e2d380e302c1 0x36000810b000d 0x274c01d80210e8d 0x34399879b0e7a) (w 0x14091816b11de 0x1741e184cb005a 0x3600080070016 0x1e841f0856f0e8d)) (q (w 0x164004835f0fd6 0x10405b4009803e 0x1e6c004801d0e7a 0x42c002873302d6) (w 0x2c02e800d0992 0xc003875d005a 0xac38186e30002 0x2f01d2)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h95 h96 h97 h108 h110 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1008 82),(R Z2060 u120 120),Z3651⟩,⟨Z333,(R (R Z1285 u81 81) u121 121),(R u110 Z2361 110),Z3885⟩,⟨Z555,Z1506,(R (R Z2748 u119 119) u125 125),Z4045⟩,⟨Z777,Z1854,Z3325,Z777⟩⟩,⟨⟨(R u65 Z126 65),Z1053,(R (R Z2116 u97 97) u121 121),Z3738⟩,⟨Z404,Z1343,(R u63 Z2390 63),Z3918⟩,⟨(R Z617 u108 108),(R u127 (R u95 Z1595 95) 127),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4108⟩,⟨(R u32 Z793 32),Z1894,Z3463,(R u32 Z793 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1113 82),Z2211,Z3801⟩,⟨(R u65 Z452 65),(R u32 Z1401 32),Z2488,Z3949⟩,⟨Z645,(R u98 Z1739 98),(R Z3092 u59 59),Z4132⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u110 (R u98 Z1948 98) 110),Z3539,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z303,(R u32 Z1190 32),Z2241,Z3847⟩,⟨Z530,(R Z1441 u96 96),Z2647,Z3976⟩,⟨(R u110 Z704 110),Z1792,(R (R Z3201 u46 46) u61 61),(R u110 Z704 110)⟩,⟨Z951,Z2011,Z3595,Z951⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1012 82),(R u57 Z2070 57),Z3684⟩,⟨Z342,(R u18 Z1297 18),(R u110 Z2365 110),Z3897⟩,⟨Z562,(R u32 Z1513 32),Z2753,Z4053⟩,⟨Z781,Z1868,Z3333,Z781⟩⟩,⟨⟨(R u65 Z130 65),(R Z1070 u81 81),(R u98 Z2151 98),Z3758⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3928⟩,⟨Z621,(R (R u95 Z1600 95) u96 96),Z2965,Z4113⟩,⟨(R u32 Z797 32),(R u34 Z1906 34),Z3488,(R u32 Z797 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1132,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3813⟩,⟨(R Z509 u66 66),(R u32 Z1407 32),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3955⟩,⟨Z653,Z1763,Z3112,Z4139⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1965,Z3553,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z310,(R (R Z1230 u96 96) u120 120),(R (R Z2299 u46 46) u61 61),Z3860⟩,⟨Z539,Z1455,(R (R Z2673 u50 50) u56 56),Z4017⟩,⟨Z726,(R u34 Z1801 34),(R u63 Z3235 63),Z726⟩,⟨(R Z966 u81 81),Z2026,Z3614,(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1032,(R u57 Z2080 57),Z3716⟩,⟨Z347,(R u18 Z1306 18),(R u110 Z2370 110),Z3907⟩,⟨Z594,Z1525,(R (R Z2779 u50 50) u56 56),Z4059⟩,⟨(R u32 Z785 32),Z1880,Z3341,(R u32 Z785 32)⟩⟩,⟨⟨Z187,(R u18 Z1083 18),(R u98 Z2163 98),Z3764⟩,⟨(R u65 Z434 65),(R u95 Z1373 95),Z2435,Z3934⟩,⟨Z628,(R u32 Z1623 32),(R u57 Z2971 57),Z4119⟩,⟨Z808,(R u34 Z1924 34),Z3495,Z808⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1153 u31 31) u55 55),Z2228,Z3830⟩,⟨Z517,Z1418,(R (R Z2619 u55 55) u59 59),Z3960⟩,⟨Z659,Z1777,(R (R Z3121 u108 108) u123 123),Z4156⟩,⟨Z926,(R Z1983 u55 55),Z3574,Z926⟩⟩,⟨⟨Z317,(R u57 Z1242 57),(R u110 Z2309 110),Z3873⟩,⟨Z544,(R (R Z1471 u31 31) u61 61),(R (R Z2696 u114 114) u120 120),Z4025⟩,⟨(R Z749 u31 31),(R u98 Z1826 98),(R u63 (R u32 Z3268 32) 63),(R Z749 u31 31)⟩,⟨(R u18 Z972 18),Z2039,Z3618,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1043,Z2097,Z3722⟩,⟨Z384,(R u82 Z1328 82),(R u110 Z2376 110),Z3913⟩,⟨(R Z613 u108 108),Z1546,(R (R Z2802 u114 114) u120 120),Z4064⟩,⟨(R u32 Z789 32),Z1887,Z3452,(R u32 Z789 32)⟩⟩,⟨⟨Z194,(R u18 Z1094 18),(R Z2191 u59 59),Z3787⟩,⟨(R u65 Z443 65),Z1394,(R Z2459 u46 46),Z3939⟩,⟨Z633,(R u32 (R Z1631 u31 31) 32),Z3004,Z4124⟩,⟨Z816,(R u98 Z1938 98),Z3505,Z816⟩⟩,⟨⟨Z287,(R Z1178 u119 119),Z2233,Z3839⟩,⟨Z524,Z1429,(R (R Z2641 u119 119) u123 123),Z3970⟩,⟨Z669,Z1781,Z3195,Z4161⟩,⟨Z937,(R Z2006 u111 111),Z3582,Z937⟩⟩,⟨⟨Z328,(R u57 Z1251 57),(R u110 Z2356 110),Z3881⟩,⟨Z548,(R u32 Z1501 32),(R (R Z2722 u55 55) u61 61),Z4039⟩,⟨(R u95 Z758 95),(R u98 Z1838 98),Z3317,(R u95 Z758 95)⟩,⟨(R u18 Z985 18),Z2046,Z3635,(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1009 82),Z2064,Z3668⟩,⟨Z335,(R (R Z1286 u81 81) u121 121),(R u110 Z2362 110),Z3886⟩,⟨Z556,Z1508,(R (R Z2750 u119 119) u125 125),(R (R Z4046 u56 56) u120 120)⟩,⟨Z778,Z1855,Z3327,Z778⟩⟩,⟨⟨(R u65 Z127 65),Z1058,(R u34 Z2125 34),Z3739⟩,⟨Z405,Z1344,(R u63 Z2392 63),Z3919⟩,⟨Z618,(R u127 (R u95 Z1597 95) 127),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4109⟩,⟨(R u32 Z794 32),Z1898,Z3464,(R u32 Z794 32)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1115 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3803⟩,⟨Z455,Z1403,(R u57 Z2499 57),Z3950⟩,⟨Z646,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3093 u59 59),Z4135⟩,⟨(R u82 Z906 82),Z1958,Z3540,(R u82 Z906 82)⟩⟩,⟨⟨Z306,(R u32 Z1196 32),Z2242,Z3849⟩,⟨Z531,Z1447,Z2655,(R (R Z3977 u56 56) u120 120)⟩,⟨Z718,(R Z1795 u97 97),(R u110 Z3220 110),Z718⟩,⟨Z961,Z2013,Z3596,Z961⟩⟩⟩,⟨⟨⟨Z88,Z1023,(R u57 Z2074 57),Z3686⟩,⟨Z344,(R u18 Z1299 18),(R u110 Z2367 110),Z3901⟩,⟨Z564,(R u32 Z1514 32),Z2761,Z4054⟩,⟨Z782,Z1872,Z3335,Z782⟩⟩,⟨⟨Z172,Z1076,(R u98 Z2152 98),Z3759⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R u63 Z2399 63),Z3929⟩,⟨Z622,(R u32 Z1617 32),(R u57 Z2966 57),Z4114⟩,⟨Z804,(R u34 Z1911 34),Z3489,Z804⟩⟩,⟨⟨(R u65 Z233 65),Z1135,(R (R Z2222 u111 111) u123 123),Z3816⟩,⟨(R Z510 u66 66),(R u32 Z1411 32),Z2594,Z3956⟩,⟨Z656,Z1764,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4140⟩,⟨Z917,Z1971,Z3559,Z917⟩⟩,⟨⟨Z314,Z1235,(R (R Z2300 u46 46) u61 61),Z3861⟩,⟨Z541,Z1464,Z2681,Z4022⟩,⟨Z735,(R u34 Z1802 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z735⟩,⟨(R Z967 u81 81),Z2029,Z3615,(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1037,(R u57 Z2083 57),Z3718⟩,⟨Z349,(R u82 Z1316 82),(R u110 Z2371 110),Z3908⟩,⟨Z597,Z1533,Z2787,Z4060⟩,⟨Z786,Z1881,Z3424,Z786⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1087 18),Z2170,Z3765⟩,⟨(R u65 Z437 65),Z1375,Z2453,Z3935⟩,⟨Z630,(R u32 (R Z1628 u31 31) 32),(R u57 Z2972 57),(R (R Z4120 u56 56) u120 120)⟩,⟨Z810,(R u98 Z1932 98),Z3496,Z810⟩⟩,⟨⟨Z244,(R (R Z1154 u31 31) u55 55),Z2229,Z3833⟩,⟨Z518,Z1423,(R (R Z2620 u55 55) u59 59),Z3964⟩,⟨Z663,Z1778,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4157⟩,⟨Z934,(R Z1984 u55 55),Z3575,Z934⟩⟩,⟨⟨Z318,(R u57 Z1245 57),(R u110 Z2311 110),Z3874⟩,⟨Z545,(R (R Z1473 u31 31) u61 61),(R (R Z2699 u114 114) u120 120),(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z750 u31 31),(R u98 Z1828 98),(R u63 Z3270 63),(R Z750 u31 31)⟩,⟨(R u18 Z974 18),Z2041,Z3619,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1044 u17 17),Z2103,Z3724⟩,⟨Z400,(R u82 Z1329 82),(R u110 Z2380 110),(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z614 u108 108),(R Z1548 u96 96),(R (R Z2805 u114 114) u120 120),Z4103⟩,⟨Z790,Z1888,Z3456,Z790⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1103 82),(R Z2193 u59 59),Z3789⟩,⟨(R u65 Z446 65),(R u32 Z1395 32),Z2460,Z3940⟩,⟨Z634,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3016 u114 114) u121 121),Z4127⟩,⟨Z818,(R u110 (R u98 Z1942 98) 110),Z3521,Z818⟩⟩,⟨⟨Z288,Z1182,Z2235,Z3840⟩,⟨Z525,Z1430,(R (R Z2642 u119 119) u123 123),Z3971⟩,⟨(R Z694 u46 46),Z1789,(R (R Z3198 u46 46) u61 61),(R (R Z4163 u56 56) u120 120)⟩,⟨(R Z940 u17 17),(R (R Z2008 u111 111) u119 119),Z3589,(R Z940 u17 17)⟩⟩,⟨⟨Z329,(R u57 Z1254 57),(R u110 Z2357 110),Z3882⟩,⟨Z550,(R u32 Z1502 32),(R (R Z2724 u55 55) u61 61),Z4040⟩,⟨(R u95 Z762 95),(R u98 Z1841 98),Z3318,(R u95 Z762 95)⟩,⟨(R u82 Z998 82),Z2052,Z3639,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1010 82),Z2065,Z3670⟩,⟨Z336,Z1288,(R u110 Z2363 110),Z3895⟩,⟨Z557,Z1510,(R Z2751 u125 125),Z4048⟩,⟨Z779,Z1866,Z3328,Z779⟩⟩,⟨⟨(R u65 Z128 65),Z1065,(R u34 Z2132 34),Z3741⟩,⟨Z406,Z1349,(R u63 Z2394 63),Z3923⟩,⟨Z619,(R u127 (R u95 Z1598 95) 127),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z4110 u56 56) u120 120)⟩,⟨Z795,(R Z1900 u97 97),Z3465,Z795⟩⟩,⟨⟨(R u1 Z213 1),Z1129,(R (R Z2218 u108 108) u111 111),Z3806⟩,⟨Z486,Z1404,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3951⟩,⟨Z648,Z1746,(R Z3094 u59 59),Z4136⟩,⟨(R u82 Z907 82),Z1959,Z3543,(R u82 Z907 82)⟩⟩,⟨⟨Z308,(R u32 Z1199 32),Z2276,Z3854⟩,⟨Z532,Z1452,Z2656,Z3979⟩,⟨Z724,(R Z1796 u97 97),(R u110 Z3222 110),Z724⟩,⟨Z963,Z2016,Z3602,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1025,(R u57 Z2076 57),Z3691⟩,⟨Z345,(R u18 Z1302 18),(R u110 Z2368 110),Z3902⟩,⟨Z565,(R u32 Z1515 32),Z2762,Z4055⟩,⟨(R u32 Z783 32),(R Z1875 u33 33),Z3337,(R u32 Z783 32)⟩⟩,⟨⟨Z184,(R u18 Z1077 18),(R u110 (R u98 Z2160 98) 110),Z3762⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R u63 Z2401 63),Z3930⟩,⟨Z624,(R u32 Z1618 32),(R u57 Z2968 57),Z4115⟩,⟨Z805,(R u34 Z1917 34),Z3491,Z805⟩⟩,⟨⟨(R u65 Z237 65),Z1141,Z2224,Z3817⟩,⟨Z512,(R u32 Z1412 32),(R (R Z2615 u55 55) u59 59),(R (R Z3957 u56 56) u120 120)⟩,⟨Z657,(R Z1768 u33 33),(R (R Z3119 u123 123) u128 128),Z4153⟩,⟨Z922,(R Z1979 u55 55),Z3561,Z922⟩⟩,⟨⟨Z315,Z1236,(R Z2302 u61 61),Z3866⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),Z2682,Z4023⟩,⟨(R Z747 u31 31),(R u34 Z1810 34),(R u63 Z3265 63),(R Z747 u31 31)⟩,⟨Z970,(R Z2034 u56 56),Z3616,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1038,Z2091,Z3719⟩,⟨Z352,(R u82 Z1319 82),(R u110 Z2374 110),Z3909⟩,⟨Z608,Z1535,Z2788,(R (R Z4061 u56 56) u120 120)⟩,⟨(R u32 Z787 32),Z1882,Z3445,(R u32 Z787 32)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1088 18),Z2174,Z3773⟩,⟨(R u65 Z440 65),(R u95 Z1384 95),(R Z2456 u46 46),(R (R Z3936 u56 56) u120 120)⟩,⟨Z631,(R u32 (R Z1629 u31 31) 32),(R Z2991 u50 50),Z4122⟩,⟨Z812,(R u110 (R u98 Z1936 98) 110),Z3498,Z812⟩⟩,⟨⟨Z275,(R (R Z1155 u31 31) u55 55),Z2230,Z3835⟩,⟨Z519,Z1424,Z2623,Z3965⟩,⟨Z664,Z1779,(R (R Z3123 u108 108) u128 128),(R (R Z4158 u56 56) u120 120)⟩,⟨Z935,Z1997,Z3577,Z935⟩⟩,⟨⟨Z319,Z1247,Z2320,Z3875⟩,⟨Z546,(R Z1498 u125 125),Z2700,Z4034⟩,⟨Z755,(R u98 Z1829 98),(R u63 (R u32 Z3271 32) 63),Z755⟩,⟨(R u18 Z981 18),Z2042,Z3620,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1046 u17 17),(R (R Z2114 u97 97) u121 121),Z3735⟩,⟨Z401,(R u82 Z1334 82),(R u63 Z2385 63),Z3916⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1592 95) 127),(R u57 Z2921 57),Z4104⟩,⟨(R u32 Z791 32),Z1892,Z3460,(R u32 Z791 32)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1107 82),(R Z2195 u59 59),Z3794⟩,⟨(R u65 Z447 65),(R u32 Z1399 32),(R u110 Z2476 110),Z3944⟩,⟨Z638,(R u98 Z1735 98),Z3071,(R (R Z4129 u56 56) u120 120)⟩,⟨Z821,(R u98 Z1943 98),Z3524,Z821⟩⟩,⟨⟨Z300,(R u32 Z1184 32),Z2236,Z3841⟩,⟨Z528,Z1436,(R (R Z2645 u119 119) u123 123),Z3972⟩,⟨(R Z695 u46 46),Z1790,(R Z3199 u61 61),(R (R Z4164 u56 56) u120 120)⟩,⟨(R Z941 u17 17),(R (R Z2009 u111 111) u119 119),Z3591,(R Z941 u17 17)⟩⟩,⟨⟨Z330,(R Z1256 u17 17),(R u110 Z2358 110),Z3883⟩,⟨Z551,(R u32 Z1503 32),(R (R Z2726 u55 55) u61 61),Z4041⟩,⟨(R u95 Z767 95),(R Z1850 u108 108),Z3319,(R u95 Z767 95)⟩,⟨(R u82 Z1000 82),Z2055,Z3641,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1011 82),(R u57 Z2067 57),Z3683⟩,⟨Z341,(R u18 Z1293 18),(R u110 Z2364 110),Z3896⟩,⟨Z558,(R u32 Z1512 32),(R (R Z2752 u119 119) u125 125),Z4049⟩,⟨(R u32 Z780 32),Z1867,Z3331,(R u32 Z780 32)⟩⟩,⟨⟨(R u65 Z129 65),Z1069,(R u110 (R u98 Z2148 98) 110),Z3756⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3924⟩,⟨Z620,(R u127 (R u95 Z1599 95) 127),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4112⟩,⟨(R u32 Z796 32),(R Z1903 u97 97),Z3467,(R u32 Z796 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1130,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3810⟩,⟨Z497,(R u32 Z1406 32),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3952⟩,⟨Z651,Z1751,(R Z3096 u59 59),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u82 Z910 82),Z1962,Z3546,(R u82 Z910 82)⟩⟩,⟨⟨Z309,(R Z1205 u56 56),(R (R Z2297 u46 46) u61 61),Z3858⟩,⟨Z536,Z1453,(R (R Z2670 u50 50) u56 56),Z3980⟩,⟨Z725,Z1799,(R (R Z3225 u125 125) u128 128),Z725⟩,⟨(R Z964 u81 81),Z2020,Z3613,(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1027,Z2077,Z3692⟩,⟨Z346,(R u18 Z1303 18),(R u110 Z2369 110),Z3906⟩,⟨Z584,(R u32 Z1516 32),(R (R Z2776 u50 50) u56 56),Z4056⟩,⟨Z784,(R Z1877 u33 33),Z3339,Z784⟩⟩,⟨⟨Z185,(R u18 Z1081 18),(R u110 (R u98 Z2161 98) 110),Z3763⟩,⟨(R u1 Z426 1),(R u95 Z1372 95),(R u63 Z2402 63),Z3931⟩,⟨Z626,(R u32 Z1620 32),(R u57 Z2969 57),Z4118⟩,⟨Z807,(R u34 Z1918 34),Z3493,Z807⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1151 u31 31) u55 55),Z2226,Z3823⟩,⟨Z513,(R u32 Z1413 32),(R (R Z2616 u55 55) u59 59),Z3959⟩,⟨Z658,(R Z1769 u33 33),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z4154 u56 56) u120 120)⟩,⟨Z924,(R Z1982 u55 55),Z3572,Z924⟩⟩,⟨⟨Z316,(R u57 Z1239 57),(R u110 Z2307 110),Z3868⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),Z2693,Z4024⟩,⟨(R Z748 u31 31),(R u34 Z1811 34),(R u63 Z3267 63),(R Z748 u31 31)⟩,⟨(R u18 Z971 18),(R Z2037 u56 56),Z3617,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1039,Z2094,Z3721⟩,⟨Z353,(R u82 Z1323 82),(R u110 Z2375 110),Z3912⟩,⟨Z612,Z1545,Z2789,Z4063⟩,⟨Z788,Z1886,Z3451,Z788⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1089 18),Z2179,Z3774⟩,⟨(R u65 Z441 65),(R Z1391 u123 123),(R Z2458 u46 46),Z3938⟩,⟨Z632,(R u32 (R Z1630 u31 31) 32),Z3003,Z4123⟩,⟨Z814,(R u98 Z1937 98),Z3500,Z814⟩⟩,⟨⟨Z277,(R u95 Z1169 95),Z2231,Z3837⟩,⟨Z522,Z1428,Z2630,Z3969⟩,⟨Z665,Z1780,Z3177,Z4160⟩,⟨Z936,(R (R Z2005 u111 111) u119 119),Z3579,Z936⟩⟩,⟨⟨Z320,(R u57 Z1248 57),(R (R Z2328 u111 111) u125 125),Z3880⟩,⟨Z547,Z1500,(R (R Z2721 u55 55) u61 61),Z4038⟩,⟨(R u95 Z756 95),(R u98 Z1837 98),(R u63 (R u32 Z3274 32) 63),(R u95 Z756 95)⟩,⟨(R u18 Z983 18),Z2044,Z3632,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1048 u17 17),(R (R Z2115 u97 97) u121 121),Z3737⟩,⟨Z403,Z1341,(R u63 Z2388 63),Z3917⟩,⟨(R Z616 u108 108),(R u127 (R u95 Z1594 95) 127),(R u57 Z2922 57),Z4105⟩,⟨Z792,Z1893,Z3462,Z792⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1109 82),(R Z2196 u59 59),Z3800⟩,⟨(R u65 Z450 65),(R u32 Z1400 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3945⟩,⟨Z643,(R u98 Z1736 98),Z3087,Z4131⟩,⟨(R Z824 u96 96),(R u98 Z1944 98),Z3536,(R Z824 u96 96)⟩⟩,⟨⟨Z302,(R u32 Z1187 32),Z2240,Z3842⟩,⟨Z529,Z1440,(R (R Z2646 u119 119) u123 123),Z3975⟩,⟨Z702,Z1791,(R (R Z3200 u46 46) u61 61),Z4167⟩,⟨Z950,(R (R Z2010 u111 111) u119 119),Z3593,Z950⟩⟩,⟨⟨Z331,(R (R Z1283 u81 81) u121 121),(R u110 Z2359 110),Z3884⟩,⟨Z554,(R u32 Z1504 32),(R (R Z2747 u119 119) u125 125),Z4044⟩,⟨(R Z772 u111 111),Z1852,Z3321,(R Z772 u111 111)⟩,⟨(R u82 Z1007 82),(R Z2058 u120 120),Z3644,(R u82 Z1007 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
