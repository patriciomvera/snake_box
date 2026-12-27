import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2514915 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 12416639129) (lf 3309885) (lf 17314168838)) (node (lf 30238650327047) (lf 58829979639883) (lf 119856431841296) (lf 30238650327047)) (node (lf 2214830105) (lf 1777753) (lf 2214830105) (lf 2214830105)) (node (lf 12684992683) (lf 1630362445917470762) (lf 12684992683) (lf 12684992683))) (node (node (lf 112711552868493) (lf 12685107373) (lf 3391835) (lf 112711552868493)) (node (lf 7969714099905612644488) (lf 15906480331) (lf 102265050841116) (lf 7969714099905612644488)) (node (lf 1482925) (lf 120960977617098) (lf 1482925) (lf 1482925)) (node (lf 97318524510375) (lf 202317119488048) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 113811198713999) (lf 1450145) (lf 3506535) (lf 113811198713999)) (node (lf 14698127515) (lf 1712209) (lf 119858445107246) (lf 14698127515)) (node (lf 126456052433063) (lf 778319) (lf 126456052433063) (lf 126456052433063)) (node (lf 1466419) (lf 3195139) (lf 1466419) (lf 1466419))) (node (node (lf 1466517) (lf 117661570236615) (lf 3219847) (lf 1466517)) (node (lf 17044242358287) (lf 6241820755) (lf 126457662455886) (lf 17044242358287)) (node (lf 58827831894059) (lf 1892455) (lf 58827831894059) (lf 58827831894059)) (node (lf 11437260579116744491030) (lf 3326245) (lf 11437260579116744491030) (lf 11437260579116744491030)))) (node (node (node (lf 2617434119) (lf 33539064422427) (lf 3227973) (lf 2617434119)) (node (lf 12282175639) (lf 129206509478091) (lf 85772107743256) (lf 12282175639)) (node (lf 10805829789) (lf 5973401625) (lf 10805829789) (lf 10805829789)) (node (lf 15906250925) (lf 129758144512202) (lf 15906250925) (lf 15906250925))) (node (node (lf 43431850270731) (lf 851282596235411612) (lf 3318163) (lf 43431850270731)) (node (lf 1269787) (lf 14832738445) (lf 95668115193886) (lf 1269787)) (node (lf 56628540153895) (lf 1810525) (lf 56628540153895) (lf 56628540153895)) (node (lf 96768768688294) (lf 203417436438578) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 113261375897743) (lf 1745101) (lf 3342701) (lf 113261375897743)) (node (lf 120409073901723) (lf 5436465169) (lf 117659958689846) (lf 120409073901723)) (node (lf 12416524455) (lf 6376087583) (lf 12416524455) (lf 12416524455)) (node (lf 12550840499) (lf 3350935) (lf 12550840499) (lf 12550840499))) (node (node (lf 1728663) (lf 5973352521) (lf 3408255) (lf 1728663)) (node (lf 86441664369572064459407374) (lf 14832804051) (lf 1753174) (lf 86441664369572064459407374)) (node (lf 102816082665643) (lf 1612345298024710182) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352135846) (lf 3359023) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 109962438246537) (lf 103916399648939) (lf 3359055) (lf 109962438246537)) (node (lf 118209782161559) (lf 128656686547147) (lf 102264782405656) (lf 118209782161559)) (node (lf 88521223381137) (lf 119311441764505) (lf 88521223381137) (lf 88521223381137)) (node (lf 1433647) (lf 1941613) (lf 1433647) (lf 1433647))) (node (node (lf 25840603750411) (lf 4228309039) (lf 3490145) (lf 25840603750411)) (node (lf 50031738724379) (lf 43435743043599) (lf 117658348077086) (lf 50031738724379)) (node (lf 10847144907794660253702) (lf 6241820701) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1450033) (lf 2007252) (lf 1450033) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 56630687948871) (lf 3539313) (lf 6493974569610265067656)) (node (lf 8117414157133615939732) (lf 114912858284177) (lf 1490998) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 1585318752055656480) (lf 15637815465) (lf 15637815465)) (node (lf 7852236853) (lf 3547567) (lf 7852236853) (lf 7852236853))) (node (node (lf 10537345173) (lf 13490512009) (lf 3539327) (lf 10537345173)) (node (lf 87971601793166) (lf 12617996333166656897046) (lf 1884262) (lf 87971601793166)) (node (lf 102266259734699) (lf 127558852591782) (lf 102266259734699) (lf 102266259734699)) (node (lf 1515577) (lf 3522863) (lf 1515577) (lf 1515577)))) (node (node (node (lf 5033287691) (lf 102816283967642) (lf 3359063) (lf 5033287691)) (node (lf 118209782210711) (lf 6241787981) (lf 1245208) (lf 118209782210711)) (node (lf 434217) (lf 12765570287955625001034) (lf 434217) (lf 434217)) (node (lf 11142112670088899674150) (lf 15906472108) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 43433863667727) (lf 1548465) (lf 3342691) (lf 43433863667727)) (node (lf 10671595675) (lf 114363102478534) (lf 1294366) (lf 10671595675)) (node (lf 127005875364007) (lf 121510733389981) (lf 127005875364007) (lf 127005875364007)) (node (lf 11879702697) (lf 778303) (lf 11879702697) (lf 11879702697))) (node (node (lf 7674638256168252850312) (lf 118211393167559) (lf 3375481) (lf 7674638256168252850312)) (node (lf 1302559) (lf 14430150867) (lf 126456320278586) (lf 1302559)) (node (lf 1400875) (lf 7181492323) (lf 1400875) (lf 1400875)) (node (lf 11437260579666835947558) (lf 3490079) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 1237015) (lf 14564270217) (lf 100065222246416) (lf 1237015)) (node (lf 18144022470673) (lf 118761685926086) (lf 18144022470673) (lf 18144022470673)) (node (lf 4094009387) (lf 860201) (lf 4094009387) (lf 4094009387)) (node (lf 3825639449) (lf 3359035) (lf 3825639449) (lf 3825639449))))) (node (node (node (node (lf 1543626759) (lf 12416622745) (lf 3350935) (lf 1543626759)) (node (lf 47830836371463) (lf 58829979607051) (lf 126453501706256) (lf 47830836371463)) (node (lf 2214830097) (lf 5973401685) (lf 2214830097) (lf 2214830097)) (node (lf 11611234445) (lf 1630362445917274154) (lf 11611234445) (lf 11611234445))) (node (node (lf 112161729937549) (lf 12685107357) (lf 3490139) (lf 112161729937549)) (node (lf 7969822190145161576596) (lf 13758980237) (lf 113260167282716) (lf 7969822190145161576596)) (node (lf 12081004712) (lf 120960977617050) (lf 12081004712) (lf 12081004712)) (node (lf 97318524510351) (lf 7852548179) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 113811198828687) (lf 103366442483872) (lf 3539303) (lf 113811198828687)) (node (lf 120409073885339) (lf 5436465229) (lf 1425454) (lf 120409073885339)) (node (lf 3825541159) (lf 778271) (lf 3825541159) (lf 3825541159)) (node (lf 3959873587) (lf 3227907) (lf 3959873587) (lf 3959873587))) (node (node (lf 1728661) (lf 126457663258823) (lf 3416479) (lf 1728661)) (node (lf 86441664369572614550798358) (lf 7852433491) (lf 1687630) (lf 86441664369572614550798358)) (node (lf 58827831861259) (lf 1612345848116297798) (lf 58827831861259) (lf 58827831861259)) (node (lf 101717107957927) (lf 3211559) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 4765048839) (lf 11584834534455804051498) (lf 3342661) (lf 4765048839)) (node (lf 14429659287) (lf 129207314784459) (lf 86871619387416) (lf 14429659287)) (node (lf 88521357598865) (lf 729173) (lf 88521357598865) (lf 88521357598865)) (node (lf 12684992653) (lf 129758144512170) (lf 12684992653) (lf 12684992653))) (node (node (lf 43431850270727) (lf 4228341815) (lf 3375457) (lf 43431850270727)) (node (lf 17044376608779) (lf 15906480269) (lf 100066161770526) (lf 17044376608779)) (node (lf 30239724199943) (lf 6241869909) (lf 30239724199943) (lf 30239724199943)) (node (lf 96768768688270) (lf 203416228479026) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1187857) (lf 14228750536) (lf 3375473) (lf 1187857)) (node (lf 14698373275) (lf 663625) (lf 119858981978166) (lf 14698373275)) (node (lf 11342766217) (lf 6376054815) (lf 11342766217) (lf 11342766217)) (node (lf 12550856883) (lf 3449251) (lf 12550856883) (lf 12550856883))) (node (node (lf 1466523) (lf 14027399367) (lf 3441023) (lf 1466523)) (node (lf 88521357615247) (lf 14832836821) (lf 126458467762266) (lf 88521357615247)) (node (lf 129204361732267) (lf 127008828350631) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167352135830) (lf 3408175) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 109962438312073) (lf 103366643826858) (lf 3457359) (lf 109962438312073)) (node (lf 12282224791) (lf 128657491853515) (lf 113259898847256) (lf 12282224791)) (node (lf 10805813401) (lf 119311441666201) (lf 10805813401) (lf 10805813401)) (node (lf 26941189349415) (lf 7315742765) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 43432789794827) (lf 4228309023) (lf 3514795) (lf 43432789794827)) (node (lf 32437673615371) (lf 12322848423588720623630) (lf 119857371365406) (lf 32437673615371)) (node (lf 100617059377319) (lf 6241755165) (lf 100617059377319) (lf 100617059377319)) (node (lf 3288719401) (lf 206715971502168) (lf 3288719401) (lf 3288719401))) (node (node (lf 7674566190327676371080) (lf 47834057990151) (lf 3391859) (lf 7674566190327676371080)) (node (lf 8117414157133615939724) (lf 1728595) (lf 113262180548666) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 1585318752055590944) (lf 12416524425) (lf 12416524425)) (node (lf 12685058227) (lf 3383707) (lf 12685058227) (lf 12685058227))) (node (node (lf 12147990677) (lf 14564335817) (lf 83572547584016) (lf 12147990677)) (node (lf 87971601760398) (lf 12617996333166656798742) (lf 1917034) (lf 87971601760398)) (node (lf 128654538801323) (lf 127008761233574) (lf 128654538801323) (lf 128654538801323)) (node (lf 3825655861) (lf 3359031) (lf 3825655861) (lf 3825655861)))) (node (node (node (lf 2885902347) (lf 1548349) (lf 3424599) (lf 2885902347)) (node (lf 1253401) (lf 7315628109) (lf 86871887822876) (lf 1253401)) (node (lf 160532187676712) (lf 12765570287955625000986) (lf 160532187676712) (lf 160532187676712)) (node (lf 11142112670088899674126) (lf 7047094321) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 81605370723237347941498886) (lf 1548449) (lf 3359079) (lf 81605370723237347941498886)) (node (lf 102815008792731) (lf 114363102478478) (lf 100067235512366) (lf 102815008792731)) (node (lf 100067236446375) (lf 121510666338508) (lf 100067236446375) (lf 100067236446375)) (node (lf 11879702673) (lf 25636356158) (lf 11879702673) (lf 11879702673))) (node (node (lf 7674638256168252833928) (lf 127007486189767) (lf 3424633) (lf 7674638256168252833928)) (node (lf 18144022454295) (lf 14698602707) (lf 1523770) (lf 18144022454295)) (node (lf 32438747504683) (lf 194620672491619) (lf 32438747504683) (lf 32438747504683)) (node (lf 11437260579666835947542) (lf 3522847) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 30238650343447) (lf 15638012041) (lf 102264245534736) (lf 30238650343447)) (node (lf 2214846493) (lf 118761685926038) (lf 2214846493) (lf 2214846493)) (node (lf 4094042157) (lf 15638003880) (lf 4094042157) (lf 4094042157)) (node (lf 3825541145) (lf 3473723) (lf 3825541145) (lf 3825541145))))) (node (node (node (node (lf 2617368583) (lf 12416524441) (lf 3547567) (lf 2617368583)) (node (lf 47832447049751) (lf 12175328513094859710474) (lf 128652524994576) (lf 47832447049751)) (node (lf 2214797329) (lf 5973401673) (lf 2214797329) (lf 2214797329)) (node (lf 15906218155) (lf 1630361895557480490) (lf 15906218155) (lf 15906218155))) (node (node (lf 112161730035853) (lf 12685058205) (lf 3244381) (lf 112161730035853)) (node (lf 7969822190145161576584) (lf 14832771277) (lf 117658213859356) (lf 7969822190145161576584)) (node (lf 1368103) (lf 120960977551514) (lf 1368103) (lf 1368103)) (node (lf 96218744414351) (lf 7852417075) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 113260302041231) (lf 178126521466952) (lf 3391851) (lf 113260302041231)) (node (lf 12550660251) (lf 5436465225) (lf 102266795671606) (lf 12550660251)) (node (lf 3825606697) (lf 6376087639) (lf 3825606697) (lf 3825606697)) (node (lf 102816619602099) (lf 3293443) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 1269911) (lf 126458200129735) (lf 3359103) (lf 1269911)) (node (lf 86441664369572614550798350) (lf 6241853525) (lf 119861129461846) (lf 86441664369572614550798350)) (node (lf 10994520702001000833034) (lf 1612345848116297766) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 101717107859607) (lf 3309863) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 92919001391241) (lf 11584834534455804051482) (lf 3342663) (lf 92919001391241)) (node (lf 100615985504407) (lf 129207314800843) (lf 95667712540696) (lf 100615985504407)) (node (lf 10805829785) (lf 729161) (lf 10805829785) (lf 10805829785)) (node (lf 15906349229) (lf 129758144315562) (lf 15906349229) (lf 15906349229))) (node (node (lf 25840603766799) (lf 4228341807) (lf 3440993) (lf 25840603766799)) (node (lf 32437673631771) (lf 1695823) (lf 102265185058846) (lf 32437673631771)) (node (lf 56628540203047) (lf 6241869901) (lf 56628540203047) (lf 56628540203047)) (node (lf 96768768655502) (lf 958549) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 97316511015049) (lf 1630279) (lf 3457393) (lf 97316511015049)) (node (lf 6936696433977169445004) (lf 663569) (lf 126456051843126) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 6375989279) (lf 15637749927) (lf 15637749927)) (node (lf 4094107701) (lf 3482023) (lf 4094107701) (lf 4094107701))) (node (node (lf 1728667) (lf 14564270279) (lf 3473791) (lf 1728667)) (node (lf 88521357582479) (lf 1761367) (lf 128657491050586) (lf 88521357582479)) (node (lf 129205167038635) (lf 127558852821190) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352037526) (lf 3440943) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1812062219) (lf 103366643826842) (lf 3490127) (lf 1812062219)) (node (lf 14429708439) (lf 5436448843) (lf 117657945423896) (lf 14429708439)) (node (lf 10805813393) (lf 119311240331416) (lf 10805813393) (lf 10805813393)) (node (lf 26941189316623) (lf 1639370194860736556) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 25840603750407) (lf 4228243487) (lf 3539297) (lf 25840603750407)) (node (lf 50029859659787) (lf 12322848423588720590862) (lf 126454441230366) (lf 50029859659787)) (node (lf 127005338443943) (lf 12839352759550854397980) (lf 127005338443943) (lf 127005338443943)) (node (lf 3288719377) (lf 206715971371064) (lf 3288719377) (lf 3288719377))) (node (node (lf 7674638247921714299016) (lf 56630151012359) (lf 3424627) (lf 7674638247921714299016)) (node (lf 8117414155484147122316) (lf 6107619411) (lf 117660227125306) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 1585318751787155488) (lf 15637881001) (lf 15637881001)) (node (lf 9002857885867424759956) (lf 3244303) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 99516339658901) (lf 14027399305) (lf 85771570872336) (lf 99516339658901)) (node (lf 87421510402190) (lf 12617996332616565440534) (lf 87421510402190) (lf 87421510402190)) (node (lf 128655344107691) (lf 860263) (lf 128655344107691) (lf 128655344107691)) (node (lf 3825655849) (lf 3424567) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 5033385995) (lf 1423171020843745308) (lf 3490135) (lf 5033385995)) (node (lf 119309428007049) (lf 14027432139) (lf 95667980976156) (lf 119309428007049)) (node (lf 1417385) (lf 12765570287955624935450) (lf 1417385) (lf 1417385)) (node (lf 11142112670088899641358) (lf 202317388120144) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 96217938927759) (lf 1515697) (lf 3424615) (lf 96217938927759)) (node (lf 120407194837147) (lf 114363102445710) (lf 102266258800686) (lf 120407194837147)) (node (lf 126455515512999) (lf 778331) (lf 126455515512999) (lf 126455515512999)) (node (lf 11879686289) (lf 3162371) (lf 11879686289) (lf 11879686289))) (node (node (lf 1237141) (lf 127008023060679) (lf 3449251) (lf 1237141)) (node (lf 18144022454287) (lf 1744981) (lf 117661569302606) (lf 18144022454287)) (node (lf 58827831877675) (lf 1884387) (lf 58827831877675) (lf 58827831877675)) (node (lf 11437233557518980268054) (lf 3178789) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 47830836387863) (lf 1663051) (lf 113259361976336) (lf 47830836387863)) (node (lf 2214846489) (lf 118761685827734) (lf 2214846489) (lf 2214846489)) (node (lf 7315267629) (lf 1925227) (lf 7315267629) (lf 7315267629)) (node (lf 12416639157) (lf 3522875) (lf 12416639157) (lf 12416639157))))) (node (node (node (node (lf 4764852231) (lf 1531963) (lf 3178821) (lf 4764852231)) (node (lf 10671562903) (lf 120410416455883) (lf 1179664) (lf 10671562903)) (node (lf 88521357631641) (lf 729175) (lf 88521357631641) (lf 88521357631641)) (node (lf 12685025453) (lf 129207851638955) (lf 12685025453) (lf 12685025453))) (node (node (lf 1171471) (lf 12684992669) (lf 3342685) (lf 1171471)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 1277980) (lf 7969822190145161560200)) (node (lf 30239724216359) (lf 120410617757850) (lf 30239724216359) (lf 30239724216359)) (node (lf 792729753094504590) (lf 203417436569650) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 113261375783055) (lf 1679561) (lf 3457387) (lf 113261375783055)) (node (lf 14698143899) (lf 663631) (lf 113261912113206) (lf 14698143899)) (node (lf 11879653543) (lf 6376087631) (lf 11879653543) (lf 11879653543)) (node (lf 12282405043) (lf 3326211) (lf 12282405043) (lf 12282405043))) (node (node (lf 1466519) (lf 5436416071) (lf 3383707) (lf 1466519)) (node (lf 86441664369572614550765582) (lf 14564368595) (lf 126458199326806) (lf 86441664369572614550765582)) (node (lf 10994736874783114616842) (lf 1612345848116068390) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 100617327796375) (lf 3309867) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 110511187435657) (lf 11584834533905444192282) (lf 3342667) (lf 110511187435657)) (node (lf 118208171548823) (lf 119860593524939) (lf 100065759117336) (lf 118208171548823)) (node (lf 10805829777) (lf 729113) (lf 10805829777) (lf 10805829777)) (node (lf 15906218125) (lf 129207784521898) (lf 15906218125) (lf 15906218125))) (node (node (lf 43432789811215) (lf 4228341791) (lf 3473761) (lf 43432789811215)) (node (lf 50029859676187) (lf 44535523139599) (lf 113260301500446) (lf 50029859676187)) (node (lf 56628540137479) (lf 6241869853) (lf 56628540137479) (lf 56628540137479)) (node (lf 96218677297294) (lf 958517) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 97316510998665) (lf 47834058006599) (lf 3482023) (lf 97316510998665)) (node (lf 8117288054694580748428) (lf 114912858316945) (lf 128655075131446) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 1585318752055656528) (lf 11879653513) (lf 11879653513)) (node (lf 7852204085) (lf 3514795) (lf 7852204085) (lf 7852204085))) (node (node (lf 1728691) (lf 15638012103) (lf 3506559) (lf 1728691)) (node (lf 87971601793174) (lf 12617996333166656897094) (lf 1785946) (lf 87971601793174)) (node (lf 129205167055019) (lf 127558852821158) (lf 129205167055019) (lf 129205167055019)) (node (lf 100617260679318) (lf 3457327) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 2885804043) (lf 103366643761306) (lf 3342675) (lf 2885804043)) (node (lf 14429905047) (lf 6241755211) (lf 119856968712216) (lf 14429905047)) (node (lf 10805780625) (lf 1794139) (lf 10805780625) (lf 10805780625)) (node (lf 25841409253391) (lf 130307900154029) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 43432789794823) (lf 1548473) (lf 3309923) (lf 43432789794823)) (node (lf 50031738740763) (lf 113813078204559) (lf 128653464518686) (lf 50031738740763)) (node (lf 127005875314855) (lf 121510733455517) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879702701) (lf 206715166064696) (lf 11879702701) (lf 11879702701))) (node (node (lf 7674638256168252850316) (lf 12027736546106405347334) (lf 3252619) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 1522266157846528083) (lf 119859250413626) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 1859683) (lf 15637749897) (lf 15637749897)) (node (lf 1499191) (lf 3359007) (lf 1499191) (lf 1499191))) (node (node (lf 117108525703317) (lf 15638143177) (lf 86871082516496) (lf 117108525703317)) (node (lf 1318945) (lf 119311441649815) (lf 1318945) (lf 1318945)) (node (lf 3288703019) (lf 7047274537) (lf 3288703019) (lf 3288703019)) (node (lf 3825655833) (lf 3522871) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 112710479126669) (lf 12685107381) (lf 3359067) (lf 112710479126669)) (node (lf 6789122479188201341064) (lf 14832738507) (lf 100066027552796) (lf 6789122479188201341064)) (node (lf 1482921) (lf 12765570287405265141786) (lf 1482921) (lf 1482921)) (node (lf 11142112669538808283150) (lf 202317387923504) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 113810124972175) (lf 1515681) (lf 3457383) (lf 113810124972175)) (node (lf 12550643867) (lf 113813011087502) (lf 113261375242286) (lf 12550643867)) (node (lf 126456052383911) (lf 778327) (lf 126456052383911) (lf 126456052383911)) (node (lf 11879653521) (lf 3187075) (lf 11879653521) (lf 11879653521))) (node (node (lf 1269909) (lf 127008023109831) (lf 3187075) (lf 1269909)) (node (lf 18144022421519) (lf 5973385299) (lf 119860592590926) (lf 18144022421519)) (node (lf 32438747488267) (lf 1917155) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437260579666835849238) (lf 3309861) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 47832447000599) (lf 43435877294091) (lf 117657408552976) (lf 47832447000599)) (node (lf 2214846481) (lf 118211594469526) (lf 2214846481) (lf 2214846481)) (node (lf 11879686315) (lf 59930564976683) (lf 11879686315) (lf 11879686315)) (node (lf 12416639145) (lf 3178813) (lf 12416639145) (lf 12416639145))))))
set_option maxRecDepth 65536 in
private def p2514915 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaea27ac2730495 0x10ea27bc2bf04d6 0x119c1eb443b88ce 0x13e616782ba87af) (w 0xc5227dc45d08b5 0xc4c12544fd84e6 0xfa623383e88627 0xd5422d845d0859)) (q (w 0x13ac05b84d888b7 0xf5e1eb842a89b3 0x13fe1e984650775 0x10aa280c46708b1) (w 0x119c232450388ce 0xd54282c3bb0856 0xfe623383f88a0f 0x10fa284c2cd0905))) (q (q (w 0x14041f9443f879a 0x14060a6837a87e7 0xaf427ac29d09e9 0xb3c168824a8a17) (w 0x14361e883da859f 0x11c2287c46f0775 0xf6e1ed83bb07a2 0x3c2288c24d0579)) (q (w 0x1392289c0f300ca 0xc8a28ac33d067e 0x2dc0724517818e 0x142e28582be8a33) (w 0x13aa28dc1610335 0x3ca28ec4e504be 0xb9c27a451f847e 0x148611184da89eb)))) (q (q (q (w 0x3c2291c08f01e5 0x10cc21845258086 0x104e22784128863 0xfd220ac4330829) (w 0x8ac25643cb8796 0x10ac233841e87eb 0x2fc06084d6883f 0x11ae23583ba8a4f)) (q (w 0xfba189c3110625 0xcf42774529879a 0x77e1f981de8a57 0x10621f9c45d0835) (w 0xf44228441988ce 0x113c236441b8742 0x6741f7c3bb07de 0x14b61e883f088a3))) (q (q (w 0x10aa297c1c303c1 0xf3c1ec45318832 0xf66115852e879f 0x14be26181b70245) (w 0x130a299c0430355 0x14be29785358372 0xf8229bc4070489 0x3ba1e4c11b0792)) (q (w 0x14e606283e1810e 0x10aa29dc50506a5 0xad21f4c19d07d2 0xf4e21583d30822) (w 0x3ba29ec04301e9 0x70c106453f847e 0x150e06380ee8a83 0x10ac208c4670821))))) (q (q (q (q (w 0x1086231842088cf 0x12f212cc2590579 0x12b225ec4a9045e 0x12f625e8235045a) (w 0xd9a2a2c2d509d5 0xb6417d454786ea 0x10cc23742d98622 0xf6e1ed80e688df)) (q (w 0x2242a4c1cb03d5 0xf361e6844c8a97 0xe360c0818d0719 0xa4a226c45d08a9) (w 0xa7c148429d853a 0x10c148c323064e 0x132c09684ea88ab 0x153e22c83b68a9b))) (q (q (w 0xef21fcc3f908b1 0x41ee845f88be 0xfc23d45518236 0xed22a9c4d3095a) (w 0x118c22943b5861e 0x15560b0819e88a7 0x22abc2790021 0x5d21dec3bf077a)) (q (w 0x70c0ed417f82fe 0x15661a084e2877f 0x156e19e834109bd 0x15761dc81c3041d) (w 0xed21e8c3d107f9 0x1e407a43b583ee 0xb340da83a087fb 0x15861ba83b68abf)))) (q (q (q (w 0x158e0928159035d 0xc9a2b2c2cd0741 0x3ba2b3c0cb05b6 0x113c223456980d2) (w 0x6040c381aa888f 0x51e0a381aa830f 0x82a222c4630889 0xcf426b444f87a2)) (q (w 0x15ae19e84ea88c7 0xc9a2b6c33d09d9 0x1a428b456f851a 0xbec13682628a2f) (w 0x117421e426385fe 0x4f40a481ea887b 0x15c612f82be88bb 0xaea2b9c2eb0495))) (q (q (w 0xa7c19145758086 0x15e606380f48aef 0xe0a27ac4f505f9 0x10c15f4383888e) (w 0xfc620d83f08af7 0x1ac20dc45d03dd 0x422f840688bb 0xfe42b04407848a)) (q (w 0x117e166835487f3 0xc9a2bec28d0571 0x1f407145778aee 0xdac1ae457f8696) (w 0x71e0e381ea8b03 0x11a22c1c50506a1 0x32410a45858842 0xacc233834e8b0f)))))) (q (q (q (q (q (w 0x9c40094589858e 0xd520a9c1530b17 0xd52298c2f30a62 0x116c1db43d787ae) (w 0xbfa22dc375061e 0x51c0d7458d84be 0x11a623483ba828f 0x163e18d841f06a1)) (q (w 0xa141e38403081d 0x2f407842858002 0x16461628354881f 0x11be1dd846f0839) (w 0x102c122459385e6 0x12ee11984ba8817 0x11962328503069d 0x164a20ec4330839))) (q (q (w 0x11c2281c0850466 0xeec107859387a2 0xfde20283f6841f 0x10161dd81db08e2) (w 0xd4a2cac3f703c1 0x214071441f883e 0xd8e1ba83628b2f 0xdca122c4090489)) (q (w 0xc72204c36d0a02 0x11941dd4501816e 0xacc233835288cb 0x16661e9835488cf) (w 0xeea211c4330845 0x2140ed44338b26 0x10ce219820c8b27 0xc6a254c4bb0951)))) (q (q (q (w 0x85225dc3bb0b0a 0x19c07745858446 0xbe612f82f88b37 0x165a16cc08b05b1) (w 0xcfc29845978466 0x163e19e858e8a63 0x21e2c3c50001 0xf0400043c7878e)) (q (w 0x61e180008783 0x46a1e1c3dd0235 0x11c41dd411b87be 0xeee23683ba87bb) (w 0x21e0c4610781 0x115c122400188ae 0xf1621483c4848b 0x165a1e3c403078d))) (q (q (w 0xd042c443df8696 0x10a61a585028807 0x5ca22bc0690835 0x118610c82150302) (w 0xf3c071446d80da 0x95415a44718a1e 0x6141cc402b8056 0x140e1c4838f04ab)) (q (w 0x14422c4c07f05e1 0x95a288c2f3004e 0x140a12bc3c7081a 0x1bc22b440d851a) (w 0x1196163846488af 0xcd2281c08f05f5 0xbf2122c245084a 0x9bc1b74425849a))))) (q (q (q (q (w 0x1b4192459786e6 0x167e03581ea8b3b 0x11b22d0c25105dd 0x5b410b446d80de) (w 0x9f419245a38442 0x29402e80a68b4b 0xce419b824a80bb 0xe3c15382548b4f)) (q (w 0xe5c0b842558712 0xc82153c389071e 0x1ac10b43218b3a 0xb542d043978426) (w 0xa94125446f88de 0x168612a83208b3b 0x5c22d4c03f01e1 0xc242c44185830a))) (q (q (w 0x16ae14685a08b13 0xbe412f806905f9 0x102613b84088b5b 0x4a61bb812906c9) (w 0x15ca1bbc08501cd 0x1ac191429f853e 0x13e614484f88ae7 0xd522d7c2890571)) (q (w 0x1a417c45b1860e 0x1b4032858c85f3 0x1026204836c8b67 0xbba2dac2d505e1) (w 0xdd41d045b785aa 0x16ee04980ee8b73 0x8a2dec03f01e5 0x7ec1db42a38546)))) (q (q (q (w 0x2c418d41fb86f2 0x7761d281dc86f3 0xc9a1d2c2d50b1d 0x163e16d82ff056e) (w 0x8621e9c3d3069d 0x6ec0d645bf82de 0x170e05983c68b83 0x8622e2c0b50789)) (q (w 0x85a2e3c21703a6 0x5bc10b45c98186 0x51c09f81ae8b97 0xa1600c8284828f) (w 0x5fe0d6817f035d 0xaf22e6c13506dd 0xa8414745cf8086 0x48a147c38f0716))) (q (q (w 0x35a2e8c227044a 0x6a2069c0d300be 0x87c09145d3826a 0x81409145d58442) (w 0xd2407245d78406 0x96c12545d9815e 0x17761af83728bb7 0xc8a2efc1030935)) (q (w 0x15822f0c24b05d6 0xd0c25c41df83be 0xee41f8819c8687 0x15e604a857887e3) (w 0x16722f1c2410355 0xba6193832505d2 0x4740ba459d84d6 0x51e0bf8147027e))))))) (q (q (q (q (q (q (w 0x15ec0bfc29d0579 0x13d627a82bc853b 0x150a2f2c10d0629 0x15dc2f045e7812a) (w 0x178609c81ec8aef 0x10c2bc833f09d1 0x3ca2f4c3430ab2 0xd0c2ac80430bc6)) (q (w 0x17ae28f81ea8bc7 0x125c0fb83f90ab9 0x132c0a382890626 0x2a42f181590bd6) (w 0x15ac03580c509ae 0x1b417d83010b66 0xd0c2ac804301ea 0xcfc19e85e909ca))) (q (q (w 0xf341ba839c8513 0x15741c483fb0722 0x31426b80a906ba 0x10c26581470582) (w 0x15ec12f8575018a 0x1ac2f181590bd6 0x1474272804301ea 0xcfc1a182890af6)) (q (w 0x2542ac833d0bd2 0xcfc19e85e909ca 0x16cc07741478686 0x14542ad8343012a) (w 0xdcc0a6813a8513 0x70c0ec436d86da 0x26422e80ee8723 0xa2428a81470686)))) (q (q (q (w 0x6d41ba83f087f3 0x1204260812d059a 0x156c1a18027007e 0x132c144856b028e) (w 0xc3c0ef43f187f2 0x23c24b83b903ee 0x4b41f880f300f2 0xa242b583f90996)) (q (w 0x14540a383430982 0x6141c441df867a 0x2540774185871e 0xcfc04a84e88513) (w 0x150c0ef43f18686 0xaea0efc3f10686 0xdb21f8c2bf0b3a 0x31c29543f984be))) (q (q (w 0x25407a43fb8686 0xfee1a183fb08bb 0x12020ccc52d0331 0xcf424b4515867a) (w 0x14ae19e84c08a3b 0x14aa2acc33d0995 0x13d42c6452b828e 0xdc227ac25f0ae2)) (q (w 0x9bc17e455d84be 0x4b41ad426f84ee 0x3b416d82628ae3 0x156c1fd81df0686) (w 0xc9612a83248b3b 0x10922f1c18d0731 0x9742bb44258602 0x179212ec2ff05f6))))) (q (q (q (q (w 0xb6c12e426f84de 0x3b42ce855b01d6 0x9760ef834307f6 0x77c07680eb0b1d) (w 0x156e1a183fb04ba 0xeda2bbc1b50a55 0xdd40fb8367084a 0x77c076810d0a3a)) (q (w 0x6741f6843d09f6 0x97401f85150aee 0xee4295812d0686 0xede2ad83fb004e) (w 0xd7417f82b70309 0x134420d81cb00de 0x3b40a3856b076e 0x156c1a1825d03be))) (q (q (w 0xb9c13743ed87f6 0x97c2c685ad06e2 0x77c1a180ed07da 0x1772137c3fb04ba) (w 0x8fc0f6437184be 0xdc42b583b709a2 0x77c076855b04de 0x9be1a183fb04ba)) (q (w 0xfec01f85770a29 0x8521b8c25d0686 0xeac0e184630476 0x51c0eb836d06ae) (w 0x1bc169825f01d6 0xd0c076825d0b1a 0x6741f5845303be 0x14ac137812506e2)))) (q (q (q (w 0xdc61fd80270772 0xdc42ac823f03d5 0x77c076858d00de 0xdc61a183fb04ba) (w 0xda41ac81850ad9 0xd740e5856b024a 0x1bc17f82b7049a 0x51c1b881410836)) (q (w 0x77c1a180ed04de 0x6720a0c3fb04ba 0x504221852d0aee 0x9c1dc852b0a2a) (w 0x9741378125007e 0x9742c7834307f6 0xd0c1fd80eb01da 0x1a407a40eb83be))) (q (q (w 0x3ac27440ed818e 0x19c10c40eb867e 0x51e153840c8283 0x7b40c2c06703d1) (w 0xe2c150838e83bf 0x9be163847c84bb 0xa8611a82310955 0xbc2153c03907b5)) (q (w 0x2b425142b7810a 0xaca1a1c4d3095e 0x178c10b4369858e 0xf721b8c25d0716) (w 0x107c18e438f889e 0xf9a1dbc3b9065e 0x5960b283e7878a 0x12aa1f5c0c90431)))))) (q (q (q (q (q (w 0x31c1f043ed87ea 0x8cc11784c487eb 0xa8615084a887f7 0x1344115853909b5) (w 0xfee1fd83ec881b 0xfec0918169072d 0x8dc11f840d0542 0xa861008203040a)) (q (w 0x21c1fdc0c501e9 0x107e021813c881b 0xa04233444381e6 0x982227c3b90592) (w 0x1ac2dd42618b2e 0xcbc227445383de 0x13bc25384e309e6 0x118e19784a6889f))) (q (q (w 0xd52233c0990a3d 0x11a137c45f04de 0x107a254c2630272 0xb1c15a441f8b1a) (w 0xcbc1a8842b0822 0x128426b85530a2b 0x12fa28ec0270772 0x8b4260849d0a2a)) (q (w 0x12fe01383b90a3a 0x123624e81010919 0x8b424881010941 0x12c18084bf091a) (w 0xbec06380b901b2 0x4e425482a1049a 0x119c0a4841f04c6 0x1b417f806b03de)))) (q (q (q (w 0xc3c24b404b8132 0x12c04c853e8293 0xee416485988097 0x119e11584d0883f) (w 0xa22025c4db0096 0x314144448d8172 0xb6c22a85788513 0xa2222ac16f0192)) (q (w 0x3ba025c04b047e 0x118c27741418282 0x127611884d088c7 0x131a254c0670429) (w 0x127426144bf84a2 0x145611884c28983 0x147625c823309a1 0x147e28e85390931))) (q (q (w 0x8a295c59b0429 0xaa606680d10552 0x14c2147c16f051d 0x314078455380fe) (w 0x15662b4829081e3 0x113a2adc0c50a55 0xc24201444f820a 0x113c242847f0502)) (q (w 0x13bc231802709c6 0x88c01e82890a3e 0x10c0b785590ab6 0x50406284c101e2) (w 0x1bc10a4141818a 0x1472201c0cb064e 0xb1c1a941418282 0x3e00780a0889f))))) (q (q (q (q (w 0x9de0aa827706f5 0x16402a81150049 0x61a012c24704e2 0xa8405140558082) (w 0x147e1878494890b 0x147a229c09308a5 0xa04279451f860e 0x124c18484dc8ab7)) (q (w 0x15ae03682fa8ad3 0x7aa2b6c04b0a3d 0x2642bbc2fb00de 0x166e187848a8b33) (w 0x15b42ccc5990a3d 0x119c117859b0602 0x43403084848adb 0xc04268808d03d6))) (q (q (w 0x236115856d0542 0x12c4115c0910aed 0xa8404683ed060e 0x81c180822f0ada) (w 0x5440a681ac811b 0x91c14984f6829b 0xbcc1288544848f 0xc8c231429385e2)) (q (w 0x9c400842a18652 0x131a008c2fd014a 0xc41e340a58072 0xd2428042718816) (w 0xade1a582b687db 0x1462242c3450b69 0xd2c1bb43498692 0xd1e1a3846e8697)))) (q (q (q (w 0x16221bbc0c70ab1 0x8bc1a4446f867e 0xd161a285b68693 0xda21a5c2330695) (w 0xd0422743698682 0x11961a08464889f 0xea14ec0430539 0x129a000c00107aa)) (q (w 0x2e4154403b81f6 0xff2039c22500e6 0xaa620f8531004e 0xd92191c3290645) (w 0xa341f843d586b2 0x138c164848687e3 0x7fc0fe812287fb 0x13de04981c6883f))) (q (q (w 0x98e0f5806f04c5 0x5ac1af45018096 0x138c12884f08a33 0x15b60e981ea8ab3) (w 0x9922bbc0b90b75 0x12c2cf4589848e 0xdbc2cb837a8097 0x146628c841e8b37)) (q (w 0x14fa2cec22f0971 0x119c04981ef00d6 0x7be23381df0b3a 0x16ea29fc37509e1) (w 0x16742cfc0930b3e 0x158427845b588ce 0x118c1a7842d09f6 0x79407780c70172)))))))) (q (q (q (q (q (q (q (w 0x2341dc85b503e2 0x167423381ef0272 0x11f401e85128ac3 0x4cc22182c7059a) (w 0x7bc2cf81e50272 0x7962ce856108ce 0xd44063832f0901 0x110404984310a7a)) (q (w 0xdd42e7824d06ce 0xb1c166847d08ea 0x49404683b90a12 0x3dc23381ef0272) (w 0xb040f2810f0212 0x48c20f84f68883 0x994123841f82d6 0x3d402580c70266))) (q (q (w 0x4e402181ab0126 0xa72025c46703de 0x3d4063804b083e 0x4cc02181ab0126) (w 0x1402025c46703de 0xaa427042478126 0x151c2418545018e 0x10ac21d841905de)) (q (w 0x2342ac83b906aa 0x119c09c804b021e 0x79407b81ef024a 0x9fc1ca429d8882) (w 0xa422483590566 0x7e40be85510792 0xac1b283a1073a 0x11fc0fd837508b6)))) (q (q (q (w 0xa7424a84e709ba 0x104421d83cd09f6 0xd54215842f085a 0x49404683b9048e) (w 0x3dc23381ef0272 0x11040f2810f021a 0x130c11784b90096 0x4dc0ef4029845a)) (q (w 0x12e0b8838a8057 0x12f411e82410b3d 0x2360148467040e 0x4de21584190909) (w 0x6dc09181fd038d 0x119c014808d0372 0xd941d183b28053 0xe2c12e8398811b))) (q (q (w 0x796130837282fb 0x119c2ce80930051 0x7be14083848053 0x8520fcc16f072d) (w 0x2440f541fb80ca 0x7160e28122845b 0xe5a055c0ab078d 0x6241c542218442)) (q (w 0x9f4193418982fa 0x91e04b81ea845f 0x174a12ec2d30645 0x94425742618372) (w 0xa760b7826084ff 0xaa6270812d098d 0x1252191c35909d5 0x11ca1b2c08500f6))))) (q (q (q (q (w 0xe421cac1030202 0x1f426443918052 0xf721b2c365091e 0xa421941998332) (w 0xaae1558398873b 0xe660a181cf0235 0x344066801f0675 0xece11a84b88747)) (q (w 0x78e10981e30351 0xee6037806705f5 0xe2c0be818d072d 0x60c0ba43c982de) (w 0x107e186859082eb 0x4c2217c0eb09fd 0x5342cd40098012 0x6142f0414d86de))) (q (q (w 0x2e41f041858272 0xf8622383808173 0x14aa190c28d0641 0x2ee11180bb0212) (w 0xf6a219c0b30779 0x2041de443b80f2 0x2a401485408883 0xe760e1839c8887)) (q (w 0x11260fa812703b1 0x116e0cf80e103c1 0xe3e0148161071d 0x46c1ad83af074d) (w 0xd94258411b886e 0x119e0b0820a875f 0xd6423484450709 0x11fe09981de888b)))) (q (q (q (w 0x282247c02909fd 0x6b426140a184ea 0x9c092819504eb 0xff42d841958362) (w 0x12f601a85c4892b 0x122a052c0a50955 0x1326176836500fe 0x137603e803901cd)) (q (w 0x9c2228c12d08a1 0x176416f8295006a 0x9a4286831b063a 0x14ec1ee85830842) (w 0x9c6057832f08d2 0xc6e19983310815 0xcc627280850995 0xc72199c3cf0bb1))) (q (q (w 0x11a429d8421052a 0x2dc2624295865a 0x11a603c84708843 0x1de19b8077019d) (w 0xeaa19bc3ef033d 0x12821f7c1c305aa 0x4b41ea44e181f6 0x3ec07f847489cf)) (q (w 0x140601d84b889ef 0x142626d83490971 0x13de27b85df08ed 0x144e26980390959) (w 0x14ae07e80fb0911 0x14ac24581010935 0x137416383d68937 0x1376187849287af)))))) (q (q (q (q (q (w 0x11d2295c2c70a0d 0xe561ca8489020a 0x9bc23ac30f0931 0xd4c16384dc84df) (w 0x41424544dd86a2 0x3f4239410581fe 0x160a082c10508ee 0x404251447788c6)) (q (w 0x13fa249c4650926 0x90a251c42b0766 0x14422a0c115037a 0x144623583db07e6) (w 0xf5e07e83d709c5 0x144628382c10a21 0xecc153834308e1 0x144418483d68687))) (q (q (w 0x1f418480fd0766 0xf5e015835c80fb 0x1502284c50909dd 0xdac17f4541844e) (w 0xb34243436b83da 0x13ba2a3c3550a8b 0x11d22acc4db016e 0x102417e45618136)) (q (w 0x15862b085468b23 0x4c0a9827905f9 0x13cc23384da8027 0x9e6282854682a7) (w 0xd542a3c2c709c5 0x164612f85908b3b 0x16c626d816109e5 0xbe2251c4a30b39)))) (q (q (q (w 0x51a17cc25f0812 0x25c2744147851a 0x16722dac07d0813 0x4c02c459d8a0a) (w 0x12a009c23f047a 0x4542a080530556 0xdac17f82a10b16 0x4c0f5806f00d6)) (q (w 0xd441aa82c107fa 0x26c0c880490a0a 0x13a42da830f01fa 0x11da009c3b300fa) (w 0x7ac11f823701a2 0xcec2d9806f00c6 0xb9c27e857d0b5e 0x4c2c6825f05fa))) (q (q (w 0x13a407e809b061e 0x4e2da807d0766 0x164418780fd0945 0x1f4274801306be) (w 0x8dc06840138b6a 0x4f4035806103da 0x9e423181150836 0x12e0c885830652)) (q (w 0x12c22b85730835 0xecc07e85830652 0x12e0c880130b6a 0x12c180845705f5) (w 0x64427485b50026 0x86c068401380fa 0x5f42b08153022a 0x18422b81710542))))) (q (q (q (q (w 0x25c0f581c100d6 0x160c21883d10652 0xecc274850f07ba 0xf5c08e807d01fa) (w 0x64400981ff0056 0x72c10a4013861e 0x143407280a90097 0xe41638355086a)) (q (w 0x25c2a4823709c6 0x1f400983b309d2 0xe1c1cb405381fa 0x152427e82370572) (w 0x163417e835f05ce 0x1024274825f0b22 0x4c03e809b00a6 0x25c0e5841a80a7))) (q (q (w 0x1f40c8805309d2 0x45412140138026 0xc3c00940538446 0x16627f854e8027) (w 0xe428980b709bd 0x1f61d980e701c6 0xbec17f826d0629 0x54e08a80d08137)) (q (w 0x126a009c0130971 0xfa20b8c123044a 0x494016845f036a 0xb9e016843b03da) (w 0xc561d985110685 0x27a19dc2290485 0x34402780a908d2 0x160c194807101ae)))) (q (q (q (w 0x1744089824304f2 0xecc00984990056 0x22604481c6809f 0x150409180130932) (w 0x13c07f802b090e 0x13dc1738486809f 0x22409141c78766 0x90c0de802b0113)) (q (w 0x126402781c7022e 0xc5427442e78026 0x74c2b6822d00f2 0xa340248056862b) (w 0x160c28384630582 0xc54114838d0316 0x71c08b83b30322 0x126417385010472))) (q (q (w 0x662024c04f0026 0x90c0d8804f8b62 0xac1af859b024a 0x126401585d10226) (w 0x66602483b30026 0x7ac054806f0541 0x15c013843b01ca 0x90c18a82290316)) (q (w 0xf3c160804f0362 0x49428785830a0e 0x45c015835f0b36 0x12640248199038e) (w 0x66428083b30026 0x12604880108057 0x13a2027c0130931 0xc04115818b860e))))))) (q (q (q (q (q (q (w 0xae015804f0333 0xcea0e3c3750abd 0x8ae08f811d037e 0x8ac173c13d03bd) (w 0xb9e0c882e68457 0x71e27881c7090d 0x11ac21e83750119 0x13a417884ff08b2)) (q (w 0x10740f5822d00f2 0x1c404f408d8a1e 0x664278808d03ce 0xb9c0ef81250296) (w 0x13c01583b30226 0x13fc22581c6811b 0x8aa0a5c02b0766 0x13c046814b022e))) (q (q (w 0xae25c802b0322 0x4c01582010931 0x13c100854a8027 0x62c13c40138026) (w 0x13e14585a08057 0x23611181130485 0x52e248830909a9 0x66624483090949)) (q (w 0x71e00981090aed 0x4c13c83010b31 0x136a0e3c1c7072a 0x71e0e3822b8052) (w 0x160a116c10f0aed 0x43c2cf428b8926 0x167a0e3c1c70026 0x71e00981c7021a)))) (q (q (q (w 0x114a173c5b3008d 0x8fc0e3413d827a 0x3bc17380f2862b 0x8ac13c42e78132) (w 0x147c2bb83950677 0x804009819105ce 0xc5409e8315038e 0x71c0ff80130322)) (q (w 0x118c01f828a85cf 0x24c2dd80c701e6 0xb9c116822b021e 0x71c100851f0026) (w 0x138c2a383d28127 0xbfc17d824d0602 0x118c09e806d0b66 0x3bc07985e7004e))) (q (q (w 0x43c11680930132 0x6440e381ff05ce 0x63c15540938026 0x2e608380b8827b) (w 0x832083c1d70991 0xa4105418f8052 0x82e014851a838f 0x1ca0fdc06703f5)) (q (w 0xd0420f40738242 0x9613580248243 0x83a106c23108a1 0xd34153420f8052) (w 0x9ae19f8494845b 0x9c2145c23508b5 0x4240394271867a 0xa9e01483be80e7))))) (q (q (q (q (w 0x164a155c2310891 0xa423342e78466 0x8b611a822c862b 0x12a138c0fb04e1) (w 0x13ba025c0930476 0x3dc274851f074a 0x32423180a9021a 0x4c08480930096)) (q (w 0xcf616a84e88097 0x12c19fc0c50b75 0x1522025c0930026 0x24c009823f0132) (w 0x12c04982890096 0x9fc25a40138026 0x16629f80588097 0x129c01680f90bb1))) (q (q (w 0xecc25c848709de 0x26611185c88127 0x166a07cc18d02f9 0xc1c26a417d8272) (w 0x1264056857e831b 0x129c01484e90972 0x136c014850f079e 0xa42ea84da84ff)) (q (w 0xd0e2ea827e8683 0x16421a6c1b50905 0x4c26142f985f2 0xdae09981e88027) (w 0x71a1c6c1ff08fd 0x91a1d2c21b02b2 0x3fc22f43b38396 0xf4e1268362877f)))) (q (q (q (w 0x8fc0e581fb03d5 0x8fe19f81eb8476 0x7ec1a181cb06d5 0x4c11f854b09ee) (w 0x77c09985d48397 0x7ac0e581bb0486 0x84a0e5c5490026 0x6e40e281e90342)) (q (w 0x72c1118243036e 0x48a0d0c01303d6 0x7fc11b81e302d2 0x6840e2c1fd047a) (w 0x4c0e283b30026 0xdd42b284868343 0x72e1e684f1038b 0x6c40d0822b0776))) (q (q (w 0x9e20f1c0130376 0x13a411580f7060e 0xee4180827883d3 0x3dc0f484db0052) (w 0x7ae0d081e30486 0xd9c126806f05fd 0x79c115846b087a 0xdd413f81df024a)) (q (w 0x454087811709e2 0x78c12180f703d6 0x91c0f441e78342 0x79c0d081e30486) (w 0x45c123827e83d3 0x79c0f48115021e 0x78c12180f70342 0xe341a0802a83c7)))))) (q (q (q (q (q (w 0x167c2e884f68057 0x78c11d838d0056 0x4cc2e8402b8026 0x7a60d0833a83cf) (w 0xc0418780490931 0xac1c6823b03d2 0x7b2024c01303c6 0x13dc082809103ce)) (q (w 0x4c015859f0092 0x992015c1e30476 0x1040c382bd004a 0xd0428382c10b3a) (w 0x78c11c838d060e 0x96274802b0026 0x74c091805504c5 0x77c0998097048e))) (q (q (w 0x4c0f1802b004a 0xae0448170804b 0x3ec0158227094d 0x78c11d859f0972) (w 0x96009838d004a 0x9601281850025 0x684115847500b1 0xae012820103e2)) (q (w 0x4e40be85190351 0x7fc11e80130056 0x42c29c4013804a 0xc1c17d84e8804b) (w 0x155c04f402b8602 0xd640f740498146 0xa34174857c80ab 0x2461ac83628113)))) (q (q (q (w 0x121a04bc107075d 0x4b419b402f805e 0xb1c26f410781d6 0x3ac0a485828217) (w 0x236102808c8267 0x38a09cc0eb0975 0x3ac07340e381d6 0x52607582ee81cf)) (q (w 0xd420b8c0eb06a9 0x3ac072417d81d6 0x3a607580e881cb 0xc620c2c0eb0639) (w 0x3ac1a9418781d6 0x74e075834e8343 0xbd20efc0eb05e5 0x3ac17841e381d6))) (q (q (w 0x7a6075831e83cf 0xad20f5c0eb0565 0x3ac1ed41ed81d6 0x7f6075858283df) (w 0xf720ffc0eb0809 0x3ac235420181d6 0x89e075850e8427 0x83a11bc0eb0775)) (q (w 0x3ac238420f81d6 0x8fe075848e8473 0xde2123c0eb0a0d 0x3ac29d426381d6) (w 0x9e6075838e84cb 0x83213fc0eb0889 0x3ac14a420d81d6 0xace07584dc852b))))) (q (q (q (q (w 0x16215ac0eb0739 0x3ac149405981d6 0x9be075826e8527 0x4a03ec0eb00f9) (w 0x3ac295401381d6 0x3ae07583be85d3 0x77a177c333044d 0x25c25542f1883a)) (q (w 0xcb40d0409786ca 0x2b407242f38586 0xb86170840685eb 0x80218cc2db0b19) (w 0x3a6074831d8a1a 0x3ba18fc161041d 0xc3c0be4333821a 0x9cc136857c861f))) (q (q (w 0x5fe0bf82be84e7 0x7a209cc2d50271 0xb407242bf85aa 0xcee1c18236866f) (w 0x88210bc223042d 0x111c11b422182d2 0x4fe09f81a8867f 0xaec15e82870bb5)) (q (w 0xb340d04287859e 0xd0e14e835c8683 0x2aa19dc2810675 0x2ae07280e70102) (w 0xa0616a828103d1 0xd3e26584c7099e 0x12bc2598281096d 0xb7c00c84068503)))) (q (q (q (w 0x108c14a826307da 0x89c1e780e50006 0x7f413480ad0472 0xc1420540ad84ca) (w 0x4dc0b842638606 0xbc411341378612 0xaf4136829e84d3 0x1074113426d8576)) (q (w 0xaee19f8384853f 0xd140ef83310965 0xb7e2ca820083bf 0x12e2107c1c3041d) (w 0x11b414842f18466 0x44400743038196 0x4460fd80f4801f 0x126219fc36909c5))) (q (q (w 0x3dc080850107ea 0xc242394345894e 0x7f412e81e686a3 0xd221a9c21307e6) (w 0x72c11b4349863a 0x36417880e88397 0xbc604a853c81d3 0xc242a94355818a)) (q (w 0x43424b835509d2 0xa426b814101ee 0xb042bd824d03ae 0x31c19343558aea) (w 0x3ca076c04301da 0x3ce021852500ca 0x10ac16a841903c5 0x14c40cc832f0342))))))))) (q (q (q (q (q (q (q (q (w 0x93403c809509d2 0x504086810901ee 0x10c1fd84b903ae 0xd542ba82c10af6) (w 0x3b611584b901da 0x75c0a0823b03f5 0x135a0ccc04307f6 0xa405480c7076e)) (q (w 0x7ee12080f283af 0x11bc0fb81dd0769 0x10b41fb841909f6 0x52c0b884350856) (w 0x14f403c809509d2 0x128424882cd03ae 0x43c084810d08f6 0x6b409280f301ee))) (q (q (w 0x3b413e819903f6 0x138c25c80290086 0x3b600984d10a2a 0x3640a5c0130a39) (w 0x43c2de40ed81da 0x75e183817c8333 0x45c0df82050485 0x7ee01482f483bb)) (q (w 0x2aa03ec0d900f9 0xbb40ef40ab8466 0x8ce11a827083bf 0x41a056c0290159) (w 0x5bc1b841078462 0xbe01784b8846b 0x10aa138c51f048d 0xff412342cd885e)))) (q (q (q (w 0x125c03d84ca85db 0x125c07e813280f7 0x5442e941338966 0x2dc26942f58b9a) (w 0x4fa1aac4af09be 0x156c277413f82d6 0x2b20b5c4e3067e 0xb3415940ad865e)) (q (w 0xd962a383a0859b 0x12fc26680850969 0x12c0f38149056e 0x944048404b8292) (w 0x52621084ca8123 0x13b4272809109d5 0xb5405b81e88123 0x94618e80e483d3))) (q (q (w 0xc761d582d509dd 0x4f6151813d0711 0xa8e03480650add 0x166a0f1c29f03c5) (w 0xdea1b3c36f02aa 0xe2a0abc27b02ae 0x23c19940f981f2 0xdae084848c84f7)) (q (w 0xda21bcc0c30b09 0x6a21c1c3290b4a 0xe161e4816f0b02 0xcae195832d0a6d) (w 0xfaa196c03d01e9 0x5f21c4c29100de 0x554053402b8056 0x942053c15706f6))))) (q (q (q (q (w 0xf7c1a741558072 0x70c0cb82de82af 0x83a118c231041e 0xd0c091425182b2) (w 0x5bc06285c70442 0xe221a1c3c905bf 0x5aa1a7c34308aa 0x10ac208845d004e)) (q (w 0xd0c178834f04de 0xa24086810f01ee 0x2a410742f1818a 0xd3e16d82908687) (w 0xdee11b835907c1 0x111c19d83230701 0xdd41ea4323846e 0xe060e1831e8677))) (q (q (w 0x1212058c0b10271 0xb040e9429f853e 0xe26016820c83a7 0x260ed800903b1) (w 0x6720ecc23101d1 0x11041e181270366 0x5ec0cd40df81be 0x5ee10481cd043a)) (q (w 0x6ce1ad8399074d 0x5ec0e3827902b6 0x4ac1e284370802 0x78405980dd025a) (w 0x14b40e181d903fe 0x113410083d107ee 0x15c41d3417b8426 0x10dc0e681d10722)))) (q (q (q (w 0x56c0af83c501be 0x36c18f82b5041e 0xfdc226817b0102 0x70c10082130a5a) (w 0x85403080d081b7 0x1fc14f84ee81a3 0x5ee16a846e81bf 0x76e0a6804303c9)) (q (w 0x3141cb81a50221 0x31411d81108463 0x3c2088c04301e6 0x8c40d640f18482) (w 0x3c40d681350baa 0x4d41af81da81e3 0x6b610f8123053a 0xe5a0edc2df06bd))) (q (q (w 0x6b40ed81e5034a 0xfd2078c11101e2 0x6d41c44111821a 0x6d607f8480834b) (w 0x1242067c113019d 0xd020edc4ad01fa 0x11e4265849f065e 0xbdc188850a83cb)) (q (w 0x126406f84d08463 0x1d40664241893a 0xcc05a80e484f3 0xa76187848a816b) (w 0x26a16fc01309a1 0x4fa04dc2fb05d6 0xb840f3413f823a 0x5c62a2817085ef)))))) (q (q (q (q (q (w 0x13a2187c42f0856 0xc46126825f0852 0x42a18fc0fd0971 0x42e0fe8247065e) (w 0xcbe274807909e9 0xe2607384bd01c5 0xc1400a800704ad 0xa7c0f7823903c6)) (q (w 0x4c26041e385aa 0x95c178814a84af 0x161a014c02909b6 0xab4148806f0476) (w 0x8ac064814101da 0xd72182c14b0026 0xf242e585a3035a 0xa40a580c9060a))) (q (q (w 0x13ba0d6c2570456 0x134424c807f026e 0x43c08683fd035a 0x13a4115814101ee) (w 0x3b415680290296 0xb241a840298026 0x1fe014827105da 0x802076c029044d)) (q (w 0xa412341378052 0x52e220832a8283 0x7841cc812f0789 0x4be014808505ce) (w 0x90a0d6c21b038d 0xcca100c1a9074a 0xa42174087810e 0x7f601481fc844f)))) (q (q (q (w 0x67209cc0290271 0xa40cd419d8052 0x67e014819e8337 0x39a071c02901c5) (w 0xa407240e78052 0x78601481e081cb 0x7fa0f7c02903dd 0xa423241ff8052)) (q (w 0x84e01482128457 0x8e211bc029046d 0xa41a342398052 0x95e0148264848f) (w 0xa52132c02904fd 0xa402c427f8052 0xa5601482e880b3 0xaea164c02905dd))) (q (q (w 0xa41a942bb8052 0x9a6014826885cf 0xbb2138c02904e1 0xa40e542e98052) (w 0xb3601482cc8397 0x4ca176c0290691 0xa419b41338052 0x556014815485df)) (q (w 0x2c214fc029053d 0xa41bd40b18052 0xc8e0148322860b 0x22199c0290aa9) (w 0xa406f40098052 0x36e01480da81bf 0xc3a05ac0290169 0xa4085430f8052))))) (q (q (q (q (w 0xcde01483888217 0x2b2014c02903c5 0xbc407840ad81f6 0x78e104819a81e3) (w 0x8e2104c34108f1 0x14840694347810a 0x3dc11580db0652 0x3fc243801f01f6)) (q (w 0xd2421281ec8693 0x12e401c8501058e 0x6aa1a4c2370826 0x136c01380dd04a2) (w 0x946126838503da 0x14400685d101a5 0x7c07e849901ee 0x140425c80ff090e))) (q (q (w 0x1c403680ce80a3 0xbf4180822b0652 0x130c0dd825105fe 0x104c163801f0692) (w 0x121c07e8499046e 0x94628084b901fe 0x33c10d84430a41 0x5aa067c07101a6)) (q (w 0x7c01380cf0672 0x4dc1e8801309a2 0x15c1528050819f 0x3fc243801f01ee) (w 0x3dc06785010972 0x121c07e84990a02 0x94411b841301fe 0x138c25c801309a2)))) (q (q (q (w 0xe7c1bf819a80a3 0x130c163803903d6 0x104c02881b10376 0x89c11b852d0896) (w 0x138c12884f3026e 0x4c26880ff090e 0x13413640518972 0x1d4051809f01ae)) (q (w 0x6f409182250406 0x15aa026c0f7037e 0x174412180cd013a 0x13402d800d00e2) (w 0x7c12480f7059e 0x121c07e84990a02 0x7e02884b901fe 0x18c00782d90495))) (q (q (w 0x7c189850105f6 0x121a007c31f0932 0x3e25c800f01fe 0x7e0e3801b031d) (w 0x4141ca80730245 0x1360dd81b9036e 0xf601e804308f9 0x10c405a81210295)) (q (w 0xa0c1e34051879e 0x9fc0c280030816 0x108c05782c90472 0xa5c12b405781da) (w 0x3b420a82c303d6 0x14dc18581fc80e7 0x33e27084ac80eb 0x129c18f80f70919))))))) (q (q (q (q (q (q (w 0x36c26840d38202 0x34c24c40d78026 0x56c0af855081a7 0x76428980e881b7) (w 0x34c045800e81fb 0x13d411885ac801f 0x47c04580488297 0x27c0a782428117)) (q (w 0x30427b409f840a 0x121c07f84b8829f 0x4ec2ae805882bf 0x3c0098523008e) (w 0x34c10281f101ee 0xf209dc2770602 0x118c253822b0206 0xc0409d85e70172))) (q (q (w 0x34c07b800f0a46 0x118c0e9805a807b 0x10ac2f380b90042 0x27401e82270246) (w 0x1b417d83010626 0x23c13d8205047a 0x8607b80d3001e 0x86c11582b509a5)) (q (w 0x6f401f8243007b 0x17c09184630092 0x23c29185e70172 0x126144827b0152) (w 0x2e402f8229013d 0x9ec047811d0512 0xc04036850280b7 0x9ec010805b0092)))) (q (q (q (w 0x34c007801309a2 0xf40ea402181ee 0x22c1d88301007e 0x1ac16c84630146) (w 0xa242f380b900be 0x148c04780210406 0x3c13d80a901ee 0x3e00984d101a6)) (q (w 0x130a010c1a70985 0x25417d403d8082 0x7415d403f85b6 0x884261401b8036) (w 0x16e0b484c28093 0x1c00a829905ed 0x7bc0fe841d04ce 0x50407682690472))) (q (q (w 0x12bc12384b2800f 0x137a00ac4b1096a 0x4fa02fc29f0526 0xf92035c013036e) (w 0x3a2045c131078a 0xf8c1e080330166 0xa9c0f081f50262 0xce09b83f70386)) (q (w 0x502047c08507b1 0x6ac261409d8596 0x95c1578184813f 0x28c02884d08147) (w 0x3b41e780e50472 0xc042d6818c80a3 0x34e1f381668147 0x40e12d82d10571))))) (q (q (q (q (w 0x4c6047812506e5 0xb9a09dc08101cd 0x21409fc2390152 0x5a6020828682cf) (w 0x4e40f482970509 0x2dc02841398006 0x92a028c0ed0846 0x4ea0b5c2cf04b2)) (q (w 0x50c045413b806e 0x50e02884ee8117 0x7841aa80050065 0x3640f7823900fa) (w 0x84c1e580ed079e 0xe04004407d8386 0x87408c81f30236 0xf141ff83e3015a))) (q (q (w 0x5e400b84410782 0x2dc176820f056a 0x84c22683cb06c2 0x137a004c0810386) (w 0x4c03e80090286 0xcac03a400986c2 0xbcc09d80b5077a 0x2426b84d30242)) (q (w 0x89c076842b079e 0x131c02884ca8013 0x260048013098a 0x9c0d581bb005d) (w 0x36410780e502b2 0xbe26180ed079e 0x10cc16283ad0a6d 0xb4c12683a903da)))) (q (q (q (w 0x3b420a82fb05fa 0xa52028c213089a 0x38403980510602 0x70c0408079005e) (w 0x113c1728334805f 0x7ec2e18427052a 0xbc01c815500e6 0x8fc076842b079e)) (q (w 0x13a426d8081062e 0xca004c009010a 0xd840f7822d006e 0x26271800909b6) (w 0x782017c307027d 0xce0e182a70116 0x1422004c00905bd 0x9c06c80ed079e))) (q (q (w 0x1e404284e909ea 0x21427483190012 0x50201bc00900f2 0x97c18082bd0582) (w 0xc1c00340518b5a 0x7bc013805109d2 0x1e16f80370012 0x147c1148071014d)) (q (w 0x54418882430602 0x166c1b9811f023a 0x3c07b859706de 0x26009800709a2) (w 0x2201bc20b09e5 0x23c153812503e2 0x84c1e5835f010a 0x1c268800f09d2)))))) (q (q (q (q (q (w 0xc42028c4db0026 0x28c14f4071860e 0x36c1a1407389ae 0x49c16981cf0ade) (w 0x23c1d583a70256 0x84c0ff83cb089a 0x22203ac0850386 0x11ec18881030a4e)) (q (w 0x36405180cf01fe 0x1f6146831709a2 0x134400784e900ea 0x1c009814706ae) (w 0x4c2028c0510986 0x3c27482130796 0x1d6009800709a2 0x1c044c0fb01ad))) (q (q (w 0x134404280730117 0x1c00784e90026 0x1702028c4c300a2 0xb4c2b7814f0082) (w 0x241ab835f0756 0x11340f8808f024a 0x70c10981ff0796 0x4c268808501b2)) (q (w 0x144003800f09d2 0x1dc0ba81aa8013 0x149c0b481bb0082 0x76c06780ff08f6) (w 0x364009800900fa 0xc5c028800701ee 0x41403180a08013 0x9cc081856f0afa)))) (q (q (q (w 0x3dc2d380c104b6 0x13ba020c2a3051a 0x1cc03a835707de 0x2141098071089a) (w 0x3c274801309a2 0x90a004c009000e 0x1460d88193035a 0x94c15b829705c1)) (q (w 0x1074214822b049e 0xda40c6801d01da 0x144c07e80ed082a 0x21406c808b09a6) (w 0x3c274801309a2 0x57a004c009000e 0x23c09282010376 0x7fc1e583d103e2))) (q (q (w 0x3640e18213026e 0x4c268808501ee 0x1c26d800f09d2 0x6ca003c0090986) (w 0x170c0ad83c50872 0xad418a801f038e 0xf44109844d0386 0x78a004c12b026e)) (q (w 0x14400481d901ba 0x4dc1e8852d01ee 0x70c04281ff03e2 0x13a410983cb011e) (w 0x2600984d1001e 0x80200ec0b70369 0x7fc0f081f1024a 0x4dc1e882130796))))) (q (q (q (q (w 0x18e09684f0803f 0x13440e183810516 0x14b410983cb02c2 0x13cc0098007026e) (w 0x24096808e80e3 0x4c00784e909a2 0x1c603884c28013 0xb5a039c00709e1)) (q (w 0x1d61d583a705c6 0x170c20b807306b2 0x84c22680850102 0xc1203bc1c3016e) (w 0xe9c1cc839302ba 0x141e2803306b2 0x1dc0f782a703c2 0x84c22683cb0322))) (q (q (w 0x1c427981c30166 0xd64278400585be 0x74409483c28067 0x5e40b183a70882) (w 0xad40e1820f06b2 0x8e4109844d087a 0xb7c00284f109e6 0x9f41324005800e)) (q (w 0xb4c097832702ba 0x70c1ac83ab074e 0x4c268800f09d2 0xf2c27980b30152) (w 0x1cc0028213089a 0x158c04740778ab2 0x9c10983cb041e 0x1dc03ec08501d2)))) (q (q (q (w 0x1400784e909a2 0xcfa002c01300e2 0x9f4076841501c2 0x17041fe85b880e3) (w 0x7840138125032a 0x8fc225807103de 0x1cc0e182130796 0xd740548325051a)) (q (w 0x13442ac8005000e 0x5e406940718026 0xc15a820f002e 0x3b41e780e509a2) (w 0xdf40c880710472 0x782001c013000a 0x154200bc22d0552 0xe440ad814503e6))) (q (q (w 0xd6c0968107041a 0x170c21c841700ea 0x11341be80b301c2 0x5c0428081062e) (w 0x70c002835d028e 0xc26182130796 0xf0a038c013000e 0x11041c881cd0556)) (q (w 0x83c154803102b6 0x1c40aa80e5056a 0x140098147002e 0xf2c07683cf0986) (w 0x1c1ae80030426 0x3e412140178386 0x7c408b820d0362 0x1204070807b02b2)))))))) (q (q (q (q (q (q (q (w 0x6940f0828b0722 0x4c05b84d90a9a 0x14b410983cb0986 0x70c003835d026e) (w 0x73415580da80e3 0x83c04081970722 0x1c411c80e5056a 0x130c00281c3002e)) (q (w 0x84c1e580ed079e 0xe0c22740178006 0x5240a384c7014a 0x1c626180d90152) (w 0x101c039c30d0139 0x4e4274816b05ba 0x13e40a384cb04fe 0x11e401380350062))) (q (q (w 0xbbc11c80e5098e 0x1054211807102aa 0x8fc076842b079e 0x1c261837d06ba) (w 0xc00280170026 0x48c01182788007 0x6ec02684f70ba2 0x3dc00f80f70372)) (q (w 0x5e035801309a2 0x13c00b80a900f9 0x3c274808501b2 0x4c26881c306ba) (w 0x5c04484c2802f 0x160018007000a 0x1f400f81bb0039 0x3dc0e180090986)))) (q (q (q (w 0x1426884e9010a 0xc00782130796 0x142001c4db0026 0x4dc1e881ff03e2) (w 0xc25c40058386 0x66403285a8800f 0xa8c0774009800e 0x62c1874017818e)) (q (w 0x1e42b580ee803b 0xc3c031830103c2 0x4dc1fb80f30986 0x136c0e180030972) (w 0x16b4180830e803f 0x1344004801d003e 0x123423140098026 0xca428b8542803b))) (q (q (w 0x10c42f384e903ae 0x9ea00fc00701da 0xacc04a83010ad6 0x3b4218801d03fa) (w 0x7c00180090972 0x138c18382948007 0x24001801d89d2 0x118c2a282568007)) (q (w 0xfc18081708013 0x9c200fc0ed0862 0x434004801f0a8a 0xc0038109021e) (w 0xca419084628007 0x26076843102fa 0x7e24c817b09dd 0x8e174807f0ad1))))) (q (q (q (q (w 0xeac169822f0575 0x130a018c213089a 0x5bc26140358376 0x11e0c88046807f) (w 0x5ca026c1a90985 0x6bc261404f8322 0x10e02184c280a3 0x130a035c1a30985)) (q (w 0x6442364071826a 0x1de0c8836c80eb 0x130a03ec19107f1 0x14f4261407f851e) (w 0x2260c884608103 0x130a045c1f90985 0x8d4261408f8b7e 0x28629984c2813b))) (q (q (w 0xc0a051c5250985 0xbd426140a58322 0x2b61e484c2814f 0x130a059c32d0985) (w 0xbc426140b5829a 0x30607884c2816f 0x130a063c2610985 0x3c27440cf81e6)) (q (w 0x35e18480de81a7 0xdc19980790009 0x103c05e802701de 0x14b406784f309b6) (w 0x3dc0038017026e 0x44424c40058006 0xc00284a70202 0x9741154005800e)))) (q (q (q (w 0xfcc0c584e303ce 0x2f407780790426 0xd14069800f01ee 0x1600280070006) (w 0x2e425384630161 0x136c00384ef003e 0xc069821307e6 0xc82001c2df000a)) (q (w 0x16240bf40058082 0x3b420e805e800f 0x7e1038002802f 0xde001835d0159) (w 0x113c15880ab0635 0xc601980308083 0xc06183790382 0xaec13e85668067))) (q (q (w 0x13c4001815906b2 0x13440b384b880bf 0x13cc02f84e9060e 0x2ae07d84b880bf) (w 0x17c27980330a01 0x10425c403382b2 0x138c15d836309a2 0x1434113842b06b2)) (q (w 0x1cc11b843f026e 0x6c40e2404189e2 0x494028804d007a 0x112c01ec4f10676) (w 0x13611b843f044e 0x592028c0990005 0x8401380e50036 0x49400581b102ee)))))) (q (q (q (q (q (w 0xcec1b184b906ca 0x89c225835906ea 0x8dc21f81370a1a 0x2e02084f1003e) (w 0x13402884a70156 0x6e01b803309e6 0xa00fc1c90005 0x5b40014021843e)) (q (w 0xde01f80028067 0xa01fc0cb0005 0x324001404d8186 0x266062800280bf) (w 0xa058c2230005 0x85400140b9817e 0x2fe10c8002817b 0xa02dc05b0005))) (q (q (w 0x14e400140c38422 0x1d603a8002818b 0xa064c3710005 0x1fc00140cb881a) (w 0x33e144800280ff 0xa06cc4a90005 0x175400140db872e 0x37e201800281bb)) (q (w 0xa029c0530005 0x2340014025804a 0x2ee05d8002811b 0xa044c0890005) (w 0x23c001408b8116 0x27604e8002811f 0xa078c2170005 0x29400140f38b0a)))) (q (q (q (w 0x1260248002814b 0xa056c0ad0005 0x171c00140f986f2 0x346068800281fb) (w 0xa05bc0b70005 0x159c00140c18182 0x3fe14a84e28007 0x12a00dc0130035)) (q (w 0x15a025c4e9060e 0x7f4277830d0616 0x12e40588463094e 0x7c4029854480af) (w 0x23423a80590282 0x14c231802a80a7 0x36400f806f0246 0x2f402d82270856))) (q (q (w 0x6c401a81ca8057 0x6c27980570056 0x90a015c35d015a 0x9340bf806b0162) (w 0xc1c02c81df03e2 0x3dc06980ab094e 0x6c076841d0056 0x13c2015c35d015a)) (q (w 0xc2c14d824500aa 0xa5422780730646 0x111c113842b09c6 0x4541374053846e) (w 0x10402940558226 0x5419880168083 0x34c025830705aa 0x13cc0208015801e))))) (q (q (q (q (w 0xd7405680ed083a 0x5e00d81590056 0xd74056803d09e5 0x89c2258237087e) (w 0x2c07884a68057 0x3b420e84f3002a 0x5c015835d015a 0xf4c0bf40158036)) (q (w 0x394278802706b2 0x8dc21f81370a1a 0x6c01b84f30972 0x129a00bc0150152) (w 0x5c01ec0ab0172 0x36a00ac02b002a 0x13ca00bc4a70162 0x56400a801b0082))) (q (q (w 0x2c00b402b806e 0xd7403f802b09e6 0x137a005c01b002a 0xd7416a807f0122) (w 0x10fc076841d0096 0x2c00780d3046e 0xcc2005c01b002a 0x3b411c8423057e)) (q (w 0x98c075401589d2 0x20c00083c704fe 0x38c07280190662 0x4dc28684e9002a) (w 0x1fa000c2270856 0x4c005401586ba 0x5e02f809c8017 0x17c173810d0a3d)))) (q (q (q (w 0x13a404080a300f2 0x6600580b700be 0x1a421580b304d5 0x13a400c8291044e) (w 0xd7405b801700be 0x28c1bb40198016 0x17c00b801901ee 0x28200bc00b06ba)) (q (w 0xd7401b80150312 0x540218006802b 0x1e00580b7002e 0x2c00380b70039) (w 0x35c0628498800f 0x2dc07b84e909a2 0x4c0058017000e 0x2e01b834e800f))) (q (q (w 0xf3c07382c900f5 0x9c13a401581da 0x48c1a580710a6a 0x16c01084b909a2) (w 0x13a41e780bd002f 0x3b4047835f05f2 0x2ac07984a68033 0x6600380190037)) (q (w 0x5c274800b00ad 0xf3c05e84f3000e 0x6c047801901da 0xd2c25c400b817e) (w 0x48c03880b5004e 0x13a402d800b003e 0xf3c1af800705f2 0x5e268803701da))))))) (q (q (q (q (q (q (w 0x5404d8153094d 0x1140f781dd012e 0x1c429a8275004e 0x19c14881230972) (w 0x5c0378061003e 0x2c061805b006e 0xd9c1214015800e 0x7c09180710a6a)) (q (w 0xd7c061805b000e 0x2c01b801501ee 0x3f402481228017 0x118a00ac007018e) (w 0x5e1fe81a100aa 0x372005c00b0029 0x425c4019818e 0x1c17c803f055a))) (q (q (w 0x2c054803706be 0x6e01f800a8003 0x129c17d83010215 0x2c03280b900da) (w 0xa0200ec01b0002 0x6c00e84e902ae 0x407683cf0846 0xf401b800b0152)) (q (w 0x6404540018016 0x134200cc001000e 0xbe427484b9068e 0xd7c00580a9000e) (w 0xc04008401d8032 0xff413781410406 0x10c401a852f002e 0x27c053807901da)))) (q (q (q (w 0x55c07284e9004e 0x2c05480070472 0xf3c00d835f0002 0x6400e80ed0846) (w 0x4c005803d0972 0x1c02d80c08003 0x2003c0150002 0x121a000c0070132)) (q (w 0x1344031819f005a 0x1e11b85290972 0x175c006811700b9 0x3ec004830108ea) (w 0x2c401981230972 0x61a005c0b1094e 0x4cc13e83b9067a 0xe8c194825505d6))) (q (q (w 0x108c1ae811502a6 0xcc09181dd01da 0x4ca006c0bd00c2 0x118c24d829d0466) (w 0x3b4218800d094e 0x2c019812303ba 0x24a005c35d0b56 0x3607683cf0162)) (q (w 0x9f4031828b0309 0x95425c82090266 0x35407b81130652 0x3b42188423019a) (w 0x84c1e582370a52 0xd7404980bd0382 0x2f403080ed079e 0x16ac005813d001a))))) (q (q (q (q (w 0x2e0ac835d0066 0x332006c03109e5 0x8cc2774011822a 0x18400884a7001a) (w 0x60c0ac80890382 0x12e4003804f0302 0x1e0ac80010016 0x138c01c810709e1)) (q (w 0x400384d10972 0xd74064400782b2 0x14fc2734007800e 0x10fc26884f109e6) (w 0x4003800b846e 0x8400f80bc800f 0x14a40cd4007800e 0xc04004400d846e))) (q (q (w 0x138c05c806d05f6 0x1e40aa83df09d2 0x2a407683cf0472 0x12e42688001000e) (w 0xcba005c0010016 0x4dc286823907be 0x5618080fe8023 0x3b420a82c703d9)) (q (w 0x660e080f2802f 0xbf4126801709c5 0x13a40f78079002a 0x5625c81ef010a) (w 0x400bc03909c5 0x2200ac4b9002a 0xd5c18083ab0032 0x163417c85ad05a6)))) (q (q (q (w 0x39403c84e90152 0x3b41e781ef0696 0x126200cc213089a 0xc7427481f70296) (w 0xd6c07981c103fe 0x2bc19b84a7086e 0x2a407083f109de 0xdf400c80270022)) (q (w 0x113407683cf06c2 0x13ba008c0010426 0x13a4042802f0052 0xd84008835f05f2) (w 0x2e0058015055a 0x46277818b0909 0x4c268800b0971 0x165c1c380de8017))) (q (q (w 0x3440f085a7024a 0x3e402880b10382 0xec26880f7009a 0x4dc1fb84d1010a) (w 0x4200ac00b01a6 0x3b420e84d1010a 0x5400cc00f01a6 0x6400080a50016)) (q (w 0x5c07440158016 0x2c06984d1010a 0x5400380a90002 0xec00540158026) (w 0x16002800a802f 0x96c002835f00ed 0x13405880d10b4e 0x2c07b8001002e)))))) (q (q (q (q (w 0xea002c0150026 0x4c0028007009a 0x107400840058016 0x1344042800f01da) (w 0x2c00280d30026 0x11c22e40058972 0x32a003c0050002 0x15e2005c025008e)) (q (w 0x147c12040118b1e 0x19c044401589d2 0x43c06740178002 0xb32003c005000e) (w 0x43c07780690542 0x13a400280230176 0x14000800b000e 0x2f2003c0050132))) (q (q (w 0x662c6823b00de 0xd32001c28d0005 0x10c400681e5020e 0xc06480ed02b2) (w 0x664013801906ba 0x2ec04a80cf01ea 0x1400380130002 0x3600b80108007)) (q (w 0x139a008c10f0b51 0x6741a682570736 0x3b421881e500c6 0x84c21e81370a5a) (w 0x25407a802708c6 0x1f4006801106d6 0x4001835f09e6 0xe0038013000a)))) (q (q (w 0xe00180990009 0xc043851f0011 0x2600280bb000e 0x10ac0fe834106a1) (w 0x1d415084e9044e 0x2400080110176 0x1404380070006 0x52001c0050132)) (q (w 0x405d800b068a 0xc002800f0026 0x2ec04383948003 0x1400080110006) (w 0x50132 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2514915 : (runProg 5 (evenMask 217) (s2514915,get4 s2514915 0) p2514915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h57 h59 h61 h62 h67 h69 h95 h96 h97 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u56 := (R (R (R Z4164 u62 62) u120 120) u126 126)
  have u60 := (R (R (R Z4167 u62 62) u124 124) u126 126)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2514915 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u96 Z1426 96),Z3603,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z529,Z1866,Z3908,Z529⟩,⟨(R u48 Z790 48),Z2223,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u82 Z1107 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z289,(R u96 Z1528 96),Z3735,Z289⟩,⟨Z613,(R u98 Z1937 98),Z3945,Z613⟩,⟨(R u82 Z910 82),(R (R Z2323 u111 111) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1156,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1156,Z1156⟩⟩,⟨⟨Z336,(R u128 (R u96 Z1652 96) 128),Z3791,Z336⟩,⟨(R u73 Z651 73),Z2011,Z4024,(R u73 Z651 73)⟩,⟨(R (R Z969 u67 67) u81 81),(R u63 (R u48 Z2390 48) 63),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1235,Z3319,Z1235,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1794 u67 67) u97 97),Z3868,(R u73 (R u65 Z440 65) 73)⟩,⟨Z735,(R u34 Z2122 34),Z4108,Z735⟩,⟨Z1038,Z2594,Z1038,Z1038⟩,⟨(R Z1367 u59 59),Z3496,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1455,Z3635,(R u1 Z102 1)⟩,⟨(R u73 Z541 73),Z1881,Z3918,(R u73 Z541 73)⟩,⟨(R u96 Z806 96),(R u48 Z2230 48),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R u82 Z1115 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z304,(R Z1551 u126 126),Z3756,Z304⟩,⟨Z618,(R u98 Z1949 98),Z3963,Z618⟩,⟨Z926,Z2329,Z926,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u98 Z1739 98),Z3817,(R (R Z352 u67 67) u69 69)⟩,⟨Z660,(R u48 Z2020 48),Z4039,Z660⟩,⟨(R u82 Z998 82),(R u63 Z2398 63),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u73 Z1267 73),Z3328,(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u34 Z1810 34),Z3882,(R u73 (R u65 Z447 65) 73)⟩,⟨Z750,(R u98 Z2148 98),(R (R Z4123 u62 62) u126 126),Z750⟩,⟨Z1051,(R (R Z2620 u55 55) u59 59),Z1051,Z1051⟩,⟨(R (R Z1389 u95 95) u123 123),Z3536,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1478,Z3680,(R (R Z190 u66 66) u67 67)⟩,⟨Z548,(R (R Z1901 u69 69) u97 97),Z3924,Z548⟩,⟨Z814,Z2253,Z814,Z814⟩,⟨Z1129,Z2753,Z1129,Z1129⟩⟩,⟨⟨Z314,(R u63 Z1571 63),Z3762,Z314⟩,⟨Z628,Z1971,Z3970,Z628⟩,⟨(R Z940 u17 17),(R u48 Z2342 48),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1182,(R (R (R (R Z3012 u114 114) u121 121) u124 124) u126 126),Z1182,Z1182⟩⟩,⟨⟨Z400,Z1763,Z3832,Z400⟩,⟨Z720,Z2044,(R (R Z4049 u62 62) u126 126),Z720⟩,⟨(R u82 Z1009 82),(R (R u48 Z2458 48) u64 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1306 18),Z3339,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u73 Z486 73),(R u98 Z1829 98),Z3886,(R u73 Z486 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R Z2193 u59 59),(R (R Z4157 u62 62) u126 126),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2645 u119 119) u123 123),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1394,Z3543,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1499 u95 95) u125 125),Z3716,(R u1 Z207 1)⟩,⟨Z557,(R u34 Z1916 34),(R (R Z3939 u62 62) u126 126),Z557⟩,⟨(R u18 Z891 18),(R Z2297 u61 61),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨(R Z1151 u55 55),(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨Z320,(R u128 (R u96 Z1647 96) 128),Z3774,Z320⟩,⟨(R u73 Z645 73),(R (R Z2005 u111 111) u119 119),(R (R Z3980 u62 62) u126 126),(R u73 Z645 73)⟩,⟨Z961,Z2364,Z961,Z961⟩,⟨(R u96 Z1213 96),(R u63 Z3246 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z404,Z1777,Z3858,Z404⟩,⟨Z724,(R u73 Z2094 73),Z4059,Z724⟩,⟨Z1023,(R u57 Z2499 57),Z1023,Z1023⟩,⟨(R Z1363 u59 59),Z3465,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z512,(R u98 Z1840 98),Z3901,Z512⟩,⟨Z779,(R (R Z2217 u111 111) u123 123),Z779,Z779⟩,⟨(R u18 Z1081 18),(R u60 (R u56 Z2665 56) 60),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u60 Z1410 60),Z3589,(R u60 Z1410 60),(R u60 Z1410 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u96 Z1432 96),Z3613,(R u1 Z99 1)⟩,⟨Z530,Z1872,Z3912,Z530⟩,⟨(R u48 Z792 48),(R u48 Z2224 48),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u82 Z1108 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u96 Z1529 96),Z3739,(R (R Z296 u66 66) u69 69)⟩,⟨Z614,(R u98 Z1938 98),Z3949,Z614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2325 u111 111) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1158,(R u57 Z2920 57),Z1158,Z1158⟩⟩,⟨⟨Z346,(R u96 (R Z1653 u95 95) 96),Z3792,Z346⟩,⟨Z654,(R u48 Z2013 48),(R (R Z4033 u62 62) u126 126),Z654⟩,⟨(R u18 Z972 18),(R u63 (R u48 Z2392 48) 63),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u57 Z1248 57),Z3321,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1795 u67 67) u97 97),Z3875,(R u73 (R u65 Z441 65) 73)⟩,⟨Z747,(R u34 Z2125 34),(R (R Z4113 u62 62) u126 126),Z747⟩,⟨Z1043,(R (R Z2615 u55 55) u59 59),Z1043,Z1043⟩,⟨Z1369,Z3500,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1469 u61 61),Z3641,(R u1 Z104 1)⟩,⟨(R u73 Z542 73),Z1886,Z3919,(R u73 Z542 73)⟩,⟨Z808,(R u60 (R u48 Z2235 48) 60),Z808,Z808⟩,⟨(R u82 Z1119 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z307,(R u63 Z1566 63),Z3758,Z307⟩,⟨Z620,(R u98 Z1950 98),Z3964,Z620⟩,⟨Z934,(R u48 Z2330 48),Z934,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z353,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3826,Z353⟩,⟨(R u73 Z663 73),(R u56 (R u48 Z2028 48) 56),Z4040,(R u73 Z663 73)⟩,⟨(R u82 Z999 82),(R u63 Z2401 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u73 Z1273 73),Z3333,(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1826 98),Z3883,(R u73 (R u65 Z449 65) 73)⟩,⟨Z752,(R u98 Z2154 98),Z4127,Z752⟩,⟨Z1053,Z2636,Z1053,Z1053⟩,⟨(R (R Z1390 u95 95) u123 123),Z3538,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1495 u95 95) u125 125),Z3684,(R (R Z191 u66 66) u67 67)⟩,⟨(R u73 Z550 73),(R (R Z1903 u69 69) u97 97),Z3928,(R u73 Z550 73)⟩,⟨(R u96 Z815 96),Z2258,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨Z1130,(R u56 Z2757 56),Z1130,Z1130⟩⟩,⟨⟨Z315,(R u63 Z1572 63),Z3763,Z315⟩,⟨Z632,(R Z1982 u55 55),Z3971,Z632⟩,⟨Z948,(R u48 Z2344 48),Z948,Z948⟩,⟨(R u56 Z1189 56),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z401,Z1764,Z3835,Z401⟩,⟨Z721,Z2064,Z4053,Z721⟩,⟨(R u82 Z1010 82),(R (R u48 Z2459 48) u64 64),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),Z3341,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 Z491 73),(R u98 Z1836 98),Z3895,(R u73 Z491 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z2195 u59 59),(R (R Z4161 u62 62) u126 126),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2646 u119 119) u123 123),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u60 Z1398 60),Z3572,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1500,Z3719,(R u1 Z211 1)⟩,⟨Z565,(R u34 Z1922 34),Z3940,Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2299 u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1153 u55 55),(R u56 Z2878 56),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z323,(R u128 (R u96 Z1648 96) 128),Z3784,Z323⟩,⟨Z647,(R (R Z2008 u111 111) u119 119),Z4017,Z647⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2376 u112 112) u126 126),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u96 Z1216 96),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z405,Z1778,Z3860,Z405⟩,⟨Z725,(R u73 Z2103 73),(R (R Z4064 u62 62) u126 126),Z725⟩,⟨Z1025,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1025,Z1025⟩,⟨(R Z1364 u59 59),Z3467,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z518,(R u98 Z1841 98),Z3902,Z518⟩,⟨(R u48 Z781 48),(R (R Z2219 u111 111) u123 123),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u18 Z1087 18),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u60 Z1414 60),Z3594,(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u96 Z1437 96),Z3620,(R u1 Z100 1)⟩,⟨Z531,(R Z1875 u33 33),Z3913,Z531⟩,⟨(R u48 Z795 48),(R u48 Z2228 48),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u82 Z1109 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 Z1538 96),Z3745,(R (R Z298 u66 66) u69 69)⟩,⟨Z616,(R u98 Z1942 98),Z3950,Z616⟩,⟨Z917,(R (R Z2326 u111 111) u125 125),Z917,Z917⟩,⟨Z1167,(R u57 Z2922 57),Z1167,Z1167⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3803,(R (R Z348 u67 67) u69 69)⟩,⟨(R u73 Z656 73),(R u48 Z2016 48),Z4034,(R u73 Z656 73)⟩,⟨(R u18 Z981 18),(R u63 Z2394 63),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1262,Z3325,Z1262,Z1262⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1796 u67 67) u97 97),Z3880,(R u73 (R u65 Z443 65) 73)⟩,⟨Z748,(R u34 Z2128 34),Z4114,Z748⟩,⟨(R Z1044 u17 17),(R (R Z2616 u55 55) u59 59),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1375,Z3505,Z1375,Z1375⟩⟩⟩,⟨⟨⟨Z184,(R Z1470 u61 61),Z3651,Z184⟩,⟨Z544,Z1892,Z3922,Z544⟩,⟨(R u96 Z809 96),(R u60 (R u48 Z2240 48) 60),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u82 Z1120 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z308,(R u63 Z1568 63),Z3760,Z308⟩,⟨Z621,Z1958,Z3965,Z621⟩,⟨Z935,(R u48 Z2331 48),Z935,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R u60 (R u57 Z2968 57) 60),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z385,Z1746,Z3829,Z385⟩,⟨Z718,(R u56 (R u48 Z2031 48) 56),Z4044,Z718⟩,⟨(R u82 Z1000 82),(R u63 Z2402 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),Z3335,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1827 98),Z3884,(R u73 (R u65 Z450 65) 73)⟩,⟨Z755,Z2170,Z4128,Z755⟩,⟨Z1058,(R (R Z2641 u119 119) u123 123),Z1058,Z1058⟩,⟨(R (R Z1392 u95 95) u123 123),Z3539,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1496 u95 95) u125 125),Z3686,(R u1 Z205 1)⟩,⟨(R u73 Z551 73),(R u34 Z1906 34),Z3929,(R u73 Z551 73)⟩,⟨(R u96 Z817 96),(R (R Z2275 u112 112) u124 124),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨Z1135,(R (R Z2778 u50 50) u62 62),Z1135,Z1135⟩⟩,⟨⟨Z317,(R u63 Z1573 63),Z3764,Z317⟩,⟨Z633,(R Z1983 u55 55),Z3975,Z633⟩,⟨Z950,(R Z2354 u62 62),Z950,Z950⟩,⟨(R u56 Z1192 56),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z402,Z1765,Z3837,Z402⟩,⟨Z722,(R u57 Z2076 57),Z4054,Z722⟩,⟨(R u82 Z1011 82),(R (R u48 Z2460 48) u64 64),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1337,Z3385,Z1337,Z1337⟩⟩,⟨⟨Z497,(R u98 Z1838 98),Z3896,Z497⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2196 u59 59),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u60 (R u56 Z2652 56) 60),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u60 Z1403 60),Z3575,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1526 u32 32) u62 62),Z3722,(R u1 Z212 1)⟩,⟨Z611,(R u98 Z1932 98),Z3943,Z611⟩,⟨(R u82 Z906 82),(R Z2300 u61 61),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1154 u55 55),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z334,(R u128 (R u96 Z1650 96) 128),Z3787,Z334⟩,⟨Z648,(R (R Z2009 u111 111) u119 119),Z4018,Z648⟩,⟨(R (R Z966 u67 67) u81 81),(R u63 (R u48 Z2385 48) 63),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u96 Z1222 96),Z3317,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1780,Z3861,(R u73 (R u65 Z434 65) 73)⟩,⟨Z726,Z2117,Z4103,Z726⟩,⟨Z1032,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z1032,Z1032⟩,⟨(R Z1365 u59 59),Z3488,(R Z1365 u59 59),(R Z1365 u59 59)⟩⟩,⟨⟨Z519,Z1852,Z3906,Z519⟩,⟨(R u48 Z784 48),(R (R Z2221 u111 111) u123 123),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u18 Z1089 18),Z2700,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u96 Z1421 96),Z3596,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1447,Z3632,(R u1 Z101 1)⟩,⟨(R u73 Z539 73),Z1880,(R (R Z3917 u62 62) u126 126),(R u73 Z539 73)⟩,⟨Z804,(R u60 (R u48 Z2229 48) 60),Z804,Z804⟩,⟨(R u82 Z1113 82),Z2745,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R u96 Z1540 96),Z3749,Z300⟩,⟨Z617,(R u98 Z1948 98),(R (R Z3960 u62 62) u126 126),Z617⟩,⟨Z922,(R (R Z2328 u111 111) u125 125),Z922,Z922⟩,⟨(R Z1176 u95 95),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u98 Z1735 98),Z3806,(R (R Z349 u67 67) u69 69)⟩,⟨(R u73 Z657 73),(R u56 (R u48 Z2019 48) 56),Z4038,(R u73 Z657 73)⟩,⟨(R u82 Z997 82),(R u63 Z2396 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u73 Z1264 73),Z3327,(R u73 Z1264 73),(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u34 Z1800 34),Z3881,(R u73 (R u65 Z446 65) 73)⟩,⟨Z749,(R u98 Z2145 98),Z4118,Z749⟩,⟨(R Z1046 u17 17),(R (R Z2619 u55 55) u59 59),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1381,Z3524,Z1381,Z1381⟩⟩⟩,⟨⟨⟨Z185,(R Z1473 u61 61),Z3670,Z185⟩,⟨Z545,(R (R Z1900 u69 69) u97 97),Z3923,Z545⟩,⟨(R u96 Z811 96),(R u60 (R u48 Z2242 48) 60),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u82 Z1121 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z309,(R u63 Z1569 63),Z3761,Z309⟩,⟨Z622,Z1962,Z3969,Z622⟩,⟨Z937,(R u48 Z2333 48),Z937,Z937⟩,⟨(R (R Z1181 u95 95) u119 119),(R u60 (R u57 Z2969 57) 60),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z391,Z1751,Z3830,Z391⟩,⟨Z719,Z2041,Z4045,Z719⟩,⟨(R u82 Z1008 82),(R (R u48 Z2456 48) u64 64),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u18 Z1303 18),Z3337,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1828 98),Z3885,(R u73 (R u65 Z452 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2191 u59 59),(R (R Z4132 u62 62) u126 126),(R (R Z773 u95 95) u111 111)⟩,⟨Z1064,(R (R Z2642 u119 119) u123 123),Z1064,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),Z3540,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1497 u95 95) u125 125),Z3706,(R u1 Z206 1)⟩,⟨(R u73 Z554 73),(R u34 Z1910 34),Z3930,(R u73 Z554 73)⟩,⟨(R u96 Z820 96),Z2276,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1141,Z2789,Z1141,Z1141⟩⟩,⟨⟨Z318,(R u128 (R u96 Z1645 96) 128),Z3773,Z318⟩,⟨Z634,Z1997,Z3976,Z634⟩,⟨Z952,Z2362,Z952,Z952⟩,⟨(R u96 Z1210 96),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z403,(R Z1769 u33 33),Z3854,Z403⟩,⟨Z723,(R (R Z2086 u9 9) u33 33),Z4055,Z723⟩,⟨(R u82 Z1012 82),Z2488,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1341,Z3460,Z1341,Z1341⟩⟩,⟨⟨Z498,(R u98 Z1839 98),Z3897,Z498⟩,⟨Z777,Z2205,Z777,Z777⟩,⟨(R u18 Z1077 18),(R u60 Z2656 60),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u60 Z1404 60),Z3579,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨Z288,(R u96 Z1527 96),Z3733,Z288⟩,⟨Z612,(R u98 Z1936 98),Z3944,Z612⟩,⟨(R u82 Z907 82),(R Z2302 u61 61),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1155 u55 55),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z335,(R u128 (R u96 Z1651 96) 128),Z3789,Z335⟩,⟨(R u73 Z650 73),(R (R Z2010 u111 111) u119 119),Z4022,(R u73 Z650 73)⟩,⟨(R (R Z967 u67 67) u81 81),(R u63 (R u48 Z2388 48) 63),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1225 96),Z3318,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1789,Z3866,(R u73 (R u65 Z437 65) 73)⟩,⟨Z729,(R u34 Z2119 34),Z4104,Z729⟩,⟨Z1037,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z1037,Z1037⟩,⟨(R Z1366 u59 59),Z3495,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z522,Z1856,Z3907,Z522⟩,⟨(R u48 Z786 48),(R (R Z2222 u111 111) u123 123),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u82 Z1103 82),Z2710,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1425 96),Z3598,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2514915 ok2514915)
