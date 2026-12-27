import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2386676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416622771) (lf 6376054863) (lf 141838208024582)) (node (lf 114910844559503) (lf 106115557073053) (lf 1974385) (lf 114910844559503)) (node (lf 8117414157133615939732) (lf 1679437) (lf 974959) (lf 8117414157133615939732)) (node (lf 385067) (lf 14564368533) (lf 1884262) (lf 385067))) (node (node (lf 92919001325703) (lf 100617327796375) (lf 843875) (lf 92919001325703)) (node (lf 12013756563) (lf 4722659250934043246624) (lf 2007157) (lf 12013756563)) (node (lf 123705863938201) (lf 114912858300615) (lf 3178789) (lf 123705863938201)) (node (lf 4058562945784431853606) (lf 118761685827734) (lf 113262583201856) (lf 4058562945784431853606))) (node (node (lf 13624500363) (lf 101717107974297) (lf 136904835915977) (lf 13624500363)) (node (lf 118209782145159) (lf 56630151028807) (lf 7986798647) (lf 118209782145159)) (node (lf 12081004712) (lf 123709085573321) (lf 1179664) (lf 12081004712)) (node (lf 62126769446959) (lf 119311441666201) (lf 131956831289446) (lf 62126769446959))) (node (node (lf 96216999387275) (lf 9150449853405433594024) (lf 1639371844329504812) (lf 96216999387275)) (node (lf 6789122479188201341064) (lf 14564270279) (lf 1121530463204868280) (lf 6789122479188201341064)) (node (lf 1035927981531660455) (lf 8855446076609772716176) (lf 131951596797976) (lf 1035927981531660455)) (node (lf 132504104607913) (lf 51682550038554) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 9799024774) (lf 12685090997) (lf 4722803383716721393696) (lf 9799024774)) (node (lf 114910844690577) (lf 12684992669) (lf 132507057856689) (lf 114910844690577)) (node (lf 18143888220177) (lf 14832738507) (lf 909375) (lf 18143888220177)) (node (lf 11544125578) (lf 1761367) (lf 105564793733166) (lf 11544125578))) (node (node (lf 110512261243017) (lf 101167352037526) (lf 4353927054535982366758) (lf 110512261243017)) (node (lf 86321931657363) (lf 106115288670369) (lf 16712114357) (lf 86321931657363)) (node (lf 106113677861009) (lf 936862535504150670) (lf 3211559) (lf 106113677861009)) (node (lf 97318524510375) (lf 53332287348761) (lf 131954281152576) (lf 97318524510375))) (node (node (lf 95118293049483) (lf 136902151184567) (lf 132506789159081) (lf 95118293049483)) (node (lf 1253401) (lf 127007486189767) (lf 4722911483303528562776) (lf 1253401)) (node (lf 56628003266567) (lf 123709085573265) (lf 113259361976336) (lf 56628003266567)) (node (lf 97318524526737) (lf 136903762026649) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 113811198713999) (lf 34088887402538) (lf 15906480301) (lf 113811198713999)) (node (lf 7969822190145161576584) (lf 15638077641) (lf 1941725) (lf 7969822190145161576584)) (node (lf 11879653543) (lf 679955) (lf 105563585773596) (lf 11879653543)) (node (lf 8855301943827497320616) (lf 15101305045) (lf 8855301943827497320616) (lf 8855301943827497320616)))) (node (node (node (lf 10134610055) (lf 16443220149) (lf 123709890961569) (lf 10134610055)) (node (lf 7674638256168252850312) (lf 516151) (lf 132506990739632) (lf 7674638256168252850312)) (node (lf 53328528777233) (lf 15906513101) (lf 8658034785) (lf 53328528777233)) (node (lf 11611234445) (lf 4353854988144777674774) (lf 131953073193006) (lf 11611234445))) (node (node (lf 10403029131) (lf 35737953558569) (lf 15571148966) (lf 10403029131)) (node (lf 954862087519248530) (lf 106115489988768) (lf 991351) (lf 954862087519248530)) (node (lf 864779649611399312) (lf 1712209) (lf 3195205) (lf 864779649611399312)) (node (lf 96768768688294) (lf 66526963769369) (lf 131955220676686) (lf 96768768688294))) (node (node (lf 112711552966797) (lf 106115288703129) (lf 1117024664621220008) (lf 112711552966797)) (node (lf 88520954929289) (lf 127008023109831) (lf 136905641238713) (lf 88520954929289)) (node (lf 127005338443943) (lf 132505178579089) (lf 85772107743256) (lf 127005338443943)) (node (lf 132503030849705) (lf 136903761928345) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 927820697673220230) (lf 1548349) (lf 7584211023) (lf 927820697673220230)) (node (lf 10470252690) (lf 8560262142083443769480) (lf 16443613373) (lf 10470252690)) (node (lf 11879653513) (lf 14228807826) (lf 131951865233436) (lf 11879653513)) (node (lf 1466419) (lf 15101304989) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13355901063) (lf 4353710855362368126998) (lf 123709823844512) (lf 13355901063)) (node (lf 12013707411) (lf 2398355985748246003744) (lf 64878971469906) (lf 12013707411)) (node (lf 53330676293657) (lf 1695823) (lf 8657838145) (lf 53330676293657)) (node (lf 15906250925) (lf 118211661586583) (lf 123157516910646) (lf 15906250925))) (node (node (lf 11476787339) (lf 66524279119897) (lf 66528037642343) (lf 11476787339)) (node (lf 100615582834823) (lf 1745097) (lf 974951) (lf 100615582834823)) (node (lf 160532187676712) (lf 62128917192721) (lf 3187075) (lf 160532187676712)) (node (lf 1450033) (lf 123709622509769) (lf 136353804124246) (lf 1450033))) (node (node (lf 918828892453707914) (lf 136902151184553) (lf 60479716802602) (lf 918828892453707914)) (node (lf 119307280507017) (lf 963883583378350214) (lf 136905574121656) (lf 119307280507017)) (node (lf 127005875364007) (lf 132506252353681) (lf 113259898847256) (lf 127005875364007)) (node (lf 106114751766673) (lf 5570650139) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1187857) (lf 4094074909) (lf 909359) (lf 1187857)) (node (lf 121506572181645) (lf 5302214667) (lf 1056887) (lf 121506572181645)) (node (lf 15637749897) (lf 16443416787) (lf 1572928) (lf 15637749897)) (node (lf 100617462112403) (lf 794719) (lf 100617462112403) (lf 100617462112403))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 1843297) (lf 1138823)) (node (lf 97317584773261) (lf 12953559213) (lf 62129856716849) (lf 97317584773261)) (node (lf 8117414157133615939724) (lf 7315497035) (lf 974943) (lf 8117414157133615939724)) (node (lf 352267) (lf 14832803989) (lf 1966192) (lf 352267))) (node (node (lf 110511187370119) (lf 828762948696850582) (lf 1892455) (lf 110511187370119)) (node (lf 14161240211) (lf 106115557171377) (lf 8121131093) (lf 14161240211)) (node (lf 106113677893777) (lf 114912858267791) (lf 3195173) (lf 106113677893777)) (node (lf 4058562945784431853582) (lf 118211594469526) (lf 117660629778496) (lf 4058562945784431853582))) (node (node (lf 7453250302387237781643) (lf 136901614297269) (lf 136904835915945) (lf 7453250302387237781643)) (node (lf 819738705199775878) (lf 56630687948871) (lf 7986667575) (lf 819738705199775878)) (node (lf 1368103) (lf 132505178595529) (lf 95667175669776) (lf 1368103)) (node (lf 62125695688721) (lf 136903762043033) (lf 136354877866086) (lf 62125695688721))) (node (node (lf 113809185431691) (lf 9150418326558640242840) (lf 16175177933) (lf 113809185431691)) (node (lf 7969714099905612644488) (lf 15638012103) (lf 2007277) (lf 7969714099905612644488)) (node (lf 1035923583082487942) (lf 1728595) (lf 136349643374616) (lf 1035923583082487942)) (node (lf 132503030800529) (lf 1810525) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 2617368583) (lf 12416622741) (lf 4722803383716721328160) (lf 2617368583)) (node (lf 6493974569610265067656) (lf 532543) (lf 132507057660081) (lf 6493974569610265067656)) (node (lf 35736342732825) (lf 15906480331) (lf 778303) (lf 35736342732825)) (node (lf 1417261) (lf 48934106587159) (lf 113261375242286) (lf 1417261))) (node (node (lf 900812294115631238) (lf 100617260679318) (lf 4353927053985891008550) (lf 900812294115631238)) (node (lf 99516339658901) (lf 869298094524989600) (lf 136905641074869) (lf 99516339658901)) (node (lf 123705863905425) (lf 114363102478478) (lf 3326247) (lf 123705863905425)) (node (lf 97318524510351) (lf 66526426882073) (lf 136352327729216) (lf 97318524510351))) (node (node (lf 112710479093899) (lf 101717107875993) (lf 136904835670185) (lf 112710479093899)) (node (lf 84122774184073) (lf 113812943986823) (lf 4722911483303528562744) (lf 84122774184073)) (node (lf 10846928735012546469894) (lf 132505178595473) (lf 123154966773776) (lf 10846928735012546469894)) (node (lf 132503030849709) (lf 136904298930377) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 113811198697611) (lf 34088887402522) (lf 131957301805228) (lf 113811198697611)) (node (lf 7969822190145161560200) (lf 14027399305) (lf 1941693) (lf 7969822190145161560200)) (node (lf 12416524455) (lf 118211795902611) (lf 113260167282716) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 123709890928797) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 11208351879) (lf 9002857885867424759956) (lf 123709890896033) (lf 11208351879)) (node (lf 7674638256168252833928) (lf 516143) (lf 132506990543024) (lf 7674638256168252833928)) (node (lf 53330676293661) (lf 14027432077) (lf 8658034753) (lf 53330676293661)) (node (lf 15906218155) (lf 4353854987594686316566) (lf 105565330604086) (lf 15906218155))) (node (node (lf 11476770955) (lf 35737953558553) (lf 127558852591782) (lf 11476770955)) (node (lf 1237015) (lf 106115221553312) (lf 8121147495) (lf 1237015)) (node (lf 1008894837687255184) (lf 62128917192783) (lf 3342661) (lf 1008894837687255184)) (node (lf 96768768688270) (lf 123709622509781) (lf 136353267253326) (lf 96768768688270))) (node (node (lf 774704907479523466) (lf 136902151184565) (lf 60480388087882) (lf 774704907479523466)) (node (lf 101715631349911) (lf 118211393151111) (lf 136905641107641) (lf 101715631349911)) (node (lf 100616656707719) (lf 132506252353737) (lf 1245208) (lf 100616656707719)) (node (lf 106114751783057) (lf 9150593986187843240136) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 927837190414786698) (lf 4362575925) (lf 7584210991) (lf 927837190414786698)) (node (lf 10470252682) (lf 1663051) (lf 16443482301) (lf 10470252682)) (node (lf 15637815465) (lf 14363025554) (lf 136349911810076) (lf 15637815465)) (node (lf 434227) (lf 14832803997) (lf 434227) (lf 434227)))) (node (node (node (lf 13356032135) (lf 4353710855362368028694) (lf 123709823778976) (lf 13356032135)) (node (lf 10403111059) (lf 4722659250934311747632) (lf 64878971469874) (lf 10403111059)) (node (lf 53330676293649) (lf 4058707078566841499718) (lf 3162371) (lf 53330676293649)) (node (lf 15906349229) (lf 118761685926086) (lf 126456051843126) (lf 15906349229))) (node (node (lf 13624270987) (lf 35737953443865) (lf 136905372803303) (lf 13624270987)) (node (lf 118207768879239) (lf 1745101) (lf 974935) (lf 118207768879239)) (node (lf 1417385) (lf 123709085573325) (lf 3219847) (lf 1417385)) (node (lf 26941189365777) (lf 136904298930391) (lf 126458870415456) (lf 26941189365777))) (node (node (lf 1171471) (lf 136902151184537) (lf 1941613) (lf 1171471)) (node (lf 119309428007063) (lf 1035941177416278150) (lf 136905573990584) (lf 119309428007063)) (node (lf 127005338427527) (lf 8855446076609906966728) (lf 117657945423896) (lf 127005338427527)) (node (lf 132504104607917) (lf 51683221192778) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 97316511015053) (lf 4094009373) (lf 7449927759) (lf 97316511015053)) (node (lf 121508719730837) (lf 614411) (lf 1056879) (lf 121508719730837)) (node (lf 8560118009301034123400) (lf 14295916693) (lf 1687630) (lf 8560118009301034123400)) (node (lf 12081062034) (lf 6510338127) (lf 12081062034) (lf 12081062034))))) (node (node (node (node (lf 1204359) (lf 12148170901) (lf 53332555735073) (lf 1204359)) (node (lf 114910844559501) (lf 12953559197) (lf 70926084186161) (lf 114910844559501)) (node (lf 8117414157133615890572) (lf 3984911095072614334476) (lf 974911) (lf 8117414157133615890572)) (node (lf 96218878664843) (lf 16443416725) (lf 2031736) (lf 96218878664843))) (node (node (lf 92919001391241) (lf 101167352135846) (lf 4353927054535982596166) (lf 92919001391241)) (node (lf 14161436819) (lf 106115557171361) (lf 8121131061) (lf 14161436819)) (node (lf 123705863938193) (lf 114363102478534) (lf 3326245) (lf 123705863938193)) (node (lf 4058562945784431820814) (lf 1777753) (lf 123158187999296) (lf 4058562945784431820814))) (node (node (lf 42334217707533) (lf 106115288719529) (lf 136905372803273) (lf 42334217707533)) (node (lf 963853893275631750) (lf 56630151012359) (lf 2039929) (lf 963853893275631750)) (node (lf 56628003282983) (lf 114912858284177) (lf 100065222246416) (lf 56628003282983)) (node (lf 62126769446929) (lf 136904298930389) (lf 136355548954736) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 9150449853405299277976) (lf 16175177901) (lf 96216999387271)) (node (lf 7969822190145161576596) (lf 13490512009) (lf 2007261) (lf 7969822190145161576596)) (node (lf 1035927981128999046) (lf 696403) (lf 1277980) (lf 1035927981128999046)) (node (lf 132504104607889) (lf 6510321693) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 11208302727) (lf 16443187381) (lf 4722803383716452892704) (lf 11208302727)) (node (lf 7674566190327676371080) (lf 4362592311) (lf 132506789224625) (lf 7674566190327676371080)) (node (lf 53328528777241) (lf 13758980237) (lf 576525630872207422) (lf 53328528777241)) (node (lf 11879686315) (lf 4353854988144777773126) (lf 123156980039726) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 1515577) (lf 128108608413863) (lf 900812294652502150)) (node (lf 117108525703317) (lf 106115490054320) (lf 16443416757) (lf 117108525703317)) (node (lf 123708011454617) (lf 114363102445710) (lf 3350935) (lf 123708011454617)) (node (lf 97318524477583) (lf 53332287332377) (lf 123159127523406) (lf 97318524477583))) (node (node (lf 95118293082253) (lf 136901614297257) (lf 1080992019110232232) (lf 95118293082253)) (node (lf 101715094462613) (lf 127008023060679) (lf 4722911483302723125304) (lf 101715094462613)) (node (lf 10847144912192706764806) (lf 132506252353741) (lf 131951059927056) (lf 10847144912192706764806)) (node (lf 106114751783081) (lf 123709622395033) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 113811198697607) (lf 34088887336986) (lf 925807) (lf 113811198697607)) (node (lf 1269787) (lf 15638143177) (lf 1810621) (lf 1269787)) (node (lf 15637749927) (lf 14363033811) (lf 123155772080156) (lf 15637749927)) (node (lf 8855301943827497320592) (lf 15101305037) (lf 8855301943827497320592) (lf 8855301943827497320592)))) (node (node (node (lf 13355835527) (lf 1499191) (lf 123709622460577) (lf 13355835527)) (node (lf 10134659219) (lf 4228309039) (lf 132506722107568) (lf 10134659219)) (node (lf 35736342700049) (lf 15906611405) (lf 8657969249) (lf 35736342700049)) (node (lf 12685025453) (lf 119311441748119) (lf 113261912113206) (lf 12685025453))) (node (node (lf 13624254603) (lf 66524816023607) (lf 15503769766) (lf 13624254603)) (node (lf 47832447000599) (lf 178126521466952) (lf 8121147479) (lf 47832447000599)) (node (lf 1008911880453062800) (lf 53331750412305) (lf 3178861) (lf 1008911880453062800)) (node (lf 96768768655502) (lf 136903762043093) (lf 123159664394326) (lf 96768768655502))) (node (node (lf 918820095555379338) (lf 136901614280857) (lf 60480388087850) (lf 918820095555379338)) (node (lf 119307817394327) (lf 127007486173319) (lf 136904835801273) (lf 119307817394327)) (node (lf 127005875314855) (lf 123709085524113) (lf 100065759117336) (lf 127005875314855)) (node (lf 132504104607919) (lf 8265118743802991411352) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 927837190414786694) (lf 4362575917) (lf 909415) (lf 927837190414786694)) (node (lf 10403070090) (lf 5302231115) (lf 15906611389) (lf 10403070090)) (node (lf 12416524425) (lf 14564368595) (lf 1425454) (lf 12416524425)) (node (lf 450611) (lf 14832738461) (lf 450611) (lf 450611)))) (node (node (node (lf 7305658333200028598407) (lf 4353710854812276670486) (lf 123709555343520) (lf 7305658333200028598407)) (node (lf 12013723795) (lf 4722659250934311747616) (lf 64878971338802) (lf 12013723795)) (node (lf 88521223381137) (lf 4058707078566841499662) (lf 3187075) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 972895731106496662) (lf 131953610063926) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 66524816023577) (lf 132506789404873) (lf 11476885643)) (node (lf 118209782161559) (lf 14228750536) (lf 974903) (lf 118209782161559)) (node (lf 1482921) (lf 132505178595533) (lf 83572547584016) (lf 1482921)) (node (lf 26941189333009) (lf 123709622509721) (lf 131956428636256) (lf 26941189333009))) (node (node (lf 43431850270727) (lf 136901614182553) (lf 7584194637) (lf 43431850270727)) (node (lf 119307280490633) (lf 1035945575462789254) (lf 1121530463204868280) (lf 119307280490633)) (node (lf 127005875298439) (lf 8265082710607389065360) (lf 123155503644696) (lf 127005875298439)) (node (lf 132503030833297) (lf 51683221192730) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 97317584773263) (lf 106115557138589) (lf 7449927727) (lf 97317584773263)) (node (lf 6936696433977169445004) (lf 113813212455051) (lf 1056863) (lf 6936696433977169445004)) (node (lf 1400875) (lf 14832836821) (lf 1753174) (lf 1400875)) (node (lf 1482805) (lf 778327) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1204363) (lf 16443154611) (lf 4722803383716721393744) (lf 1204363)) (node (lf 114909770817673) (lf 12685058205) (lf 132507057856721) (lf 114909770817673)) (node (lf 1318945) (lf 14027432139) (lf 909407) (lf 1318945)) (node (lf 11678351531) (lf 9003002018649834406036) (lf 100067235512366) (lf 11678351531))) (node (node (lf 110511187435657) (lf 101167352135830) (lf 4353927054535982596134) (lf 110511187435657)) (node (lf 29139004497941) (lf 106115557105825) (lf 16712114389) (lf 29139004497941)) (node (lf 123708011454621) (lf 936862535504150670) (lf 3162407) (lf 123708011454621)) (node (lf 4058562945234340462606) (lf 66526963769431) (lf 126456722931776) (lf 4058562945234340462606))) (node (node (lf 86321394720907) (lf 106115288719513) (lf 136905372803241) (lf 86321394720907)) (node (lf 963870385950048390) (lf 118211393167559) (lf 66528440164409) (lf 963870385950048390)) (node (lf 56628540203047) (lf 132506252353743) (lf 105562780467216) (lf 56628540203047)) (node (lf 106114751783085) (lf 123709622493337) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 113809185431687) (lf 3422904347) (lf 132507057627309) (lf 113809185431687)) (node (lf 7969822186296669536392) (lf 14564335817) (lf 2007229) (lf 7969822186296669536392)) (node (lf 3825541159) (lf 712787) (lf 100066027552796) (lf 3825541159)) (node (lf 7084346957107568115856) (lf 6241755165) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 13355786375) (lf 12685058197) (lf 123709890961617) (lf 13355786375)) (node (lf 7674638256168252850316) (lf 4362592303) (lf 132506990739664) (lf 7674638256168252850316)) (node (lf 35736342732817) (lf 14832771277) (lf 8658034801) (lf 35736342732817)) (node (lf 12684992683) (lf 4353854988144777773078) (lf 126455514972206) (lf 12684992683))) (node (node (lf 9597722763) (lf 35737953558581) (lf 15571148998) (lf 9597722763)) (node (lf 954848893111279762) (lf 106115490054304) (lf 136355885252788) (lf 954848893111279762)) (node (lf 123708011454609) (lf 113813011087502) (lf 3178821) (lf 123708011454609)) (node (lf 96218744414351) (lf 53332287234073) (lf 126457662455886) (lf 96218744414351))) (node (node (lf 112710479126669) (lf 136901614297241) (lf 1117020816129196200) (lf 112710479126669)) (node (lf 119307280507029) (lf 118210990497927) (lf 136905641238745) (lf 119307280507029)) (node (lf 100617059377319) (lf 123709085556881) (lf 136349106503696) (lf 100617059377319)) (node (lf 97318524493969) (lf 136904298930329) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 783705509597364358) (lf 34088216248346) (lf 7584211047) (lf 783705509597364358)) (node (lf 237595) (lf 15638012041) (lf 16443613405) (lf 237595)) (node (lf 12416589993) (lf 117661972979858) (lf 126454307012636) (lf 12416589993)) (node (lf 8855301943827497287824) (lf 123709890863261) (lf 8855301943827497287824) (lf 8855301943827497287824)))) (node (node (node (lf 11208417415) (lf 4353710855362368127014) (lf 123709823844560) (lf 11208417415)) (node (lf 10403094675) (lf 1581121) (lf 1085497268139327664) (lf 10403094675)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 8657969217) (lf 53328528744465)) (node (lf 11879686285) (lf 119311441649815) (lf 117659958689846) (lf 11879686285))) (node (node (lf 10403045515) (lf 66524279136281) (lf 1908841) (lf 10403045515)) (node (lf 118207768879251) (lf 1679561) (lf 8121147447) (lf 118207768879251)) (node (lf 1008911880453030032) (lf 62127843434513) (lf 3342701) (lf 1008911880453030032)) (node (lf 96218677297294) (lf 119311441764505) (lf 126458199326806) (lf 96218677297294))) (node (node (lf 918828891648401546) (lf 106115288604825) (lf 60480387891242) (lf 918828891648401546)) (node (lf 101715094462601) (lf 127008023044231) (lf 136905574121688) (lf 101715094462601)) (node (lf 100617059360903) (lf 132505178546321) (lf 105563317338136) (lf 100617059360903)) (node (lf 132503030849681) (lf 9150562459341049888920) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 927837190347636870) (lf 4362575901) (lf 909391) (lf 927837190347636870)) (node (lf 103914386186389) (lf 647243) (lf 134156258083004) (lf 103914386186389)) (node (lf 15637881001) (lf 14832804051) (lf 1490998) (lf 15637881001)) (node (lf 417811) (lf 1008927826794610844) (lf 417811) (lf 417811)))) (node (node (node (lf 84122371432583) (lf 101717107859607) (lf 1013430876934635680) (lf 84122371432583)) (node (lf 14161207443) (lf 4722659250934311682080) (lf 64877763379250) (lf 14161207443)) (node (lf 106113677893785) (lf 4058707078566841466894) (lf 3350935) (lf 106113677893785)) (node (lf 1433647) (lf 118761685926038) (lf 136351656640566) (lf 1433647))) (node (node (lf 13624369291) (lf 106115288719541) (lf 132506789404841) (lf 13624369291)) (node (lf 118209782145171) (lf 1630279) (lf 7986798679) (lf 118209782145171)) (node (lf 1482925) (lf 114912858316945) (lf 85771570872336) (lf 1482925)) (node (lf 35737416622097) (lf 136903762043081) (lf 136354475212896) (lf 35737416622097))) (node (node (lf 43433863553039) (lf 7084382990303170461848) (lf 62129722466349) (lf 43433863553039)) (node (lf 119309428072601) (lf 14027399367) (lf 136904768684216) (lf 119309428072601)) (node (lf 819750800968704134) (lf 8855378520966094717072) (lf 126454038577176) (lf 819750800968704134)) (node (lf 106114751733905) (lf 51683221127194) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 114909770817679) (lf 12953559221) (lf 7449731119) (lf 114909770817679)) (node (lf 8117288054694580748428) (lf 13691871370) (lf 1056831) (lf 8117288054694580748428)) (node (lf 368683) (lf 16443449557) (lf 1835104) (lf 368683)) (node (lf 4279914871868140961812) (lf 778319) (lf 4279914871868140961812) (lf 4279914871868140961812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171e2a581c30b19 0x17260e181c50b11 0x17242a181c10a8d 0x11bc23885ae8a87) (w 0x172e17382bc8b93 0x173619782df0655 0x163a2e7c4b30849 0x16422c7c5c108e6)) (q (w 0x163e2c7846f08fa 0x157a2e8c1bf0541 0x174e2e185bb0762 0x161a2eac3c10579) (w 0x15022c3c28f051a 0x89a2ebc5830672 0x50c21345d982d6 0x17760b684508bb7))) (q (q (w 0x172a2efc0110659 0xaf22f0c32d060e 0x6821a2c33f068a 0x70415045e3828e) (w 0xce408b840c8bcb 0x17a605d83a08bcf 0x17ae23684750b81 0x166a2f0c5e1065d)) (q (w 0x170a2f6c4b3096e 0x17b62f6859f0982 0x68a2f7c3f90afd 0x17ce2ba85f18302) (w 0xe822fac2fd0649 0x10a22fbc2df05ce 0x10e426644298872 0x17ee0ac84308bf3)))) (q (q (q (w 0x3822fec3470839 0xa2c14f45ff8496 0x180e14285788c03 0x1072302c1e10565) (w 0x14642bc460786a6 0xd0415e46098afe 0x106420e83ed07d2 0x183616883248c17)) (q (w 0xaf41f6833b0835 0x183e30583cd078e 0x18461f683e90579 0x15da2eac3b70ba9) (w 0x5640d8461383ea 0x3cc00380f08c2b 0x3ce19d82bc81e3 0x15e230bc3ff0af5))) (q (q (w 0x6140d946198516 0x18760e382b08c37 0x564115461f8506 0x188e23981a48c43) (w 0x502312c3c309b5 0x12d42c24627838e 0x12dc2c244b58afa 0x160c238857a8c53)) (q (w 0x4e428f85248c57 0x14960e686268a3f 0x1622313c463091d 0x12dc2df4589852a) (w 0x754156462d8b32 0x18c61a986108c5f 0x144c2c246338b06 0xd3420b46358af2))))) (q (q (q (q (w 0x111431bc611057a 0x18e626d84df094e 0x16e231dc36707b9 0x145c2d545b98a26) (w 0x14442c2463d8a1e 0x14542df463f8afe 0x14442d546418a1e 0x144c2df46438b4a)) (q (w 0x502321c6430a32 0x136c26f821102e6 0x76c1584645832a 0x1912324c2830c8f) (w 0x4b415782b3079e 0x3ec0584645848e 0x1ba07dc20f0706 0x192e19683250076))) (q (q (w 0x3ea326c2030449 0xa4c2ba40fb812a 0x56432685248c9f 0x19461fe857c8c9b) (w 0x6da329c46d0b05 0xb74020865582b2 0x195e035832d0656 0x19662c0847b0af5)) (q (w 0x6c232dc4770af5 0xd1c0e584930326 0x160421485828cbb 0x10a62c0858308de) (w 0x10a2102c2050161 0x170a214c5850966 0xe7a32fc5bb0a22 0x113a330c3b706d6)))) (q (q (q (w 0x198e249849105d2 0x6d2332c20703f5 0x1712333c14f039a 0x190632085bd0a22) (w 0x19a617382ed0929 0xcbc173830706c1 0x11e42c8466b865a 0x11e42c6466d88da)) (q (w 0x19c616a832c8cdf 0x19ce09d813f04c5 0x79a33ac1f504d5 0x5ac0b0467782de) (w 0xbc60bb82f082c3 0x87233cc4fd0bf1 0x146a10ec14703ea 0x4290867b8a72))) (q (q (w 0x146c000467d8272 0xb7c16e451b8a3a 0x19fe00c832c8a3b 0xcaa10dc2370435) (w 0x62228ec32f0a3a 0x6e41504681831a 0x8cc11a85628d07 0x1a161a182bc8467)) (q (w 0xa72343c2350541 0x7d410b468984ee 0x1a2e11a8578842f 0xe72346c37f095d) (w 0x862347c5d5016e 0x7542c1469183ea 0x63c0ca81b28d27 0x1a5e0b481b28d2b)))))) (q (q (q (q (q (w 0x11aa1b1c363093d 0x10f424746998916 0x1a761a384168d37 0x153234fc4370999) (w 0x150e2a18591037e 0x6822c8c5030cf1 0x8dc2d546798302 0xb1c1d982bc8b57)) (q (w 0xe82350c3a3073e 0xe82351c3b9058e 0xdd41bb84170642 0xc8635186a1057a) (w 0x58a350c20d09ed 0x10e426545d98bb2 0x1a8e1be82bc8997 0x113a352c2c70649))) (q (q (w 0x1a9e247849302e6 0x1aa61d983b90579 0xaf2355c2d30745 0x4ec13246ad8796) (w 0x1abe1bb82bc84cb 0x7b60f7813b03d9 0x11320f7c1f50939 0x1ac626b84db02ee)) (q (w 0xc92359c34101e5 0x176411546b5868e 0xacc10482b08bb3 0x433d852e8d6f) (w 0xa0407e4001856a 0xddc20c40498092 0xd4c15e452f873e 0x107418784188cf7)))) (q (q (q (w 0xadc15d83d70d73 0x140c27e84cc8d77 0xaba35ec439045a 0x135a35fc2b3032a) (w 0xb8416c444b8896 0x17a62ea85e88d83 0x1b0e26b817709b5 0x89a362c23f0a49)) (q (w 0x1b1629286c503f2 0x1b1e097834f0835 0x2364c4b10a19 0xd7a000c2f505f2) (w 0xae420b8419024a 0x145c28642f58576 0x1164133849e85f3 0x1b2e0f0849084cf))) (q (q (w 0xaba366c43b0929 0xf1c15e46cf823e 0xf1435646d1879a 0x19ee1a6867a8d5b) (w 0xaf2369c2f708b1 0x1b56334849108ce 0x6da36bc2d10745 0x4c32546978d2e)) (q (w 0x12cc28646d9865a 0x1b7605983908db7 0x58a36fc3e50811 0x14cc15a46e182d2) (w 0x1b8e21c85ce8a67 0x135a372c12d0c1d 0xb0c18d46e7890e 0xe6c00c839e8dd3))))) (q (q (q (q (w 0xcac00a83248dd7 0x1bbe09682ae8ddb 0x1bc637582db0735 0x1bb619286ed05b9) (w 0x58a379c3bb082d 0x1bd61128227002e 0x105a37bc2c30719 0x5ac26f46f98dce)) (q (w 0x10c237dc4430862 0xb6237ec44302aa 0x1bfe21784310036 0x103216ac2d50869) (w 0x177421a4701820e 0x10ec26b45dd885e 0x1c16009832c8e07 0x1132383c1190819))) (q (q (w 0x143c264470982da 0x1bc2385c4390966 0x1444203470d8776 0x1c4616184248e1f) (w 0x1072389c0ef07bd 0xab238ac41b06fa 0xb441cd471782ee 0x1c6e21d848e8e33)) (q (w 0x81238ec24909b5 0xa5c2a142058132 0x150e05b8660852f 0x19322f3c5150bcd) (w 0xfac17a464d8546 0x17ce32785f285eb 0xf72330c5190811 0x10a42c0471f87f2)))) (q (q (q (w 0x148629081388853 0xad209cc5230271 0x14e429342b58a62 0x4e629d81388a47) (w 0x14aa15ac53b0569 0xc4434c45278a5a 0x14b600186568a57 0x105a298c3fd0c75)) (q (w 0xbdc37445398612 0x11d4286453b88ea 0xf6e17b83da8caf 0x124a34cc611082d) (w 0x118c35346e9862a 0x1404f85d88e43 0x1c8e05a838e8bb3 0xc94392c03b05fd))) (q (q (w 0xa041584727865a 0x1cae04f836e8e53 0xfbc1a781250835 0x1a0e34184928e5b) (w 0x892397c4b70a19 0xb1418f473182d2 0x202ec47b00ba 0x9640a0400186d2)) (q (w 0x3bc1ee473384a6 0x1c4623a87108e6b 0xec00182dd0659 0x1bb439cc2ff0e6f) (w 0x1bde1b386f68e77 0xc6a39ec03b0011 0x7aa39fc47705ee 0x1d0615982af032a))))))) (q (q (q (q (q (q (w 0x17623a1c4b90a19 0x91c36745d9814a 0x1d1e08986608e8b 0x1d261f983f50579) (w 0xdc228fc51f0a6d 0x14de1d0839b013e 0xac23a5c43d085d 0xb8c29b474d83ca)) (q (w 0xb8c16f848e8e9f 0x124c17484908ea3 0x1d5605e83a08ea7 0x2323abc27d0281) (w 0x940bd430d861a 0x10d4171843082f7 0x1d6e199840c8eb3 0x106a3aec2d70741))) (q (q (w 0x3ec075475f8cf6 0x106207dc2af01d2 0x14da3b0c75f0766 0x14da3b1c2b905be) (w 0x2c23b2c2b9059a 0x1d9e07480eb012a 0xab23b4c2f70639 0x6c0af476b8492)) (q (w 0x7ea3b6c431085e 0x1dbe11582290402 0xaf23b8c4450579 0x10ba3b9c3bf076a) (w 0x3043ae47758882 0x10bc17086fe8eef 0xf441e482bc8ef3 0xdf418785ca8793)))) (q (q (q (w 0x172e12d84de87a3 0x137c1d0842d0451 0x1df6127877b817a 0x1dfe254824309b1) (w 0x3a23c0c24d09bd 0xa240a04783804a 0xd940004785850e 0xd9625c86f68003)) (q (w 0x125a330c1190cc1 0x13404546f783ba 0x1e260b9844c8f0f 0xe323c5c2d1085d) (w 0xb84376478d86ce 0x1084212478f864a 0xb4c2ef83a08f23 0xae425386b08bbf))) (q (q (w 0x1e5625382bc8f27 0x1c8a3cbc1dd0925 0x1cf419647238752 0x1e66168860d0bbe) (w 0xb443cc809f0741 0xb1c29b47998e32 0x9fc0a0479b8572 0xcaa3cfc2830f3b)) (q (w 0x4c0af47a185e6 0x1e9609182ae8f47 0x1a8a3d3c249055d 0xb8c19246a38612) (w 0x1eae05f839e8f53 0x1a92342c33d0d09 0x5bc24a46a58686 0x1834392832c8f5b))))) (q (q (q (q (w 0xaec1e9472585a2 0xbb41e947af856e 0x1abe18486ae8f63 0x1e2a3d9c1f1093d) (w 0x57416a47b58876 0x1ede1ba837085ab 0xb441d0809f0e31 0x28c04d86d68f73)) (q (w 0x1b5e10f84da8137 0x1eee21782ed0bb9 0x57a3bac2c90ee9 0xaec23547bd82d2) (w 0x1f061b3838e8f7f 0x8923e1c2e10e4d 0xadc3e147c583e2 0x1f2627784d68f8f))) (q (q (w 0x13da3e5c79f055d 0x122415647cd899e 0x1194275873309b2 0x12a426d47cf89c6) (w 0x1f4e07785308fa3 0x107420d83cb0c21 0xaf418a848e8fab 0x1f6605982188faf)) (q (w 0x123a3edc33b0d59 0x84426c47dd899e 0x1f860be84548fbf 0x1f8e00b809f0011) (w 0xe823f2c2d30741 0x8f42cf47e7877a 0x1fae1f2840a8fd3 0xb4c1d083750bc1)))) (q (q (q (w 0x70414f47ed8d56 0xfbc1f582bc853f 0x1fc61f287468fdf 0x1ef600981ad0f79) (w 0xcba3f9c0650369 0x5940db47f580d6 0x10ec31346978d2e 0x6d434081b68c4f)) (q (w 0x1fde0c481b08d03 0x1caa3fcc1930311 0xc1c17f472b86ea 0x1ff61a4841a8ff7) (w 0x1ffe0ef82570565 0x200613e8251055d 0xaba394c1d90e51 0x1a40da480384fa))) (q (q (w 0x40c04b8104900b 0x201e0b68164812f 0x1f02404c1950925 0xbdc1ef47c18976) (w 0x94412b81409017 0x203e1bc84ae901b 0x1152408c1110ac9 0x19c19344558302)) (q (w 0x50c214432785a6 0x1f8c1d04813836e 0x72c33147e38736 0x27400448158276) (w 0x1fee3fd832c902f 0x57a40cc1590451 0x57e217843502da 0xb4c35583750741)))))) (q (q (q (q (q (w 0x207617984589037 0x178a40fc2d10869 0xb440af48218302 0x5240a2867c82bf) (w 0x5261878360828b 0xd8617682e30741 0x1b0c10482a504bd 0x604134467d89b6)) (q (w 0x4c00a84349047 0x209e0e081a2904b 0x68413481430f89 0x1f1621d843084d3) (w 0x20a620e83eb0d65 0x184210dc0b50435 0xc2417f42c98592 0x20b617082dc9057))) (q (q (w 0x123a417c4210935 0x17c2a04831888a 0x164a41ac57b1067 0x1d6a2c3c5870b12) (w 0xa542bb45898a2a 0x20de0b784d88eb7 0x137617382e909b9 0xf7a41cc2910aed)) (q (w 0x1c7a41dc2f70a16 0x91c41c471f86ce 0x20fe3ad8574907b 0x1862265c4cb0b01) (w 0x1084369483d907a 0x210e3ac82d89083 0x21160b7816b0361 0x2052011c02301c5)))) (q (q (q (w 0xce42d8484788ca 0x142418f4849866a 0x113a425c2c30a16 0x19ec24a436186c2) (w 0x106c1898104889f 0x55c115484d87de 0x2146210859a909f 0xaca429c5e70a81)) (q (w 0x1bac061485584b2 0x56c0da4857873e 0x1840044859904a 0xd5415e485b80ca) (w 0x5c0da485d869e 0x89442fc8170022 0xbb438448618452 0xd72431c4d909b6))) (q (q (w 0xe40c448658576 0x5ac09d8845036a 0x78c0a0486782de 0x9c071486983ba) (w 0x21b621d849090d7 0x1eca3b4c3ff0ed1 0x17bc33047b386ce 0x19842bc486f8806)) (q (w 0x5bc24b46618aa6 0xf2c22584df09de 0x111c24086110c66 0x96412e86608797) (w 0xf2c2bf85ef07c6 0x1464206425d874a 0x112e33d84168797 0x15dc2c081f5105d))))) (q (q (q (q (w 0x137c0b5824d0862 0x15da319c4a1088e 0x18cc25e84df049a 0x1a42319c6c3088e) (w 0x12a426b4661816a 0x184437c84f68d23 0x7d41b183868df3 0x13dc2318421057a)) (q (w 0x1a242b243638982 0x146408c83630e92 0x154c2bb86f90afe 0x95412185790c32) (w 0x8b4104820b04a6 0x111425487030b02 0x20be1b3873486c7 0x12a4348836309b5))) (q (q (w 0x20721b1c6330282 0x20c2ba83170302 0x1d7c249813103ae 0x1084143827f08ea) (w 0x18441a6846309ee 0x20e35683cf078a 0x1594319c7f10af1 0x1a4627b828704fe)) (q (w 0x13ac21087b30425 0xaf42be8381097e 0xe9434884630ee6 0x20c2bf85ef09aa) (w 0x10ec2c084cf088a 0x186413f862e8d23 0x1c442bd47b38c9e 0x4cc1e1857d0f1e)))) (q (q (q (w 0x1d1c2bc81e5055e 0xe9424984210972 0x15942bf85ef0b02 0x1c4413f86328e23) (w 0x159415e84630612 0xf8c3a483d106fa 0x20c2f7857f0d22 0x133c26a81410b02)) (q (w 0x10dc22384450876 0x1362041c363074a 0x21bc2bf46338412 0xf8c1d284630d5a) (w 0x9542a982530af2 0xf4424784a909b2 0x97427284d88d23 0x20c1b186910282))) (q (q (w 0x1254271883684bb 0x20d40d14691891e 0x15fc08d83ca8e23 0x129c342867b0c2e) (w 0x5bc2a0857909b2 0xcc41d2886903c2 0x146438343cb8d22 0x129c26c82590af2)) (q (w 0xaf42a985ef0afe 0x124423183c90d5a 0xb9c19883a50796 0x20c1b181410d22) (w 0x12a431984f68797 0x12ec1b387228c67 0x15fc2f7877f0aee 0xf24356857d0aa6)))))))) (q (q (q (q (q (q (q (w 0xf2c31984630ee6 0x9761b1808304ba 0xd8e41c823f0f65 0x1aca1e5c3570579) (w 0x1416d469186f2 0x1142383c3710a6e 0x13540bb872385da 0x1d1e221843082ef)) (q (w 0xcaa40ec03f01e9 0x205a41bc34900d2 0x6d4114822500ca 0xb74184872690d3) (w 0xa2427b486f8dda 0x92411248718e92 0x21d641e80e490e7 0x50243bc2e908a1))) (q (q (w 0xac411f88798506 0x9fc157487b8566 0x21fe0a0887d847e 0x137a43dc87b038e) (w 0x21ec41c48818492 0x220e12282b290f7 0x186441c887b039a 0x113424681b290f7)) (q (w 0xf9439a488585d2 0x221e10382248e6b 0x1bac444c0bf0011 0xa0c156488b873e) (w 0x6c2447c1c7111b 0x199c43480398072 0xa0c0998141029e 0xab2301c2a70c06)))) (q (q (q (w 0x92425486030a4a 0x15fc1d885850e3a 0x18ba301c553074a 0x7ea041c0830506) (w 0x21a61148225013a 0x53c448c88f0281 0x1c74254889390d2 0x186441c83a5112b)) (q (w 0x22660a78140912f 0x564214489b90d2 0x14dc11282bf0286 0x226c3d984ad040e) (w 0x11ac27b44ad911e 0x226e15d83e908d7 0x227620b852b09ed 0x10e42e7c4210b9d))) (q (q (w 0x227430882cd0b02 0x160c44d8537057e 0x224c3d9827f055a 0x1614284888f095a) (w 0x225c2c283ab0afa 0x20e43018553074a 0xb3630c887b0516 0x6c432e818500e1)) (q (w 0x211c3bb8159036a 0x222c40784f6895b 0xb6a32ec1850326 0x4c10f83a10646) (w 0x1d8c32e81b30362 0x20ec2bd42db882e 0xb6c1f186110f36 0x114421842db81de))))) (q (q (q (q (w 0x50416d81590eca 0x5041d5857d095a 0xa9411f82450b0a 0x159416682490552) (w 0x154c301812f024e 0xa2c1d2887b0c32 0x1e72166c64f1072 0xabc15981cd038e)) (q (w 0x161216dc83d025a 0x15f417783a71102 0x3ac05c80bd0056 0x74c0a0820f10ea) (w 0xabc15981cd038e 0xe9416d857f107a 0xe9c1d0857c841f 0xbbc17288810b0a))) (q (q (w 0x3441d282db0afe 0xa2c2bc864f041e 0xaa256c2cd1072 0x12b4114814f02ae) (w 0x83c094883d01a2 0xb3414585790c9e 0xe7c2be40d19072 0xe1438e8585074e)) (q (w 0x89c073820506f6 0x22542c244ad874a 0x12b405e857d074e 0x15fc107811f01a2) (w 0xb3441e83a505b6 0x193c14585791072 0x83e140875681a3 0x181a01cc0390369)))) (q (q (q (w 0x502145c2b70da2 0x20d2166c1e103b6 0x502256c34706b2 0x96c377460384a6) (w 0x1424282842a8cbb 0x1d5e172802a8857 0x1dde2a0811b0afd 0x1ece20d83b30d65)) (q (w 0x17c2407c6a90839 0x664295483b88f2 0x1cae1ca872a8a57 0x20023bbc7770af1) (w 0x4a43ff4801823e 0x20f61a188308fff 0x213a3e0c3fd0f81 0xffc29d484f8182))) (q (q (w 0x1d8e17387628a77 0x1e321b2c3ff06c9 0xb9c3e3478d8976 0xfee1fd85888f8f) (w 0xf822c4c28f104d 0x10041c643e187fa 0x209e288840c871b 0x1a0a2f2c28f0bc9)) (q (w 0xa4c13446838a26 0x1cc001807484d3 0x1d61fe878c80e7 0x1fc21fec47908a9) (w 0x11cc2c4445587f2 0x1e3623b86d28b13 0x179232bc4b90cad 0x12ec28645e58a2e)))))) (q (q (q (q (q (w 0x21d60ab876e8fe3 0x201a371c46f0dc5 0xab243dc01b085a 0x504445c23f04fe) (w 0x6c401c87f8912b 0x225e11f82ac8ff3 0x91444fc23f0281 0xd8c44c87f89143)) (q (w 0x20e4327849308ca 0x228e30c83311133 0x64c34a876b0cc5 0x6d40ac86670366) (w 0x7ec00281628d2b 0x229e10188a590d2 0x1a5402d88a31095 0x20e430c864f1142))) (q (q (w 0xac403f84929097 0xe40c7819300e2 0x1604454c1590362 0x228434a857b1096) (w 0x212e41c86190c9e 0x124c455c3230869 0x22b60ac81b10326 0x1a542be884b108e)) (q (w 0x20e430c864f1142 0xe8c1ba87e29097 0x12543fc83230d0a 0x1ac456866306c2) (w 0x193c42388a086eb 0xdd445488390c32 0x228434a82451096 0xdd641c86190c9e)))) (q (q (q (w 0x6c40c9869f0921 0x13fc1ba81570d2b 0x8b42c280d10a0a 0x20e430c864f1142) (w 0xdd410f869486eb 0x141427f822d1142 0x193c30c883901a2 0x185440a43758b0a)) (q (w 0x198a30ac19b031e 0x8a234ac159029e 0xe4430469f8022 0x20e432783751097) (w 0x53c1b1814090c3 0xdd4156861510c2 0xd8e32786191072 0x18621bac40d0afd))) (q (q (w 0x20c26f46159132 0x18541ba8249082a 0xd8c12482b3020e 0x13fc45186190c9e) (w 0x20e41c80d10a16 0x137411281590e11 0xd8e108820309b2 0x14721bac15910c5)) (q (w 0x84443c44dd8082 0x193c4258375029e 0x20c30c82490ed6 0xdd411446159072) (w 0x10c43ac845090c3 0x8a443cc24508a3 0x20e430c86150106 0x205c43c82249133))))) (q (q (q (q (w 0x6d401c88990022 0x186430a80831072 0x16142fc858090f3 0x34428284ff0b06) (w 0x212c11686150106 0x15022fcc83910f2 0xcdc43cc57f025e 0x1e7415648998666)) (q (w 0x179c2a9479d911e 0x20e40a7879c8bcf 0x133411686190bf2 0x160c2c285810872) (w 0x141427f85f902b2 0x1854041883901a2 0x5a443440838c9e 0x185621d84d88bf3))) (q (q (w 0x1502111c1f90445 0x20c19c861903a6 0xcdc2d6479d8c9e 0xd9c1f048a38a96) (w 0x1b4035800887c3 0x4b406286711153 0x89411482af03f2 0x50411f81590c9a)) (q (w 0x19fa326c1cd038e 0x1394109467180da 0x31415381f9012a 0xb8416d841d082e) (w 0x71c0a0823f05ba 0x20e4041864f039a 0x205c11242db8c32 0xb6c19681ad00d6)))) (q (q (q (w 0x71c0a0823f0ce2 0x193c30c864d039a 0x10aa16dc8390106 0x6b419682bf0842) (w 0x160416d82290286 0x8fc19883890c9a 0x20e40e681c70282 0x74c2a083370af6)) (q (w 0x15fc32780830c32 0xbf419042db8f3a 0x6b40ab80090656 0x50411f82290d8a) (w 0x105a16ec1cd038e 0xb1c1cb82bd07d2 0x24196832b05fa 0xb7405f86711152))) (q (q (w 0xcdc2bd82db0afa 0x18642bf81d30a82 0x20c41c83310f3a 0x10440942db8c9e) (w 0xe5c004844d1102 0x20e405f82c705a2 0x20c30c81cd0902 0x15f216ec2bf0c9e)) (q (w 0xcac15f82dd0722 0x3442858505065a 0xb7632786710166 0x22a4190c1f90449) (w 0x50411f82dd035a 0x20c32781cd038e 0x10a216ec6191072 0x89c0a1820710c6))))))) (q (q (q (q (q (q (w 0x8fc40c84810452 0x20c0e681c70282 0xcde41c864f0c32 0x10a616e832d057e) (w 0x10a40d682231151 0x71c0a0823f05ba 0x20e4041864f039a 0x83c15742238c32)) (q (w 0xf94083856505bb 0x142c27f8407081a 0x71c0a0823f01a2 0x20e4041864f039a) (w 0x1c0415744078c32 0x142c05e85e68853 0x193c0e9854101a2 0x10ae41c86190106))) (q (q (w 0x193a203c2db080d 0x16122f3c8390bf6 0x179c2c084390efe 0x193c0e681c70282) (w 0x10dc30c88390106 0xcde36e83368bcf 0x193628485050f21 0x1141f3845f0609)) (q (w 0x127c09c82b50002 0x49c0f885290aca 0x59c15782250296 0x128c213827f0286) (w 0x133432682c10842 0xa4c28285850e16 0x8fc0fe829101a2 0x20e40e681c70282)))) (q (q (q (w 0x179c02e84070afe 0x150428584ff0a12 0x193c041861903a6 0x616d82230af6) (w 0x1c7422684ab0e9d 0xcda022c3bb1102 0x4022857d0586 0x34428585050846)) (q (w 0x71c0a084811072 0x15fc3278619039a 0x20c111857b080e 0x1163e0857c8003) (w 0x1144059871d0776 0x56440c8225040e 0x101c2bf80010b02 0x50411f848101a2))) (q (q (w 0x20c32781cd038e 0x1142000c6191072 0x120441c805d82b2 0x1864041864f039a) (w 0x1054209889c8273 0x1324250827f055e 0x13fc09c85810872 0x50411f80d10a0a)) (q (w 0x20c32781cd038e 0x161400086191072 0x142c27f84288273 0x50411f82db01a2) (w 0x15fc41c81cd038e 0x34632780830c32 0x4e609c84070afd 0x3542bf842b07a9))))) (q (q (q (q (w 0x12ac440841505ce 0x5640d48375110a 0xabc1138225035a 0x120409c800106c6) (w 0x7340e38141047e 0x186441c80830c9e 0x1c7420a80d08297 0xd8c157814b040e)) (q (w 0x50411f84810272 0x20c32781cd038e 0x600086191072 0x16d2068c8430869) (w 0x1a4c30c41398f82 0x6041864f0002 0xe7a041c32300e1 0x44038414b86f2))) (q (q (w 0x4ca0d4c1b50072 0x89a0fec34b068e 0x11942494223817a 0x8e405381fe8523) (w 0x7fe1f786a8814f 0x127a11cc0190189 0x73415642b58842 0xba43d442c184b2)) (q (w 0xe5c06242db889a 0xcde4278888860b 0x137a1b1c0130d3d 0x3121f3c2e905ce) (w 0x6da203c3bb079e 0x2f42a9442982ae 0x70e0e185408857 0x89222fc0bf044d)))) (q (q (q (w 0x9ec0a244a382b2 0xab40ed825c828b 0x12ae000883a84f7 0x1db2264c42107f9) (w 0x441145098876 0x1e7c13d452983ea 0x136427886ca8bcf 0x9ee2f3827b088e)) (q (w 0x115e0c0847908ad 0x13542f3c6110831 0xa8c1528491088a 0x135437c464d84f6) (w 0x123a338c4d1088a 0x1a4e26b84f7081e 0x139424882a90831 0x1934338869309a6))) (q (q (w 0xaa420f464d84f6 0x129c277867b089e 0x193423186ad09ae 0xa9420f44ef84f6) (w 0x111424386f90c22 0x118c35684ef09a2 0x502277c27b0c9a 0x51c10b464d88ca)) (q (w 0x9ea338c2950982 0x1fc09946938e66 0x140b28871036a 0x240b280388d3f) (w 0x1bac29885b68d8b 0xfdc07783770d8a 0x14c643883e30ade 0x15f236ec0010cc1)))))) (q (q (q (q (q (w 0x165a330c0010cc2 0x17bc3308567105e 0x1544417855a8cc3 0x1bac25c85ef0cc2) (w 0x1b1443882bd06ee 0xc3c1f187530a62 0x15d4158869f0926 0x134421d84d509ee)) (q (w 0x8b424887530926 0x9ec12c825b0492 0x1a4c14181db09de 0x134424845318f9e) (w 0x156e25e86dc8aa3 0x157a330c6710b6d 0x156e330855b0ce2 0x166c2cb853b0b29))) (q (q (w 0xfdc1bb86f10ab6 0xc3c19881230696 0x7d425e821887ef 0x21c41fb81328a77) (w 0x124c158843b09aa 0x8b427284910ea6 0x13bc13d825b0492 0x1f3c349828303b6)) (q (w 0x154427b43f78a62 0x1a4c0ed828307ee 0x5021fbc27b0f9e 0x124427b81db041a) (w 0x19c42e144ef8d96 0x8fc3b685318b3e 0x10222a8c22d0282 0x17bc2dd85d30cbe)))) (q (q (q (w 0x9440a0455b8992 0x15d43b6855b0b2f 0x13242b7455b913e 0x16ea330c3e50cbf) (w 0x1db433086938992 0x19862ba8141047e 0x15b408485970ab9 0x43429e469f8a96)) (q (w 0x8fc3b6865f0222 0x156c34f814104a2 0x15a29ec5750cc2 0x15e08281010062) (w 0x14f402b820b0281 0x7940ea852b0836 0x14f622d816f0552 0x209c2e9c4c90ba5))) (q (q (w 0x50411f876d0d26 0x156c2a88661023e 0x156e2f78575020e 0x1a4c2e988270a61) (w 0x95c122816b0862 0x41c11685750ab6 0x12f410b45318bde 0x174e2cf855b8002)) (q (w 0x174a10bc001042d 0x17bc083822d104e 0x198625882168cbf 0x197c2e983b10aaa) (w 0x6ca2e9c143045a 0x197e00180130312 0x174c2df86610b31 0x1fe40a0814304a2))))) (q (q (q (q (w 0x8b429888a110ce 0x3bc2b2453188b6 0x1cfc2ad85948ba7 0x10bc0a182bf0c2e) (w 0x592330c22d0862 0x5860b581610cbe 0x1fe42ba84c90b01 0xcc422d866102c2)) (q (w 0xcc429888a1068e 0x118c29e84950562 0x5861fb84ef08ca 0xa8c277c4eb0921) (w 0x14f61d8870e8a63 0x12440ed86cb113d 0x197e298816109d2 0x15542af8147042d))) (q (q (w 0x17bc2ba85510a7a 0x85e2f6822d0806 0x1d6c2cc88210b75 0x85c318858d08f2) (w 0x197c3b6814104a2 0x6e40ea81db0662 0x13a43658491091e 0xfdc298816107c6)) (q (w 0x58427782ac82c3 0x6042f18580842f 0x6e40ea857508f2 0x15d43ad8577042e) (w 0x85c0ea81e10eda 0x6042e9826e8a63 0x49c10b81d50aea 0x1bd40f888a7055e)))) (q (q (q (w 0x58410b81e103aa 0x7c60a1867882c3 0x6e40ea85750862 0x15d423c8161042e) (w 0x15fc000821703aa 0x428641618a62 0x11e420185ef0a63 0x15d42c285110962)) (q (w 0xfdc10b81d502c2 0x85e000826a82c3 0x7ba135c4a90c85 0x144c2e241ef86ce) (w 0x5c40f4453d8a2e 0xac20f4c08f011a 0x764158455183a6 0xb0c23d831e8b1b))) (q (q (w 0x99609f82648b8b 0x53232fc0b90451 0x2e0d081a30016 0x1e820a6c5210a46) (w 0x1ac0d9452180b6 0x198641280d08a47 0x1a02349c1690ed9 0xf3c26d406d80da)) (q (w 0x1b160a887468d3f 0x124a36ec0010539 0x72c0a046f986b2 0x1c2e1a4841c8e03) (w 0x201a387c33b0da1 0x145c15047478026 0x1d6e35984168e9f 0x1e463af83c50831))))))))) (q (q (q (q (q (q (q (q (w 0x217233ac0010ce9 0x1e7620c841b078e 0x5262e681490655 0x13da2e6c2510ddd) (w 0x115a295c41b0a56 0xc5415e46ef85ee 0xaba18ac4930cd2 0x1ab420e47a184a6)) (q (w 0xfae1f583ef0d66 0x106c20e83ef0d59 0x1f0625386848f53 0xc523e7c12f0ff9) (w 0x9c433a431586fa 0x204e28c8530900f 0x2086121824d0281 0x124c24a84670ee1))) (q (q (w 0xf2e1a883ca88cf 0xe442f446788ce 0x1dc60ac8819044a 0x195a411c0010e85) (w 0xe43fb46578002 0x113417684da8fef 0x1182417c77f0952 0x824112451f8a3e)) (q (w 0x112415e48398406 0x210e0a788689077 0x213e0d2814310d1 0x1e7242fc6ad0831) (w 0x134082479d8256 0x5043cf858c913b 0xacc0ef879e913f 0x8d42b348a1855e)))) (q (q (q (w 0x212e0ab884a914f 0x21b2456c4790fe1 0xaa457c19b032a 0xccc2a6402b85de) (w 0xf52177c8490a92 0x136c26c837d05da 0x111c0f184948a9b 0xfec2ce48498696)) (q (w 0x1fa42aa43fb8b2a 0x16ac2ab47e98466 0x2d42a942338466 0x22c623b85588b57) (w 0x956254825509b5 0x1d236fc6df0ac9 0x11cc2d848b3857e 0x112424a48b588fe))) (q (q (w 0x168402f8546916f 0x146e28d85349173 0x14d62da85190b45 0x137a45dc15510d1) (w 0x59c0d048bd8876 0xc00280f482cf 0x22fe02780fe8343 0x2072460c4a709b5)) (q (w 0x38240ec317012e 0x5b443448c38156 0x231e21f8494918b 0x9a23c1c24b0f05) (w 0x207408142698302 0x44c08d853e903b 0x51e0a385809193 0x16da453c8a70ae5))))) (q (q (q (q (w 0x16022dbc4b90976 0xad2465c5850966 0xad61b381f50976 0x15a2466c4f9093d) (w 0x6340a048cf87ca 0x234e25e857691a3 0x235625e84b90b35 0x127a0d2c8350349)) (q (w 0x160a1ecc45907b2 0x4fc0f541c38386 0x20442a048d7827a 0x23661f285649023) (w 0x154a46dc1db0559 0x4342b248dd8232 0x90c3e8410d8aa6 0x23860ec814091bf))) (q (q (w 0x238e0ef812310a9 0x150408bc1170aa5 0x239e122860491cb 0xaaa474c83910d1) (w 0x1d32475c12303b2 0xa143d248ed8246 0x10e18480428f4b 0x10d2475c28111d5)) (q (w 0x124a10fc21f0732 0x23be392860d0616 0x1772394c1230e51 0x1eee16887bb0eca) (w 0x143245dc13d1175 0x91445d48f19196 0x23d625c85c091e7 0x14da47bc42d0a6d)))) (q (q (q (w 0x23e6168871906f2 0x236a47dc2d10741 0x5a415648db8506 0x1782112c2250dea) (w 0x9fc23548fd85a2 0x140fd446b827e 0x21a40b681630dea 0x23fe44084db0952)) (q (w 0x52e346814b095d 0x48c3d388e3041d 0x45e08681170a82 0x70c091c8350be5) (w 0x24062c18473033e 0x1b7a429c8530b05 0x9ec08b88530f4a 0x21a236fc2490192))) (q (q (w 0x15f425484a711ee 0xe941d4888109b6 0x236236fc2490dbe 0x102419c85410f4a) (w 0x1b7c47f83a5081a 0x92413d81170b06 0x1b2208bc0c9033e 0x9ee2c2829308f2)) (q (w 0xe5c3604117822e 0x6640f546c18032 0x235c108876a8d93 0x3941bd82048dbf) (w 0x81605e8223073e 0x1432111c01b02c5 0x229437a48538526 0x1dee1e1877a914b)))))) (q (q (q (q (q (w 0x1d1408bc1170aa5 0xf0c47f4745850a 0x23de12388cb0b6e 0x15f41f285d30c75) (w 0x159408b82470ef6 0x18342be463b8e8a 0x202c17983670af6 0x174c38983dd091a)) (q (w 0x58413f82ad07ca 0x45c12388db0282 0x15f2405c7450aca 0x209c1d283a7040a) (w 0x15ec48083330252 0x1482102c583048e 0x1fac38981a70662 0x814228814307ca))) (q (q (w 0x18ec2c288bb1016 0x91c14984790302 0x8163a28565022e 0xda421382790289) (w 0xf7417d843704da 0xa4c0b083e50ba6 0x11640c0847d0aca 0x11f447b84210302)) (q (w 0x45c3a282050b02 0x4a44504145833e 0x16042c7874284db 0x9b44088205028a) (w 0x67c3a28117048e 0xdec07341178526 0x81625d857c828b 0x22c04782eb0059)))) (q (q (q (w 0x91e1408646805b 0x9b62a7805f0b65 0x9ba17dc1df11c1 0x10042e2426f8002) (w 0xffe1ff873e87bb 0x17421fcc3f90e69 0x12dc10d4401851e 0x109e23f81a28437)) (q (w 0x14ea146c28d0d0d 0x130c0f744518002 0xa36289828c8987 0x2192233c1dd08cd) (w 0x64c0a045218572 0x9fc46b88968327 0x153e0ef88828a77 0xd8409e82451189))) (q (q (w 0x11e4429436182c2 0x17122e8c4b50b8b 0x171608b85b50976 0x50c31dc1c30cf1) (w 0x14ec149824910d2 0x171409785d107ee 0x67c1fb866d033e 0x1c541eb42938ba2)) (q (w 0x1b4420e45c5883a 0xf1e1e3875e8ba3 0x1a3429546478832 0x12d442946878832) (w 0x502389c19f0cda 0x21f438ac8e70c92 0x21f438a87128e6b 0x5a40a047138526))))) (q (q (q (q (w 0x1e9c159828310d2 0xa4c43e87130492 0x10743e185c48527 0x11ec2d845c58d76) (w 0x15fa23dc5c90b82 0x1adc0a045c99022 0x1876140861c8d77 0x210a389c16d0fed)) (q (w 0x70c2554715827a 0x2174354852e8387 0x8fc401452f869e 0x207c1a386d88e7f) (w 0x91438a46d985a2 0x1d0e41280708e2b 0x161237ac7310de9 0x4242a044cb8996))) (q (q (w 0xaca084c5530aca 0x44784731839a 0x173a3afc5eb0e8b 0x11a427b45cf857e) (w 0x85e2e982168f87 0x200e2ba81170afd 0x58432584370b9d 0x29a2e7c12f068e)) (q (w 0x147c25281f304f2 0x6041fe84590606 0x150421081bb037a 0x20d42f985650aa6) (w 0x49c2ba84810b9e 0x16042c2812f025a 0xa4c23c83610182 0x1cd4401875f0aea)))) (q (q (q (w 0x1c540a040a78ebe 0x29c0ea88471116 0x17c25540a78ebe 0x6f648085748377) (w 0x200c09780a70f76 0xac20f9c5750526 0x9e61f882850d0e 0x6f4181c2830b19)) (q (w 0x21f447987bb0282 0x29c0f985750526 0x6f438a805c837b 0x9ec2ba405d814e) (w 0x5403f8082837b 0xe40da86490522 0x5644458141086a 0x17447981bd03aa))) (q (q (w 0xafc371405d814e 0x6cc0c8802c80ff 0x20e46e8578805b 0x29e11580a50edd) (w 0x15ba0c8c33307fd 0x131c2f241bd88aa 0x940a041f38a1a 0x103424182a084f7)) (q (w 0x44c2b242938a1a 0x11d42c043618af2 0x1156120814087fb 0x1a9a241c7210579) (w 0x1c9c19282b70616 0x131e1fe8744894b 0x15be15d833d0905 0x23242b481110a8d))))))) (q (q (q (q (q (q (w 0x151e11e84008223 0x1aaa036c15700d9 0x55e002881b06e2 0x163632880c10c2e) (w 0x5022e7c03b0659 0x15d230dc5250c36 0x1a642f741c38386 0x1a661dc879a8d0f)) (q (w 0x17bc3c986b30d0d 0x29435e82268d4f 0xecc1d2872b06e2 0x22241d140a58bde) (w 0x185c328858d0bea 0x185c35486b300fe 0x108405285ef0766 0x21a2052c6510b02))) (q (q (w 0x108428185070bb6 0x141c22946ab8b02 0x11ac15286aa8a0f 0x6e40d98296854b) (w 0xa942bc823d0542 0x104283845b09ee 0x142c27e82f30076 0x41c19d83490872)) (q (w 0xde42c084210832 0x185c20b86b30736 0x163405f80090bde 0x2941d080bd0aa6) (w 0x70a14bc6510b06 0xa5c3fa832f00b6 0x19441d080bf0012 0x163430b84170692)))) (q (q (q (w 0x1fc2f78583014a 0x18442c185810842 0x17bc32886170d32 0x16141dd86a6814b) (w 0x194430b8699014a 0xee424140a58bde 0x2fe1a383bb0766 0xd1c05f879b0d0d)) (q (w 0x185c32880a50bde 0xb443f1881e814b 0x23bc03e86d88387 0x17743b0881f02b2) (w 0x70c1dd83b90d46 0x1834168832d0076 0x185c32880a50bde 0x17bc1a386168387))) (q (q (w 0x87c26d42978386 0x23e410fc7190f76 0x29416886a90742 0x70c30b833b052e) (w 0x15e2052c6510bde 0x1ef424941c3825a 0x207c47e87250616 0x2942bb42978c1a)) (q (w 0x8d40e18552854b 0x70e15285ef046e 0x136c00b80d30185 0x23e43dc881f0742) (w 0xeec30b80a505a2 0x1eea21cc6510bde 0x2fc2f74297852e 0x11ac2c8858288d7))))) (q (q (q (q (w 0xecc0e182970b02 0x29420b841b074a 0x16142f786170ca2 0x29632885ef0de6) (w 0x17bc1a3807f0b05 0x1f641d0407f8c2e 0x140c28581f500fe 0x1aa430581c3054a)) (q (w 0x185c2f786510676 0x19443dd85810842 0x17bc05283470b0a 0x10e4353407f8c2e) (w 0xcec354860b00fe 0x194405283470682 0x15f203fc5ef0c2e 0x1a6430840a58b56))) (q (q (w 0x194403f85ef0387 0xb1c308407f8c2e 0x42c08a853e852f 0x10e600182fe854b) (w 0x1de21cec2cf0739 0x50c2ad446b8876 0x140e37384f689fb 0x164a283c07f0a19)) (q (w 0x60421342338466 0x142e3fc8492884f 0x143600a80110741 0x16fa1edc07f07b5) (w 0x15fa29fc5990e5e 0x46c2a4458d91ca 0x1e8208dc5ad0b42 0x1fc204459184fa)))) (q (q (q (w 0x16ae23b85a08813 0x10722eec30f0dd1 0x1fc29845ef86aa 0x102e03f840a8a63) (w 0x185e03f805d0c59 0x1072316c2570e61 0x16ca328c3550256 0x16a2343c5a10a26)) (q (w 0x17a229ec63d0a7a 0xd842bf463d859e 0x2a405b80e286c3 0x1aae03f88128d4f) (w 0x16a235ec2770db9 0x1e3236cc5150a32 0x14442d946dd8302 0x143c2c146e38b5a))) (q (q (w 0x6042ba46e78b0a 0x17be09785ee8dd3 0x1c862e1850f0b81 0x154608385510b19) (w 0x1632392c3b90c21 0x42c2b2472b8e9a 0xa7a085c5790aa6 0x1fc29f429f851e)) (q (w 0x1cbe0ad87f28a7f 0x1502398c11f04c5 0x167a39ac565021e 0x16ca3a2c4bd0962) (w 0x7fc3b245b388ee 0xcdc11541ff8fde 0x103603f840c8457 0xe421efc07f07bd)))))) (q (q (q (q (q (w 0x1fc1c9439180fe 0xe3e03f838e8727 0xc7a18ec07f0639 0x1fc18d431f80fe) (w 0x1d7e03f88228637 0x1fc23c6c07f104d 0x1fc32b479b80fe 0x1e8603f87ea8caf)) (q (w 0xbe23dcc07f1159 0x1fc36d42f980fe 0x45e03f81168db7 0x131a02ec07f00b9) (w 0x1fc14944c780fe 0x1fe03f81f28527 0x1ce20f9c0110851 0xd1c24986ed0616))) (q (q (w 0x1f6627c838e8853 0xe3a052c0a50aed 0x13e42ab8593016a 0x1fae0528390871f) (w 0x21bc37680031055 0x1fce05a87d88fe3 0xe42401c01302c9 0x1c40da480b8586)) (q (w 0x6ca409c1650072 0x14ca3a3c1b10e8e 0x97a1d6c3ad075e 0xd3431343af841a) (w 0x189e232871a8a67 0x136a411c7710ae9 0x342412c243110e 0x21a2397c1c90e5e)))) (q (q (q (w 0xde41b8482782b2 0x210e27284d69057 0x1072429c0630659 0x7e422f4865862a) (w 0x117e06087e483f3 0x3123e6c3d10f99 0x20223f2c003000e 0x92c0bd480988ca)) (q (w 0x1c0a0bdc155087e 0x1fc206424b894e 0x1fe280850509f2 0x8a20a6c1670299) (w 0xe8426f82e30e12 0x141a0b3c3c3049e 0xf44075450588e6 0x214082486f81fe))) (q (q (w 0x220e18a841a810b 0xbe2440c88100b9 0x31217cc473051e 0x1fec19741f383e6) (w 0x1b4a0d7c1af0ff7 0x56421a488782fa 0x225e1b383f89113 0x1612450c2f707c1)) (q (w 0x146c23048ad84ba 0x146e338857488c3 0xc5a45dc24f0261 0x1a72462c2fd09ca) (w 0x232632181c38386 0x119426b826b0281 0x239641e844511c3 0xc92477c1c30c11))))) (q (q (q (q (w 0x27c2ef832d0e7a 0x16921cdc39b0742 0x1b6636c85bd0a2e 0xa5c36c86b30735) (w 0x23bc36c86b3082e 0x19f409f889a852f 0x34c361821f04be 0x1b6430584a709b6)) (q (w 0x87e29e879311f6 0x97e2d386710b25 0xa5e14b88ef043d 0xe6e2dd86710b31) (w 0x97e1cd851904bd 0x240b280390aea 0x121c0a085df0486 0xddc27b84650912))) (q (q (w 0x1b0c26b81c306d6 0x92c25384db045a 0x15fa0e1c21f1192 0x15e41dd821f8a32) (w 0x20240f3436b852e 0x19c60d684348737 0x4fc404868d09ed 0x123c21f867103ce)) (q (w 0xb4447e84630926 0xee42418611057a 0x190c29e83470766 0x12920f3c29706d6) (w 0xd1c30887510d36 0x13a4321853d0d3a 0xa5e29e86430d3a 0x13721b5c4a709ad)))) (q (q (q (w 0x61c0c4800300d6 0x16ec28c85a6830f 0x11940c784f68313 0xb2616487268907) (w 0x13762d288970ad1 0x1eb2338c3470c11 0x111439d467d888e 0x124c366849508c6)) (q (w 0x202410481408d37 0x13443f884f68d87 0x1a6c222843b0912 0x1cec470848e8e77) (w 0x19c433e81e70d86 0x11143e4473d852e 0x1cf434e8611107a 0x122426f473d852e))) (q (q (w 0x8bc28f84c88f5b 0x8be28c85990462 0x97c11782b50b25 0x62c0e58575114a) (w 0x62426d84a90282 0xc0418484170a6a 0x1bb4223873705fe 0x1eb441e871b091e)) (q (w 0x1204338869b0e7a 0x160a0c5c29703ce 0x62e2bc818b0a2e 0x8be321867d0d85) (w 0x1d2118c7c70315 0x1ad415f818b074a 0xa5e0f3857d0c86 0xf1437685330579)))))))) (q (q (q (q (q (q (q (w 0x6b421842b5868e 0xaf41bf86150cee 0x10ec38d862708c6 0xa5c376832b0d36) (w 0x6b60f3818b0462 0xe94459843b085d 0xc260c581e70a6a 0x21c410fc21f09b9)) (q (w 0x79c29a823108ca 0x87a264c18b06fe 0x121c0a084f7050e 0x87e29a84d9088e) (w 0x8240a0816f09dd 0x4c121816489bb 0x219c3fc81b30282 0x15d4410825e82cb))) (q (q (w 0x13dc245818702ca 0x87c11684d509ba 0x1a141bf83d10992 0x8c415a81ad0612) (w 0x59614b81e70316 0x61e2c185170af1 0xe6c27b416582ca 0x1a6c24784cf088e)) (q (w 0x62c0f3833d08c6 0x15bc1a38738835b 0x8c40f386430a7a 0x72c12e421f82ca) (w 0x6b40f3821f0d36 0x62c35682310d46 0x145c2c18165043e 0x62c1e280f30af2)))) (q (q (q (w 0x3ce304821f0462 0x3cc32183090db1 0x1ab4299818682cb 0x18d4079818b035b) (w 0x6b420b40f382ca 0xd2c1a486d882cb 0x1f4196418b81e6 0x168a0d6c4930ea2)) (q (w 0x6b430841e78b72 0x8b412f41ad8e16 0x50438d84db0486 0x75c2ba81ad0c86) (w 0x124c247817303ba 0x62c07984e909ca 0x8bc27b41ad830e 0x7740a0826b09b6))) (q (q (w 0x105c32188490926 0x61c079818b035a 0x82c0e18386843f 0xaf426b84db0e76) (w 0x118c27584e30282 0x2124472821f08ca 0x3cc0d684170c86 0x14d20d6c1870316)) (q (w 0x1c9c3b982bf00ea 0x6b41d2818b08c6 0x1e3a03ac1870c86 0x1c9c3b9882d0872) (w 0xc5c03d832a8387 0x6040e1845905e6 0x75c0c485750842 0x190c03a84930e36))))) (q (q (q (q (w 0x61c0c580f309f6 0x1dbc3f54075835a 0x20b411180050032 0x75c03e832d057e) (w 0x2fc2be842903c6 0x6b43e383a509f2 0x62c20d81870f3a 0x18d203dc0f300ea)) (q (w 0x62c03a807b02ca 0x15d402d85f080eb 0x1a8c0dc81d70656 0x6b43e38075062a) (w 0x13ec079818b030e 0x14642d6407589fe 0x109203dc0750b42 0x3ce21084fb09f2))) (q (q (w 0x13e41b481f7093d 0x60c0bf846082cb 0xb1427d81650da6 0x1ec36c848101e6) (w 0x123c21b84530842 0x14d43b9830108c6 0xe9427d842106ca 0x1ec17b86430db2)) (q (w 0x1dcc3bc40f38312 0x3cc21d871b08c6 0x3ce36c864300ea 0x17c45c85190a95) (w 0x6220b2c07b00ea 0x13ec3b4417f88d6 0x60e079833100f6 0x1ec1d2836502fd)))) (q (q (q (w 0xf2c03a83b50a6a 0x5fe32186d901e6 0x1c020b2c18302ca 0x10ec43686c50c66) (w 0x5020c1c6d90c86 0x72c0e8818b8c66 0x6b636c8643091a 0x13ec0d9805b0639)) (q (w 0x108417b88870387 0xc440c18189035a 0x5942ba817f06ba 0x3cc19883d105ce) (w 0x3ce03a84fb00f6 0x1a1a0b2c4fb1081 0x5fe07980750d5a 0xbdc0b2817d0385))) (q (q (w 0x144c35685c282cb 0x5920c1c0f30b4e 0x3cc1a6817f0662 0x167c3f9856282cb) (w 0x10d434a838f0a26 0x15f41b3838d057e 0x60c21d86a90da2 0x13e4248817f02ca)) (q (w 0x596079834d074a 0x1de41c682c30305 0x1a1c354857d06ce 0xd341d2807509f2) (w 0x72c0e8818b01e6 0x3cc2078165091a 0x3cc1a686ac82cb 0x121c03a87788313)))))) (q (q (q (q (q (w 0x3cc1a681650d52 0x60c1b281e682cb 0x5fc0c486a902ca 0x596079834d074a) (w 0x13ec289826d0639 0x60c45c831c8307 0x13ec1e2817f05ee 0xd641a6833100ea)) (q (w 0x59607981650aea 0x5960b2867b01e5 0x18d20bfc7e90465 0x20e20c1c0f30d5a) (w 0x1fcc2ca41898bb6 0x15641b384210312 0x1d427d84f906ca 0x13dc40485810282))) (q (q (w 0x123c21b8173099e 0x11ac1f684630926 0xeec1e7857d0306 0x3cc1d280750c6a) (w 0x16c2079c18702ca 0x59603a85a10a2e 0x21a20c1c05f0639 0x181c2f3418989a2)) (q (w 0x6b6383836c8317 0x124a0e1c67b0e35 0x120c44241d189d2 0x4ec253824b06d6) (w 0xd3426288ad057a 0x111442141e786a6 0x79c2ba41f78c22 0x18240fb8417095a)))) (q (q (q (w 0x16c31a818701e6 0x7de3e4849683cf 0x119443884a708cd 0x160421086dc843f) (w 0x7dc31381cb0aea 0xae422283530896 0x61c31a860901e6 0x105c198831c83ef)) (q (w 0x18240f380f309f6 0x18240fb861105ee 0x7de104863883cf 0x9720e1c24b0385) (w 0x61e0c3863503ce 0x12a420b81f70a05 0x16543a3851a83cf 0x120c11688bb0b5e))) (q (q (w 0x12340a0863910e2 0x79c0c5836b088e 0x129c20b835906a6 0x1ec079844b0496) (w 0x61c0b280750d0e 0x8be0df829883ef 0x8bc2ba87e11089 0x121c0a084e1045a)) (q (w 0x10840fb845b08ca 0x152428185af04e2 0x79c1ac84a70496 0x13fc27d84170896) (w 0x62c08386870b42 0x61c0b2807b00ea 0x1f2441841e781e6 0x79c30884450826))))) (q (q (q (q (w 0x1a1c03d80f30316 0x1d60c3816500ea 0x46c0e584010b15 0x119c0e1886d0a92) (w 0x1d42d0814108ca 0x1c0c25486fb0496 0xaf203dc8bd045a 0x1a1438d84630eea)) (q (w 0x135a03dc24b00f6 0x1932079c48f09c6 0x50208dc0f3088e 0x141a0b2c0f3088e) (w 0x15d423c807511aa 0x124c0e581878002 0xaf20e1c11b02ca 0xa820f3c4a7118a))) (q (q (w 0x21c4116824f0212 0x1d40e181e709b6 0x40cb81dd0372 0x46c0b280090926) (w 0x141a0e1c0f3088a 0x11e40e185a70972 0x72c03a80010aea 0x70e08d849302ca)) (q (w 0x21a42ec87ab0e75 0x70c0c384930dc2 0x59440481cb01e6 0x141a0c3c11b0926) (w 0x1d42c3857508f2 0x177c2db84930396 0x70e08d8165030e 0x72c404873b0de9)))) (q (q (q (w 0x70c0fd84930bbe 0x46c0b28187000a 0x4fc12e40f381e6 0x1692079c07b01e6) (w 0xa743bb80750816 0x9c4000877700ea 0x3cc1a583470662 0x8b446086848237)) (q (w 0x15b208dc0f30236 0x59603a85a50d12 0x129c26d822d0816 0x1ddc19880750d0a) (w 0x61e000834b068e 0x1a143a484a70a05 0x3cc08d81870686 0x15fc14488d88237))) (q (q (w 0x140c1a384c5115a 0x3cc08d83e30f82 0x16bc32c875e81e7 0x1ee03d80f300ea) (w 0x10ba08dc28f0a0d 0x1c20c3c6ff05be 0x212c333814f0072 0x79e1a584928387)) (q (w 0x191a089c1130815 0x17fa0fbc28b0fde 0x3fa010c0210172 0xe0c05841fb8152) (w 0x8be10487de8163 0x8c626b83af09bd 0x8ce0d988030361 0x184412ec3cd0ca1))))))) (q (q (q (q (q (q (w 0x10c2135c79d04bf 0x10f4227426d8912 0x7da147c61107d2 0x1ef419641f78242) (w 0xa6623e8506852f 0x18ba15ac47d0bc5 0x22842bd42c384a2 0xcb417086a2858b)) (q (w 0x1afc03a42e18656 0xb86170870a8603 0x403a86530a0d 0x4ec23286628613) (w 0xc5625e85308623 0x16218ec4790a61 0xc1c186402f805e 0xc3608e886a80b3))) (q (q (w 0x44a1a1c2f506b5 0x224042411387ca 0xd360948092810b 0xd4e1dd869f0189) (w 0x15fa1adc5b70a0d 0xda62c1835d8a2a 0x15fa1b6c58f0a0d 0x10842dd43878106)) (q (w 0x1cb4092885e871b 0xfb417f438f8fde 0xcb420a866a8737 0xe4625d8390875f) (w 0x136a200c3670939 0x2302205c7b71056 0xd4c26d4425878a 0xbbc45185bc86a7)))) (q (q (q (w 0x41c045877685df 0x10e646585068853 0x111e08b85150b05 0x137a229c3f70dc5) (w 0xaca1e7c24f079e 0xf5222cc12f03a6 0x1b341bf86690cf6 0x137a230c615117a)) (q (w 0xc141d744678d5a 0x81c448430581aa 0x8a41138861029e 0x1132235c05d0492) (w 0x53c3fb4481886a 0x139c1ba44838282 0x17412482ad11d2 0xebc00c83048917))) (q (q (w 0x10d440f8238860b 0x1dfc06a82ed089a 0x21a404e87a7104a 0x174124887311d2) (w 0xdd425485248473 0x73402e82490472 0x8e6235857b0916 0xc1e19783070659)) (q (w 0x1c7426c842d075d 0x15f2235c05d0492 0xebc47e82bf0722 0xe4605983a506fe) (w 0x110421683070f29 0x1e9c23583911102 0x5a40a0819503b2 0x88402e82490dea))))) (q (q (q (q (w 0x174124888c8723 0xebe1c881550282 0xebc245c4e710c5 0x1741248391055a) (w 0x1b7c23587408723 0xebe09e805d0492 0x178425d83b50b69 0x92438e84d9085a)) (q (w 0x127603c887888d7 0xcb43ed846b0a0d 0x844117871d085a 0x11cc08b805d0f4e) (w 0x1f3a235c117093a 0x16f4097834905c2 0x4f40b183af08d6 0x5c2ba81170722))) (q (q (w 0x92424582248723 0x1a4438c42218442 0x101c1a987e50c1a 0x1c01d857f0c8a) (w 0x88400b824900de 0x1e9a110c575022e 0x21e203ec76b00fa 0x15fa112c079022e)) (q (w 0x20419286a30836 0xbb421682250d6e 0x58c108822f0e3a 0x5c2ba8117027a) (w 0x1741c8822100fa 0x8460ca81408103 0x894117c54f0566 0xe44110807d0102)))) (q (q (q (w 0x1f62ba805d0492 0x1e9a040c24910d1 0x1e443c824911d2 0x21a2110c05d022e) (w 0x174124876b11ae 0x23a42ba807d0442 0x1f603e805d0492 0x8863b581b90cf1)) (q (w 0x19b40a1863b0ae9 0x174124807d0452 0x153c181887e80fb 0x5a43a04225825e) (w 0x89403e43258566 0x153c101821080fb 0x80e12487a70566 0x15d408b807d0afd))) (q (q (w 0x1f600082390af6 0x92443e822f0f4d 0xe0404a80ae8423 0x12a413f87d10426) (w 0x15d42238878812b 0xab41418141029e 0x844094809505f6 0x92443982270f4a)) (q (w 0x894320409580f2 0xa0c0ec876a815f 0x160c28a88788427 0x1e405780950406) (w 0x122c156407980fa 0x914114816902aa 0x19e42428456812b 0x14c356831705e6)))))) (q (q (q (q (q (w 0x13ec1dd84150fca 0x9a2029c0d50276 0x13cc27880530b8e 0x218c3c08271050a) (w 0x5b42ba8325055a 0x50c0a7816902aa 0x91403c84fb0002 0x21a404a807d0a2a)) (q (w 0x1b9c2c18245027a 0x1cfc13c405380fa 0x1c942e24095824e 0x21f4346852b081e) (w 0x2be158860b0c1e 0x7ca0aac6e700f9 0x1134182881f0356 0xdd417680d50642))) (q (q (w 0x1dfc44587d110c2 0x92429d887d0952 0x504141822081ab 0x14ec2ba88690286) (w 0x1e427d80010492 0x1f603e815500a6 0xdd417686c10901 0x12a43bf87d110c2)) (q (w 0x92444781410357 0x56406a886883e7 0x20bc0a040d58492 0x1f444781f301aa) (w 0x554124805300f2 0x3141cb864a80a7 0x58c111870480f3 0x31631f805c80fb)))) (q (q (q (w 0x124a06ac05307ee 0x91411f83470c9a 0xaa415180ae82ab 0x1842057c3f702aa) (w 0xd1c305841b0f8e 0x7e4060807882ab 0x1a3410383d7044e 0x58424484f706fe)) (q (w 0x124a03cc3f7054e 0x1a7403c82ad09d6 0x2bc1a386e50c22 0x17ca03cc155025e) (w 0x174c1ef40af80b6 0xd1c057832b05e6 0x1c9c17184950372 0xadc3e3869d07c6))) (q (q (w 0x3541a3809500f2 0x14c1fb805d09f6 0xfdc02e40798af6 0x50204ac05308a6) (w 0x1164447888b0386 0x254029807903aa 0x6d401c8742815f 0xc4434a812f01ab)) (q (w 0x9140a084650c92 0x254057823f0492 0x256029807903aa 0xa440ac88ab0369) (w 0x92412281410622 0x2252057c1d5047e 0x2be0ea80af111e 0x2bc09e813b0905))))) (q (q (q (q (w 0x14c03c809503aa 0x1e6216870880a7 0x113a04ac0750a61 0x214c32540af9076) (w 0x70e0a9807c82c7 0x7ce0ef82570555 0x1ea0fcc7350af1 0x4a40f9407b87ee)) (q (w 0x80e27c861683e7 0x5ea103c517053d 0xa5415a417b83c6 0x88e28884c68443) (w 0xdaa113c2b70c79 0x1454206422f878a 0x8fe00084268473 0x58a122c4bf1015))) (q (q (w 0x143c36d41638006 0xa5615c834284d3 0xb2149c5190525 0x49c13c402d8276) (w 0x88e262822284f3 0x9a2121c243105d 0xaec14a426988e6 0xb60e4802c852b)) (q (w 0x15da0b3c0bd02cd 0x49c20c429f8d16 0x14ec24e887c854f 0xbee2248496856b) (w 0x6e40ea81bb0ae9 0x21e415e84630926 0xbb420a80530806 0x15f20ddc0c502c2)))) (q (q (q (w 0xc640dd83b3058a 0x49c2b280ef00a6 0x13ec0c141bb818a 0x354331418385ee) (w 0x60c2ba87150d2a 0x105c1988487091a 0x14c18c81610376 0x1742018879025e)) (q (w 0x17c2f940d5818a 0x14c0dc81d50aea 0x17427d840310f2 0x2bc3314183818a) (w 0xa3c1f683e909d2 0x2be06280d50306 0x2be05786e700b9 0x192405788e710fd))) (q (q (w 0x143c2b840af815e 0x2bc37340c58ae6 0x223c452405d80ba 0x4fc02e8249015f) (w 0x14a06ac4230276 0x9242fc41839132 0xf720ddc13d00ba 0x5020c1c0530306)) (w 0xacc147c87d0376 0x174124818305ef 0xd581aa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,63),(5,5963300801112129927959924936359976),(16,6752269527285920596103),(17,65289410570967669760229511),(21,1049431081818857606),(22,52896887902249042893193350),(23,918828892453724301),(28,96768768655499),(33,66800715464475091397607563),(34,14362017814),(36,58337054090517623562469515),(41,12953509966),(43,544755279439118145865691332752),(44,7564079388915934544008),(46,16644579511),(54,932345739924816007),(57,113261375783055),(58,1572993),(60,1080992017096958119),(61,136905372663886),(62,8486439136440018600103),(63,299617459219596615550576746528),(64,1121502422369730726),(65,105563317608481),(66,66498631664601462463430801),(74,12885868654),(75,8117414157133615882380),(77,1040449725315375251),(82,117659959230487),(83,116010759012502),(87,69520355899816578263654568),(88,995394484165582994),(95,8892366595151921602767),(98,1117024659453255708),(104,1040449175492542598),(106,7121267433313015619598),(120,1278107),(121,9187564034978701901902),(125,66801121396443998319747208),(132,85772108693537),(133,105563586494497),(134,85772108308513),(136,864776900026572833),(137,576514083986612253),(139,869295341987176495),(141,576525630871969839),(145,7600842263875717300271),(156,1008923970718334998),(162,65289853522526062416937096),(163,126447528566823),(164,72543814313632103021019278),(165,1117027412192166038),(166,18278953901343959779609825784405262378),(170,132506252337312),(171,118211392749703),(175,8523364149785366216838),(176,16175136961),(177,936862535235518603),(178,67706930150757860840505376),(179,9187559539076192723097),(187,131957033476281),(189,8892371075658583056529),(191,1116998272919207993),(195,1044962121505972430),(196,9187582058721449509030),(197,132506252411040),(200,62128917176390),(201,130304208887976),(208,1269895),(210,62264992867876677941059622),(212,7600851288121161212048),(213,616566682714183575967479750824),(214,8486475167988299972808),(215,7637843855460718141578),(221,106115154452649),(222,8486204891529866838081),(225,69520909405721580577022087),(232,132505983910064),(243,1085497266461343889),(244,4868293345967603203088656224075916),(246,1080969475564880016),(247,64878971379767),(248,752161615071543343),(249,869298093518168209),(251,132506251927705),(252,105563586428961),(253,66496823744058005826723980),(254,8892272009660383592600),(255,1040455223813529757),(257,1117015865843179616),(258,1753207),(259,508942496047685664),(263,106115557032093),(264,1121502422369566865),(265,1121502422369673361),(267,10469474354),(269,4464503913093844484121),(270,4353895506245625176086),(271,9187564026180326891665),(272,463901001410535466),(273,15436030049),(274,123708011634833),(275,118210990121095),(277,7932924208295196278922),(279,136904768757973),(280,75264192533143952200892568),(281,8486322025807343861928),(284,508960090113048608),(287,43433930907662),(289,9187559539074045223080),(290,463919145969901590),(291,1085473624679514269),(293,1121528813870317781),(298,136903694655641),(302,123708548259985),(303,123709890437265),(306,1116998273120706712),(307,4353927051236038230043),(308,544997684231520303),(309,15100747921),(310,1085497817827778726),(311,3355787290),(316,1117016415599493277),(317,810742501195522185),(325,1085491218744606873),(326,544971292731113504),(327,869295345276125344),(328,132505111232685),(329,292188005004818560955529494560),(330,8855410050012112601245),(331,7674777888649905578151),(332,576525630402183215),(335,105565331071033),(338,702640711069343769),(339,1013430876934512797),(346,8855306450726129352800),(352,1121502422705234089),(353,8892199941622327533721),(354,13825138714),(356,8523409193479966417100),(358,132504104632497),(362,127007486042247),(365,8855486620551492485288),(366,869295894427861149),(368,68010231751066003384180878),(375,1080987069696835665),(376,65289669010057027776749704),(378,8855450584058294812829),(379,869295895434592416),(380,64878769872943),(381,8892393607402762928297),(384,101166680899713),(385,106114483224721),(387,113813212414094),(388,16107700342),(390,65289410557456870878118033),(392,1117025214175510701),(394,8590835767),(397,495439944778072134),(398,8590901295),(399,495439944778039310),(400,828762948898177171),(403,7933036814230610911367),(411,7932924208295196156042),(418,116562259992721),(422,62871263855890825760309384),(425,75264635295529717749399686),(429,1035945570630221886),(430,15033442417),(432,123158188490785),(433,101167351849095),(434,56630755123279),(436,16107962497),(438,8855473078960982507582),(442,75264635363083714307678375),(451,123158188458017),(454,126458870390880),(455,1121520015696437393),(457,531472590289027094),(461,123709890846858),(462,7969961829224621981831),(470,1837521980254421017),(483,8892344074405005230233),(484,136903761952921),(485,132505379938449),(487,1121523865665069209),(488,14832836817),(492,4353927051233890484251),(493,6174687311),(494,463918595744325646),(495,6174621722),(496,5839077402),(499,136903225057464),(501,9187491980133442781341),(507,16712081601),(508,6510231581),(509,72543150055144583219036192),(510,1884271),(511,5369356358),(512,64878971379762),(516,576514084792107040),(517,136903359135890),(518,576514084523606048),(530,136904298897592),(532,67706930240855147390500897),(533,118209782145048),(540,1117019160015913022),(549,1085491220020134100),(552,3758546966),(554,833266547921584281),(556,1013416031379906705),(559,972895730905047175),(560,75264524642103368145567896),(563,1121523865665241272),(573,131956832059503),(593,1040432681274720431),(594,9150670554527931424966),(597,3221610510),(598,1085491219280551951),(602,16644751479),(609,7785340983),(613,74961886894906546500542520),(638,11207639095),(642,576525631073271855),(643,70376663924798),(644,9187564043223361241256),(645,1085481871218172070),(646,118761685377159),(654,8486466158039661658246),(656,1008923428546789520),(657,932341891634380939),(658,106114953126063),(659,3350823),(660,4026982447),(662,64685206127272410331078795),(663,8302003221998886633617),(664,8590901358),(667,118761685942470),(668,1013428677374484683),(669,8855306450726129352848),(671,74961665777177539019276350),(673,118211795427475),(675,38690090632493787752112145),(678,75264635291046463315312792),(680,8265010643115799937057),(685,3758546982),(708,508942495175229454),(710,123155504037921),(712,1121502422235349149),(715,869296444452176025),(725,113262583472192),(729,136353267253359),(731,15436791927),(740,123155772473377),(741,1121523865061171353),(742,1013416031648391321),(743,936862535571259531),(744,1013424279059169433),(745,1277979),(746,119311441690777),(747,131951059804241),(750,132505983885488),(752,977397681265098894),(754,508942495779250208),(755,123709555277984),(756,968386083359498375),(757,16108011631),(758,136354878374007),(759,1013428676904624273),(762,936862535705477259),(763,118211527385238),(765,127558852468911),(766,1085491219751624864),(768,576496490458251296),(769,1121502422503882920),(770,1085473625417785504),(775,123708950970521),(776,15101305032),(777,1490995),(778,1121530463808970936),(780,1572927),(781,7121253956603356496011),(782,869290946961080477),(783,106114617548960),(784,1040432131183337622),(785,4169243410226689130510),(786,1121530462063755417),(787,1121528813870252205),(788,16643973175),(789,16107815023),(790,869290946692645017),(792,132506252452049),(795,1085491219751665864),(799,16644833409),(800,136355549806721),(804,132504104575136),(807,1425471),(809,1966191),(810,1040432130981970062),(811,1048679),(812,15436726383),(813,1687663),(814,1121520015226929305),(815,828762947891437703),(816,1040449175492542607),(818,16443138194),(822,16107552879),(823,123156980162656),(825,1116994424628682904),(826,4026982426),(829,132506252378321),(831,936862532081139847),(832,96218408665226),(833,596758433233301061579059953696),(834,132505379938511),(838,136355885293748),(839,7933045819780329840787),(841,8560329681782592356519),(843,8486322025257252274310),(844,123709488226505),(846,1085491220020134095),(848,1062970470956474549),(849,121510599155912),(850,1085485721589465289),(851,65289927079803932852248712),(852,123709622509772),(853,64878568808513),(854,136904298930380),(855,121510196502728),(856,9187577558973267247304),(857,123709286916303),(858,1085491219147604166),(859,106115020226720),(860,123709555318944),(861,869291496649851040),(862,576496490189684765),(863,106115221528736),(864,119310837670039),(866,136904701239465),(867,1013430876196315281),(868,8855504605810728960144),(869,1085497268139204777),(870,1121528813870252208),(871,869298094524833945),(872,123709622419609),(874,8892375597952793968813),(875,9187577545775973195927),(882,123708951240857),(883,16644964481),(884,1425451),(885,118761685926023),(887,7248404527),(888,8486475169637500305608),(889,1121520017039089872),(891,8892393620597372199057),(892,1085497267669303441),(893,136904701575337),(894,136904701305001),(897,1121530463808970968),(901,1013428677307007121),(902,75264118786712700272099528),(903,1013429227197423769),(904,62264992867876677941059626),(905,1049435481946030249),(907,1049444828667314345),(908,1040450275608510671),(911,53332488675354),(912,1117024664419311718),(913,1117024664621359272),(914,123709890961623),(915,114363102494918),(916,106114483200145),(917,72846045642424522569351201),(918,123708816728209),(919,69823362217046124644319377),(920,614076596982460083579682824349),(921,136902151184556),(928,72542670448848202592682128),(930,16644489335),(931,8597218666330316988586),(932,14832697501),(933,132506654941382),(934,1085473625686147217),(935,4169256928722756698144),(936,132506990485703),(937,132506990485680),(938,972895730301067417),(939,896308694488260742),(940,15503794342),(941,1013430876934668495),(942,1040450275608019079),(943,8590835815),(944,1085491220020125856),(945,14430118089),(946,127008090284233),(947,534854176828936409132123234440),(948,60478508883982),(949,1121502422705299632),(950,1044962119358202024),(951,100616455241874),(952,1040432681274704047),(953,136903762043084),(955,123158188392481),(957,9187518998431128805529),(958,9187518998982964994201),(959,136904768413877),(960,1121523865061089449),(961,65288746528717261354746001),(962,12684951709),(963,53199119357155448965939336),(964,1080992019110232241),(965,127558852731087),(966,544988887132012576),(968,1121528813467697312),(969,1121528264047395029),(970,136905641001160),(971,1085497266528428177),(972,1040450275608494287),(973,70376126865470),(974,123709823328401),(975,12953559208),(976,576514083986341917),(977,819750800968704143),(978,106115221397649),(980,1121520016233332893),(983,1117015867454570701),(984,9150634522432981614804),(985,8302025744398761451680),(986,1121528813870309583),(987,14564352146),(988,70374583156783),(989,1117024664487125199),(991,131957301878956),(992,1121531013564604623),(993,1098999269116313773),(994,136905372786854),(995,14564319433),(997,106115221487776),(998,9187541526327085113532),(1000,136903694680245),(1001,6174728221),(1002,136904298856608),(1003,8892375600151817486536),(1004,581012736281559062),(1006,9187582063123053093072),(1009,972895730300936330),(1010,117657945956491),(1011,1013428126947156118),(1014,968387729405624455),(1015,123709890822301),(1018,932356186829086859),(1019,96768768704678),(1020,130303940485286),(1021,113812742193290),(1022,1013430876330262673),(1023,106114214731921),(1024,106115020071065),(1026,932341891634348177),(1027,12684025882),(1028,132505111339181),(1030,106115288629401),(1031,1013428127618662560),(1032,85771571437601),(1033,569514684466392652439331405958),(1034,9150670557827942441133),(1035,98416425255046),(1036,1040432681274695830),(1037,968391031765778567),(1038,584374197137547170308611612812),(1039,127008023109798),(1041,1040432681274703918),(1042,1121515066753458342),(1043,1040432681274736815),(1044,8302030247448095752349),(1045,16443400338),(1048,1121528814205796553),(1049,79170139185167),(1050,113259361722383),(1051,1013423729169260689),(1052,103916131229862),(1055,12215238719),(1057,136904768725208),(1059,1117025214175502509),(1062,8301958174457740894356),(1063,455617249454590607030151929870),(1064,126456051818550),(1065,936862535235281035),(1066,1121502421899878560),(1067,7969961829223346929810),(1068,127005405601927),(1069,96217066512527),(1070,123709286916241),(1072,75264635363083714307678358),(1074,8892344074954157195424),(1075,12416573609),(1076,101167352152230),(1078,1121528814205984944),(1079,4239479217460481894408915371786376),(1080,1099008064873668765),(1082,824254949143756935),(1083,1117024664621293736),(1084,106113677393936),(1085,128106460790951),(1089,8892344072755133939872),(1092,127006882062511),(1093,106115154485424),(1095,106115221545133),(1097,869295895434657967),(1102,66497856833787026402869393),(1103,869293695404605585),(1107,9150404801458388541468),(1108,113811198722191),(1110,16174645368),(1111,1121528813870096557),(1112,113259899117592),(1113,13355384919),(1114,131955220668463),(1115,1085481872895901865),(1119,66498483964537087903039633),(1121,55617266144289887205113992),(1123,1085494517749383337),(1125,16644882551),(1126,70925077332018),(1127,864776896872423488),(1128,98967926169768),(1129,1491063),(1130,15436529783),(1132,10469777501),(1133,132504104665261),(1134,83569393803297),(1135,136903694672053),(1137,1121502421430018193),(1141,869295894763380881),(1142,1085473625686122641),(1145,127006546518185),(1146,131956831346800),(1148,1103508916796055759),(1149,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386676,get4 s2386676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16020a7c14f0ae9 0x13da0c1c14111e6 0x4a42a683d50f7e 0x4a602e8249025e) (w 0xdd4182c6c10869 0x1104094853b10c2 0x1dfc3e8827f0486 0xc640c1813d0952)) (q (w 0xe2402e824900a6 0x35402e824905ee 0x15d40dc884e81ab 0x13ec141888f055a) (w 0x92406a813f09fe 0xb8c03c40d580ba 0x137c46f88690a6e 0x17412484250776))) (q (q (w 0x1e61ae80d50afa 0x35602e888b0101 0x4a61598301051d 0x223c10988330ae9) (w 0x84e02e824900a6 0x4bc06a8835029d 0x53e0dd80530632 0x20d40a081ab0ae9)) (q (w 0x14c18c812f029e 0x84c2bf805d0492 0x145402e82490252 0x924449407980f2) (w 0x20402e412980ba 0x1e603c85828103 0x174124813f10d1 0x1f441828242829f)))) (q (q (q (w 0x8a40298319027a 0x1a020d5c05d0492 0x19941a9800306c6 0x5642518819013a) (w 0x27602e82490c9e 0xe940c183650af9 0x5040b687810776 0x354445876b0506)) (q (w 0x50206ac05300ba 0x9240dd8243015e 0x35606a80af80ba 0xc64097809d0349) (w 0x15d423f81b901aa 0x8443a0409d80a6 0x1741248143013a 0x8940f5409d8376))) (q (q (w 0x2760dd809d029e 0x223c0ac81ab0281 0x9240dd809d029f 0x50204ec0d500ba) (w 0x1dac445828311e6 0x27602e80d5013a 0x15d408b875f0b75 0x23cc23d809d00f2)) (q (w 0x222c3b582830282 0x4a4029831900ba 0x9240a7409d9116 0x27405781bb00ba) (w 0x15d408b82b4815f 0x20206ac079015e 0x11fc00080d503e2 0x6e402980af0aea))))) (q (q (q (q (w 0x14e02e83f7013a 0x15ea02ec3dd0b01 0x20623c88350ed2 0x3d407880310209) (w 0x2be08f861c813b 0x20a06ac4b70a0d 0x20e2bf810710aa 0x1c2078c03701e9)) (q (w 0xd82038c005000e 0x161208bc1070206 0x160c2658129853e 0x7142a0414f8bda) (w 0x1a9a0c1c5790b06 0x27408041a58baa 0x6ae40085c8813b 0x11bc2d341bb8b1a))) (q (q (w 0xa43b341c58b52 0xdf41e887d68053 0x1694087854a83e3 0x1612087c1110ada) (w 0x1a92088c553047a 0x84616386850b9e 0x15f405283ab0489 0x1ea41aa838e8427)) (q (w 0x1e7412e86a2844b 0x154a11ec8370e16 0xd6414a42138426 0x203c354834910ba) (w 0x29402242458e5a 0x1f7427b40458776 0x976274848e8493 0xb82147c60f0211)))) (q (q (q (w 0xfc4147834900d2 0x1ccc1098584852b 0x9ac085805308b2 0xfa442e880f07e2) (w 0x84e14a857b07da 0x84c30f826b0215 0x1732109c3f10b02 0x187c316814104fe)) (q (w 0xfc4109810903f2 0x1b4401486108427 0xfa41f8813d04ae 0x1d8c407402987da) (w 0xa5630883ed04d7 0x17641a805d0af5 0x15f402e83310839 0xa3c2ba86d1052a))) (q (q (w 0x84c1f683f10212 0xba4246844c80bb 0x15d431581228427 0x2240dc81c70247) (w 0x14c2147c4170832 0x18ac14ac07511a6 0x93c4138212853f 0x4fc098829f079e)) (q (w 0xad604481ed0276 0x18ac0d6870d06b5 0x17ea163c00100ea 0xadc16381590312) (w 0x4fc15d84af0676 0x20ac42b418983da 0x6dc00a82d900e2 0x1e6c2be42c7886a)))))) (q (q (q (q (q (w 0x84c163887b0a6e 0xad409081890462 0xadc0c6813b0002 0x18ac09f82bb095e) (w 0x2240f680750676 0x6362db85308313 0x105c27b81890831 0xcec14781950332)) (q (w 0x1e5443b4189882e 0xa52118c13b05d2 0x8c409d876d038e 0x66420b84f70312) (w 0x1d40a7428f832a 0x8c411784a1038e 0x66420b84f70312 0x16020a7c28f032a))) (q (q (w 0x15d42c1858504d2 0x8c4117828f029e 0x105c00084f70312 0x53e32981950332) (w 0x1acc23382a9053d 0x106409f814f095e 0x13dc20b81890462 0x6320a7c1950332)) (q (w 0x63603a82bd0ec6 0x63411788cb0a61 0x1d40f685fb0bd6 0x624118814f00a6) (w 0x105c20c808909ee 0x15d20a7c1950332 0x53c0e583470102 0x105c20c80890662)))) (q (q (q (w 0xfa422082bc8103 0x1e6a044c08107da 0x184c466414f8002 0xd9c0a7807500f2) (w 0x108439385ae80f3 0x2041fe83ed00f2 0xb8c222821307b6 0x4ec1f180890c22)) (q (w 0x15f203cc3670102 0x184417180790a6e 0x20203cc08107d2 0x10e203cc0791086) (w 0x1a64091408987fa 0x71c0ec81b90c22 0x222091c08103b6 0x48c03a86110eca))) (q (q (w 0x38a040c08100f2 0x242044c0e90416 0x9dc2d0402f805e 0x21dc20e41238ad6) (w 0x604110414f8e46 0x21b40b485088313 0x5e401541698f8a 0x636127865e8057)) (q (w 0x1c2a0f6c2ff065d 0x14c1c342138256 0x8c61d3878c845f 0x1dda134c0530129) (w 0x1d41b6428f80a6 0x1d4282429580a6 0xc036429f8b06 0x136c1c282bc80db))))) (q (q (q (q (w 0xc1c1e480e707ce 0x1b412780b900fa 0x6c0a9815d0026 0xa52006c18d001a) (w 0x21d2009c00100da 0x16dc134401b800a 0xb542c040e785aa 0x57423e80e682bb)) (q (w 0x117a073c06d0aea 0x19fa073c0e70776 0x1f43b7415d8022 0x1b400282d5049a) (w 0x70c114407d82ba 0x1b416a815d00fa 0xcf43b9845e80fb 0xa642af415d80fa))) (q (q (w 0x16ea0c6c57d0752 0x42db818d0532 0xa620c6c05300ea 0x103400085bb097e) (w 0x342ba822f031a 0xcc40ae857d00da 0xb54029807500fa 0x3040ab400d81ce)) (q (w 0x1f42db801280fb 0x1eda006c2d5001a 0x1641934013800a 0x19c16985e9068a) (w 0x2e440d8107003e 0x1f612088c280b3 0x2b4071837d0109 0x1340ca808d068a)))) (q (q (q (w 0xb2c1e940858f0e 0x843c1801d015a 0x1f4042814102a6 0x19c00f805906c2) (w 0x340298107051e 0x1a14252400d8172 0x36006822e803b 0x7e4083852f0839)) (q (w 0x861b0810b077a 0x106202cc07f0235 0x1f62033c41b0e1e 0x1bcc177407d86ce) (w 0x1a4c218407f8662 0x207c2468296810b 0x1fb205cc2d10f16 0x207c0af87a3002e))) (q (q (w 0x46e18382bc81cf 0x46a0a9c3bb0839 0x22bc3a3411b85a2 0xb440d74157831e) (w 0x494122415d903e 0x6be0b882b2831b 0x17f208cc1190a8d 0x219420d41c39106)) (q (w 0x9161d88292845f 0x1c4a134c12d00cd 0x804310428f8276 0xcbc02087fa8403) (w 0xa4e0ac82228083 0x12540da887b0659 0xa5e09685d0852b 0x84214cc0530af1))))))) (q (q (q (q (q (q (w 0xdc442b42118572 0xc3c3b1835e8553 0xb1e2f78610856b 0xf7a165c1551161) (w 0x1572168c31b080a 0xfdc2b042d391ba 0xb5628885150ac6 0x157216cc8e30281)) (q (w 0x16440a042e1821a 0x14c2171c8e30e52 0x158c25b855d05aa 0x155408382e105c6) (w 0xb4e169855700a6 0xb5615f83670725 0x2d62ae80b50271 0x4e60c587250ec1))) (q (q (w 0xa2c0c58611078d 0xb8e0cf86e885c3 0x14c2ce850f0b3d 0xd1c0e142ef80ea) (w 0x1c9c27487508387 0x18c42bd83ed0c22 0xc060b0807485ef 0x14c05f843f01cd)) (q (w 0x1c9a05fc69d00ea 0xf5c15d84f905aa 0xbb405f857d014a 0x15ec37283470d3a) (w 0x67c02982f70602 0x192205fc07507ee 0x4fc09d88db0e62 0x18fa073c3f700a6)))) (q (q (q (w 0x2fc16ac07507ee 0xab40968262817f 0xbde03a80530562 0xc0616a807507ee) (w 0x14c2be80a500f9 0x105c1d286a900ea 0x58427485cd090e 0x118c16a80750602)) (q (w 0x13fc27d871080fb 0xc0605f831905c6 0x1d403e81e50372 0x1d4097874c80fb) (w 0xbdc20986a0860b 0x58424682ad0562 0xb5403e807507ee 0x6e41828300860f))) (q (q (w 0x1f418382d50926 0xbea03ec0750f3e 0xfa427a86110cf6 0x1d403e81e105aa) (w 0x12b443c841a85f7 0x17e201807500be 0x17c0d381470aed 0x13fc27d8161087e)) (q (w 0xb5405f82e300a6 0x17e17d807500fa 0x1d40f0871702c1 0x9ba02fc07d00be) (w 0x1f627d84f907b2 0x13da05fc05f06d1 0x135426782af0822 0x110c36481eb00f2))))) (q (q (q (q (w 0x1e603a8053010a 0x6e417182210b01 0x67c02f80bf00f2 0x77c30182ae80f3) (w 0x2fc03c812f03b2 0x3bc137407980ea 0x15940fa82e301df 0x1d403c82b1024e)) (q (w 0x1d40298577017e 0x1d4029857680f3 0x51e27384d8817f 0x2fc03c82710a51) (w 0xb8c07780c480f3 0x1e405fc2ef03ea 0x1d409e827900be 0x31602f80790c82))) (q (q (w 0x1c840fa842100f9 0x67c03a80530eda 0x19040a782ef05c6 0x1f6062805f00f2) (w 0x190403e8127017d 0x17e02f807500f2 0xbda03cc4fd0ff1 0x17c2ba82ad10ce)) (q (w 0x15da03ec63f00ea 0x13dc3fc81430ab6 0x8b4029807d041a 0x1d402f8575055a) (w 0xac420981d080fb 0x1b9c31f807d00ea 0x1f40ea86e680fb 0x1f603a805f0aea)))) (q (q (q (w 0x1d6a05fc2530fa1 0x135a062c4e5094e 0x104c164839b05b6 0x64c27b83ed0822) (w 0x1f41fb82c1030a 0x3be02f857500ea 0x1d403e83f706d1 0x14154857c829f)) (q (w 0x15d40298813058a 0x10c20b0c07500be 0x1344062816109fa 0x1f432e82c1094e) (w 0x15dc116812f038e 0x49c44785d300a6 0x1d402f85750c3e 0x1e427b40c5829e))) (q (q (w 0x8b40e384410c22 0x15d444780530aee 0x135c0a7807500be 0x58203cc07d018a) (w 0x1e4119879301de 0x19741fb82c1018a 0x4bc0e3813f00fa 0x187c09385d300a6)) (q (w 0x53c03a805f0aea 0x134c20887c280f3 0x187c44780790d5a 0x1f402f857500ea) (w 0xe940224079829e 0xb040298141017e 0x15d403e814f0cba 0x11603c807500be)))))) (q (q (q (q (q (w 0x85a02fc4c30af9 0x114142827103ea 0x1d4029857700ea 0xb2203ac507008b) (w 0x18443ce407987da 0x4542a9407d8516 0x11418a40bf8a82 0x3be0228530818b)) (q (w 0xa8206ac04501a9 0x11414d4115808a 0x53e022840c825f 0x13320b0c0450811) (w 0x11414e4193808a 0x71e0228600834f 0x195a0e8c0450ebd 0x1143d041e1808a))) (q (q (w 0x83602287b883d7 0x1af210bc0450f35 0x11418e4221808a 0x9be022853e8467) (w 0x16208cc0450231 0x1140894059808a 0x15e4355857e808b 0x93c3bd81668227)) (q (w 0x93e25c807482cf 0x1d213cc65900e9 0x11dc03a428b8982 0x7240a0429b8c32) (w 0x6b437841c9839e 0x9b613687f8835b 0x15ca14ec4790ae9 0x40a150c5bf07f2)))) (q (q (q (w 0xa3a04bc09701ea 0x4f412140f582e6 0xe94459843482e7 0x3d422642438afa) (w 0x7d442840f585da 0x12a443484990802 0xa3e1b384bb0942 0x15f425d85eb00e9)) (q (w 0x4f4434883f0553 0x136417680f5089a 0x4f62be8243051e 0x4f40bb84310551) (w 0x11a4438413d8002 0x42f5824e8487 0x50412181bc851f 0x1d446a8173049a))) (q (q (w 0xe9414785bb057a 0x17ac1da83bb077e 0x6f609e800109a6 0x5042eb87290ac9) (w 0x15fc0a7816107ca 0xe942bc825904a6 0x6f609e83bb037a 0xe1c2c683030e65)) (q (w 0xeec1e181bd020e 0x1e240a341bd827a 0x41c1c382af0566 0x51e1dd83c3077e) (w 0x2520b9c17310d1 0x17ac0de817311aa 0x15143d285668487 0x53c0b0833907ca))))) (q (q (q (q (w 0x175a126c59d0b32 0x5841f285650f4a 0x8cc2ba4253829e 0x128426c80f504b3) (w 0x7d4129838d0936 0x90c46a83a5049a 0xeec0de814702e6 0x94c2bf40f5827a)) (q (w 0x51c08387ca828f 0xfec31580c4828f 0x8a40a383870afe 0x207c22181770d82) (w 0xeec07a8431086a 0x3d61d2813d0786 0x23209ec3ed0f5d 0x1ecc15340dd81ba))) (q (q (w 0xd044074147824e 0x49c0a387ef07de 0x51e4148418824f 0x1dda0b9c3570ded) (w 0x6f63a9817783ba 0x21c408783510f2d 0x119409f84af057a 0xd82114c1070c92)) (q (w 0x62c324846510e2 0x6f402f84a1020e 0x41c32484650316 0xb9c12e84f68317) (w 0x1194438828905da 0x9720dec13f0d1a 0xdf409e82bd05da 0x19ec3d8413d87a2)))) (q (q (q (w 0x41c32483608487 0x16ac15282ca849b 0x9341a383590da2 0x202403a82430576) (w 0x4f427b81950922 0x4fc0c5868d037a 0x192430c84bd08ca 0xa241b0413d820e)) (q (w 0x62e08381390506 0x4e609e81070271 0x23e4290889d06c1 0x4fc27b868d070a) (w 0xfcc1b04243820e 0x1d4c18882290486 0x192423281770522 0x41c09e818b0272))) (q (q (w 0x1e4431887d48273 0x196404a413d820e 0x43c0ee81e710da 0x119425e813907ee) (w 0x87c2228172821f 0xfdc087877708ca 0x43e09c813d0272 0x129c33d82490895)) (q (w 0xa2423283f109ee 0x53c0c485ba827b 0x6e40e585750eda 0x133c12486d50662) (w 0x43c09d8215074a 0x5ce23284f7094e 0x15f20bbc7630359 0x5de18c817703de)))))))) (q (q (q (q (q (q (q (w 0x4ec43681cb0a11 0x20c40d6805e8317 0x1ec18c818b02ee 0x13dc25084a702e6) (w 0xa2423284bd042a 0xc6413c4173827a 0x1394381417780f6 0xfdc30c84bd02ee)) (q (w 0x58405a417782e6 0xe943b983c90afa 0x5cc1f183f502ee 0x6f405ac10f027a) (w 0x5ce3a8874a827b 0x11420bbc4650e92 0x1c6404a85ab046a 0x130a0c5c39f0166))) (q (q (w 0xa240bb84f70942 0x62c2be41ad88ca 0x4f407384bd035a 0x2d409f84af06f2) (w 0x1194144817709ee 0x1c642d980748317 0xde40c5805f0c32 0x5dc27b84a1095e)) (q (w 0x39c23284bd027e 0x17e09e80b50512 0x169a03ac1890b85 0x6e403a828d0312) (w 0x17c42383110aea 0x17e05a810f01ce 0x12bc15e85dd09ed 0x1d62328753027e)))) (q (q (q (w 0x2d62e9871f0afd 0x15f405a88d90afd 0x13dc1bb8074816b 0x34c05a814b073e) (w 0x236c131812d01be 0xfdc14181db0c92 0x119409d813f042a 0x5141cf407580be)) (q (w 0x7d430c821881bf 0xf2c2ea80de81cf 0x21c1a880e70166 0x119409a81dd0926) (w 0x21e03a805f097a 0x37e3ae802b01bd 0x19ec06f80b301cd 0x1be418884930922))) (q (q (w 0x119404383bd0102 0x4fc1308619097a 0x20603a813b042a 0xcc411086830ae5) (w 0x21e0b0814f119e 0x21c1d3838b0541 0x15f430c816508a2 0x37e25e8232810f)) (q (w 0x13f406840e78aea 0x21642498087068e 0x43c23281cb102a 0x39c040807500be) (w 0x20610a80750252 0x21e03a84bd0129 0x7f42d582210ad5 0x11dc14e81cb0926))))) (q (q (q (q (w 0x17c0878465010e 0x1d410a808102fe 0x21e13b85648103 0x17c03a8619034e) (w 0x1d410a817f021e 0x64a068c0750af2 0x48c0d340e7886e 0x25630c809508ee)) (q (w 0x15a417081eb0b49 0xb8402285be8247 0x48c04a8235114e 0x17c08784bd042a) (w 0x116068808100ea 0x2d2040c1cb04b1 0x15602a819d02ba 0x15204ac1850a45))) (q (q (w 0x8cc2ba8095100e 0x79c1a3833d0ba6 0xc442498331008a 0x17c25e84650102) (w 0xa6c3e6807a808b 0x11403a84bd02ae 0x11942488493042a 0x12f404084bd04b2)) (q (w 0x1560dd8776808b 0x20c4465801d04f1 0x1d241e581730ea2 0xd841f984e90002) (w 0x15408384ed0e9a 0x7740268092803b 0x5040f188b680ab 0xf2c013801d00aa)))) (q (q (q (w 0x41c3bb83870e92 0x9c1a6401d87e6 0x1560f283cb057a 0x9ea02fc1e50bb9) (w 0x203415580eb04fe 0xba03ac37d0706 0xf2c15e8055004e 0x7942bf810d00ea)) (q (w 0x4e408385c900be 0xd84029857707ee 0x1560bc80ea805f 0x41c01782850e55) (w 0x7600e802e80bf 0xaaa03ac8010599 0x15dc09c8075101a 0x14c1fb828500be))) (q (q (w 0x760178107003a 0x194c02980c50aed 0x18b40a0401d803a 0x17e23980c4805f) (w 0xfc41c383f10039 0x203c3e9857c803b 0x1844084856506aa 0x741f1810707da)) (q (w 0x1ee086857e80eb 0x10ca00ec01d00ea 0x1d9c116855b0286 0x17417482df05d6) (w 0x4fc30886d1052e 0xfb41f4801d020e 0x7e402985770b92 0xbac2cb80fa80bb)))))) (q (q (q (q (q (w 0x7e400e81070052 0xa5c2e4840f00ba 0x17241f681f90c22 0x97c00e4029803a) (w 0xa1c07e401d8052 0xcc0c281410156 0x6e060801a8053 0xce3bb80630011)) (q (w 0x42ba847d049d 0x17604f88a90b02 0x160a031c09f06e5 0x207c3da81430c46) (w 0x10ac08c85850002 0x15e40df805d00c6 0x22a42ba854100a6 0x18da02ec05b013e))) (q (q (w 0x11bc12740758422 0x1e642c080750b06 0x117c00480010d66 0x1d604f8063072a) (w 0x1d3c11683530221 0x105c1a480bf0306 0xde41bb869d0b06 0x14c2bc800100ea)) (q (w 0x18c1ca845f017a 0x1b5c40f4075813e 0x12c42c085850103 0x20435840958972) (w 0x161408882448103 0x15e400085830102 0x14c1c3857f0856 0xae41bc8095017a)))) (q (q (q (w 0x206031839500ea 0xcc407f81eb0ac9 0xcbc1968035007e 0x241cc805d026e) (w 0x15fc04f839508be 0x2f40298075070e 0x176031837706f6 0xe6402e834b10a5)) (q (w 0x18c1ca845f0012 0x27c1b88081013e 0x18e20e838680bb 0x4400c800303d9) (w 0xdbc15d805d018e 0x47c07f4019813e 0x15dc145858080eb 0x20600083fd00ba))) (q (q (w 0x1eec12a861b0225 0x2e429140958ca6 0x57c4548041012a 0x1f8c00b816d0186) (w 0x204469881f085e 0xe641ca805d013e 0x27c45440178032 0x10600c83990ff6)) (q (w 0x206194853905fd 0x206040833b03d9 0x44061821300dd 0x17404f80410102) (w 0x5c00c8399072a 0xd1c33680ee8023 0x441cc81630e8a 0x10600c801700ba))))) (q (q (q (q (w 0x64008839902c5 0x102c069841880df 0x10403786b306ee 0x30c00b8019072a) (w 0x27c02e80110006 0x18943a283088083 0xde4134841901a6 0xd0435983470d5e)) (q (w 0x10403587f5065a 0x5c00880030186 0x17400c83950732 0x18b40144011813e) (w 0x14c38c8697007a 0x1ac008811f0006 0xe5c1db85e0802f 0x5e03580170033))) (q (q (w 0x1604014c21d0aed 0x17c2e0404191aa 0x14c46a80290b36 0x76c01b81488053) (w 0x65c0ec80fd020a 0x1b3c15880cd101a 0x30c0938285023e 0x1760298003018e)) (q (w 0x2cc38c80010051 0x4406180170aea 0x5e0298003018e 0x20340a080550d95) (w 0x1d413e828109ea 0x84415e80ad01fa 0xfc17e8035002e 0x31c061811f00ba)))) (q (q (q (w 0x17d200bc0530006 0xa6025811f10de 0x175401480370031 0xe5c06780db01b2) (w 0xc06180c7002e 0xa1404e401780a6 0x33c1e0811f0e92 0x14c00180c3018e)) (q (w 0xa60d780ea8033 0x30c06b811f035d 0x1b3a01ac0530006 0x35c01a803f841e) (w 0xd602980030186 0xd407580491019 0x14c00180c3023e 0x1d9402040358032))) (q (q (w 0x12608f86be8083 0x10e02580430205 0x5f402180410579 0x47c05980530346) (w 0x15d403988b5106a 0x5040f981cd107e 0x31c15581b90092 0x33400c8017023e)) (q (w 0x30c01a80ad0156 0xd614280530006 0x83c07b880d0051 0x1492014c11f0502) (w 0x22d42ba81b31002 0xd401b803d01de 0xc02980c3002e 0x30c12d8744802f))))))) (q (q (q (q (q (q (w 0x1b3c00b80530006 0x30c00c80350052 0x181200bc0530006 0x203200cc11f04ae) (w 0x6600c803f048e 0xc061811f002e 0xaec1b8401780a6 0xd605580fc8053)) (q (w 0x35201bc00104dd 0x2004017403f8002 0x23ea017c11f015e 0x1dcc008c7190022) (w 0x10e03c84168083 0x21a2024c0bf0af1 0xe94073404b8642 0x1a9c0ba80e480ab))) (q (q (w 0x17605483bd0242 0x1fba02fc5eb01dd 0x4840a38067079a 0x203c1f6841a80cf) (w 0x1be000811480d7 0x69a039c001025d 0x434140758002 0x206000821a80f3)) (q (w 0x832005c0010015 0x410b40958002 0x2be000814c813f 0x5a000c001053d) (w 0x8f40854017800e 0x2ce083836103f2 0x1d205ac47f01dd 0x6e40374075845a)))) (q (q (q (w 0x18ac14288ec80df 0x2e60e981b500d2 0x19644768151041d 0xb435d40c18c56) (w 0x1a4064815b02a2 0x2e41fe81d30182 0x41c1c3858d00f6 0xb614e80c90806)) (q (w 0x100c2c681070031 0x11cc01785748033 0x100c2c680190b06 0x11f40e840199022) (w 0x2e625880ee805f 0xb0a060c2011031 0x78c46340c384fe 0x3261da824a818f))) (q (q (w 0x33605d801f0111 0x3ba068c6750aed 0x14c2bb8629005a 0x16343948732805b) (w 0x34c47182dc81a7 0x41c016858d021a 0x41c2c8402d8806 0x4342c682d9021a)) (q (w 0x100c2c687290806 0x19cc47540d3821a 0x1e942c640d580a6 0x96206bc10d0806) (w 0x15dc0698563096e 0x100c2a8802d00a6 0xa74402855881b7 0x504169816b08ee))))) (q (q (q (q (w 0x35c06d827d0546 0x43406980d5005a 0x3ba016c4030b1a 0x1aa42f340d38c52) (w 0x41c035834f06aa 0x21341f8805680d7 0xabc0e681410416 0x424142861d0562)) (q (w 0xb42bf810700d6 0x41c39486ba80af 0x19bc041803681ab 0x35402b802d00a6) (w 0x80c1194037831a 0x7640c681410b22 0xb4083803703be 0x1b1a016c0570aea))) (q (q (w 0xde1dc86a90c22 0x41c01b82c70831 0x9aa016c02d00f6 0x42408387ef07de) (w 0x3ba01bc02d0b1a 0xeec2c284b7116a 0x49c01b84190ec2 0x15d401681090b1a)) (q (w 0x14c2bb810700ae 0x10743b187ee805b 0x106201bc3bd0832 0xb401b83bd003a) (w 0x5c004401d820e 0x1d2201bc0bb002f 0x95c44f40578782 0xaca03dc02d020e)))) (q (q (q (w 0x1ee03d810703b2 0xb403d87ff0281 0x944157827f00f7 0x1ee083802d00f6) (w 0x20e016801d0356 0x172401680b7002d 0xaaa00bc01d00f6 0x35612b80e102e2)) (q (w 0x1440d287570d1d 0x2405180d50282 0x41401881a1002e 0x172401681070202) (w 0xa14041801d00f6 0xc600e807b0b92 0x8e1e080bb0045 0x1d241e082e50741))) (q (q (w 0x7403d85c9005a 0x38a028c0170062 0x41c00b805100ae 0x7403d85c9005a) (w 0x8c3a440178062 0x1ec2e48031020e 0x5e0168017003a 0x3a41d0800f0055)) (q (w 0xf0c12d85cb006e 0xb400b80a9020e 0x3e00e807b0b92 0x34a00bc01d0afd) (w 0x640298577001e 0x22a007c07b002e 0x15d200bc0910626 0xb3c17840198d02)))))) (q (q (q (q (q (w 0x13c02682bd0282 0x7c286808c803b 0x10743bb402b820e 0x18c00781070056) (w 0x18a015c00f020e 0x8a016c00f020e 0x8e20f87ef01f2 0x3a407180ad0039)) (q (w 0x8c3bb801f019a 0x41c015802d0176 0x10741b0401d801e 0x760078107003a) (w 0x24c0dc805b0955 0x7c04680650aea 0xd842ea804f020e 0x741de800f0eee))) (q (q (w 0x42c0c68048803b 0x74015c3870047 0x1fbc20c401d801e 0x1243bb81f9077a) (w 0x74175800f020e 0xe1c0c6810a805b 0x7e007802d003e 0x2342011c00f0045)) (q (w 0xb60da81b702de 0x10643f783710739 0x2ec0718005015a 0x7c0838023077a) (w 0xc405884188063 0x2ec1de808901c6 0x7c00281070046 0x1bac01482bc8047)))) (q (q (q (w 0x38c0568005044e 0xe1c00f81070176 0x16007802306c2 0x5040e780010ae9) (w 0xe1c08380e10156 0x1604259877706c2 0x5bc0a040018b0a 0x5c0ca80010412)) (q (w 0x7c083801505ae 0xf2c2ea83c30176 0x1ddc1c38005076e 0x6007801d0046) (w 0x8c1c380bb0745 0x140008013001e 0xf442ea8313012e 0x8c1c38361000a))) (q (q (w 0x3c0838003003a 0xe083841c8003 0x312002c6b906bd 0x7e40fb858308e2) (w 0x3c035857b0092 0x2f42fb80048027 0xef40fb80130aee 0x41c035804903f2)) (q (w 0x7ec1b84005801e 0x4e15d830f0626 0x4e00980a306e1 0x15ec19882bf07fd) (w 0x41c00983a2802b 0xe1c2ea83b706c2 0x6e42144013801e 0x8d413880f100e6))))) (q (q (q (q (w 0x33c2bb809d01fe 0x4c06c80bd016e 0x161400a8361020e 0x175418983d10786) (w 0x4e0078005070e 0x12f400bc65b01dd 0x4c1c387550aee 0x15e400a800f000a)) (q (w 0x232c0774005801e 0x1e4c2c0858308de 0xd2c1a285d50022 0x3c1c38777067e) (w 0x19c0fc4013800a 0x1400983490092 0xe0018005801e 0x1602009c0690ae9))) (q (q (w 0x28c45f401583c2 0x2a42a1839f057a 0xf04186401d816e 0x1dc23181e8803f) (w 0x66c33a85770c42 0x3c1388001020e 0x11fc168857e8047 0x15d431080d08053)) (q (w 0x8c18b82f30052 0x9c41d1857b057e 0x3b405180a10136 0x7407f8105077a) (w 0x7c15e8749009e 0x2dc0038005020e 0x1e05480150a86 0x1743f387570d4d)))) (q (q (q (w 0x41c0038777077a 0x8405b8001001e 0x1d22003c00f016e 0x3c00183610eca) (w 0x75c2ba401d802a 0x2340128784803f 0x3fc04e80f10043 0x240238005020e)) (q (w 0x1ddc1b08001000e 0x8e00e800f0006 0x72402d823f0ae9 0x32c049808d0372) (w 0x442bd8005020e 0x1c0048047002a 0x8c05587770002 0xa6007800306c2))) (q (q (w 0x94049816f01d1 0x1408380290f0a 0x40038009008e 0x3c00183610eee) (w 0xaf40cc881c8053 0x23c01280270282 0xa408b80f1011a 0x7401180ab015a)) (q (w 0xd843bb8009008e 0x400781070006 0x372001c007000a 0x41c08b810501e2) (w 0x143a4877706c2 0x1c00480470782 0xef43bb83610002 0xd8200ec00f0006))))))))) (q (q (q (q (q (q (w 0x116c37740238e92 0xd840238023062e 0x1842bd85750eee 0xaf400280330076) (w 0x1c00483b70782 0xc1de87770002 0x11c00e8021001e 0xef41b087770012)) (q (w 0x3c08380070006 0x3c01580050002 0xe05284508003 0x15f2002c65b007d) (w 0xb440c4007813e 0x760e280ee801f 0x3e0ac80c1001d 0x8600780710edd))) (q (q (w 0x5ec3b8872f08a9 0x1e2a011c1d702b2 0x162012c01100aa 0x8c42be4027916a) (w 0x11b400080068053 0x1f9441c8034800f 0x3c0e4803d008e 0x5640da86810caa)) (q (w 0x564010400f80d2 0xae44485748043 0x92018c399014d 0xce2588577046a) (w 0x260ac804b0011 0x12201ac05b0b11 0xde08380670ffa 0x142201dc06d0ae9)))) (q (q (q (w 0x31c0a081d70efe 0xf621d86270d9a 0xf41e580c9030d 0xb4434403d8876) (w 0x11e46f81590cc2 0x46a018c0310869 0xa52008c011076a 0x502025c34b00d2)) (q (w 0xacc35b8867008a 0x3bc329829d03aa 0x13e0298577097a 0x12f4028c65301dd) (w 0x15e1fe80ee80ab 0xfc4564059897a 0x2042be403f808a 0x7543fb8143004a))) (q (q (w 0x8dc01f829d0cb6 0x164027811f0aa6 0x11445683f70c52 0xfdc069402580aa) (w 0x30c099403f80aa 0x1fdc02581510282 0xfc14e865b03aa 0x1640278053004a)) (q (w 0x15d2012c055008a 0x6d42ba404f8362 0x1760ea857480b7 0x15d2031c1590ae9) (w 0x67c336406180c2 0x19e296857480cb 0x15d201cc0390ae9 0x67c28440698bf6))))) (q (q (q (q (w 0x1b619b857480d7 0x15d2038c50b0ae9 0x8ac2ba40738d8a 0x1ee42d857480ef) (w 0x212041c19f02d1 0xa4c2ba4085833e 0x22e3fb85748113 0x15d2046c26d0ae9)) (q (w 0xb42ba408f8166 0x12e0258574805b 0x15d2010c0210ae9 0x6a42ba4047808e) (w 0x2600485748123 0x15d2011c0230ae9 0x3c2ba401b8036 0x24e000857c801f))) (q (q (w 0x25e220879509b5 0x15da04ac0950125 0x15f2012c053004a 0x1a74040830b0d52) (w 0x21ec30885530d6a 0x1c421e812d0286 0x17424984950386 0xff432d8479068e)) (q (w 0x15401f802500a6 0x15dc02a83f70b0a 0x7600e802580a6 0xda01fc1250449) (w 0x12a01bc10707d6 0x25c26f404b803e 0xdc04740538792 0x17603280ee806f)))) (q (q (q (w 0x22a038c0250af1 0x4a402a804509fa 0x1ddc0378025042a 0x4a4069865b0096) (w 0x1540388025042a 0x118c36880028097 0xd1c019804300f2 0x1c4062865b07fa)) (q (w 0x854094804b00aa 0x12001c0250b0a 0x1614001810702aa 0xe06f804b00aa) (w 0x5ac029877308c1 0x1ac04284630df6 0x1621d84310106 0x12a42ad822d0c29))) (q (q (w 0x1cc21881410286 0x854002843b008a 0xe02c80550006 0x161ac801f045d) (w 0x15fa019c1f703f1 0xf82021c5850446 0x1602022c36704ce 0x15da025c05f0972)) (q (w 0x12ec18440538006 0x18c012881f0afa 0x4202ac04b00a6 0x112008c041056e) (w 0x4c210851d05e6 0x3400087770b02 0xd82006c0930976 0x40838777001e)))))) (q (q (q (q (q (w 0x3e01280030aee 0x1e2009c8cb00ad 0x18c14c8055011a 0x14c01583230b0a) (w 0x64004822d002a 0x5402980630076 0xe424680668013 0x207c3ac80090077)) (q (w 0x54031805500d2 0x18c02a87c500a6 0x1842004c053002a 0x17f420d80bf079a) (w 0x10c2bc8347000a 0x94004810700aa 0x3c308841a8083 0x1d6401d80190646))) (q (q (w 0x104031802b00d2 0x15dc000810700aa 0x32007c0030012 0x9401b858108ea) (w 0xc0048577001e 0x2403187c48013 0xc2bb8055001e 0x161425882330013)) (q (w 0x169c25c801c801b 0x174004400f804a 0x9d405785e48033 0x7040c081c704e6) (w 0xc00c88f50972 0x3e007800900ca 0xbe410280350021 0x3c2bc85830302)))) (q (q (q (w 0x254004800d004a 0x1f0427b400f8012 0x5042328627115e 0x1dfc3e381f10dfa) (w 0x4621d831901e6 0x44004802f0b01 0x3c029800d004a 0xe7c40b806c8013)) (q (w 0xac15f8190801b 0x15ec02884b90b02 0x14c004857f0b06 0x6c018800c801f) (w 0x8ec005400d80c6 0xc1d685270bca 0x1bbc22e82390382 0x12e410281670aa6))) (q (q (w 0x604013858501de 0x160c2bf8333001e 0x18ac02980710af6 0x184016400b8012) (w 0x20940238869001a 0x12c031800901ea 0x3e2588584801b 0x34029401180a2)) (q (w 0x1bc048400d8022 0x2400680198042 0x2094434822d0532 0x14425d857d0776) (w 0x14c031800b0022 0x21c103400d8096 0x44006803f00e2 0xad420c401b8016))))) (q (q (q (q (w 0x15ea00ec3bb02a6 0x140429b82bf063e 0x2441a84bb0afa 0x4c40ff82f500fe) (w 0xeec3be801b003a 0x2401284bb0afa 0x14c00880510096 0x2e2c1800b001a)) (q (w 0x1e00580070b05 0x134050809901f9 0x5040c7807700f6 0x8c02d80390482) (w 0x22400f8823009e 0x15dc0bd85850012 0x12c405a80070006 0x15fc004857b0b0a))) (q (q (w 0x2e003801303ee 0x208c03182650115 0xc0128577003e 0x3c077400d800e) (w 0x15ec006800f88fe 0x2c006c0130012 0x15ec23f80b88017 0x32008c5850012)) (q (w 0x82005c00b023a 0xc2bb8009017a 0x6e19a8029001b 0x15ec2c281f70afe) (w 0x1c00585410012 0x2400c401d8026 0x15dc03180250af2 0x15e400e81110006)))) (q (q (q (w 0x4401280130016 0x66095807c8017 0x208a00ec2230afe 0x7e003801f00ea) (w 0x161400f801b0a81 0x242bd80030aee 0x1594009857904ee 0x5a00dc0250016)) (q (w 0x15fc00c800d096a 0x4c00380090036 0x340888220801b 0x9400585650af2) (w 0xcc3bb400b8022 0x1614003801d001b 0x122008c00b004a 0x1c0128387000a))) (q (q (w 0x240114005820e 0x14008800d000e 0xc0128577000e 0x15ec007800b0002) (w 0x1a42bb40018012 0xe003843b0006 0x150441a81bf047d 0x942bc8007007a)) (w 0x5400180090af6 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h79 h95 h97 h109 h119 h123 h125 h126 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2386676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1316 82),(R u63 Z2399 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z389,Z1540,Z2859,Z389⟩,⟨Z720,Z1905,(R u63 Z3241 63),Z720⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u98 Z2158 98),(R (R Z3975 u15 15) u79 79),(R u53 (R u29 Z1038 29) 53)⟩⟩,⟨⟨Z175,Z1381,(R u57 (R u53 Z2499 53) 57),Z175⟩,⟨(R u65 Z449 65),(R Z1631 u160 160),Z2965,(R u65 Z449 65)⟩,⟨Z816,Z1985,Z3488,Z816⟩,⟨(R Z1151 u151 151),(R (R Z2221 u111 111) u123 123),Z4067,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1423,Z2681,(R u65 Z239 65)⟩,⟨Z558,Z1752,(R u63 Z3036 63),Z558⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2042,(R (R Z3897 u15 15) u79 79),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1191,Z2258,Z4154,Z1191⟩⟩,⟨⟨Z329,Z1442,(R (R Z2779 u50 50) u62 62),Z329⟩,⟨Z612,(R u98 Z1827 98),(R Z3123 u128 128),Z612⟩,⟨(R Z965 u81 81),Z2063,Z3936,(R Z965 u81 81)⟩,⟨Z1226,(R (R (R u45 Z2302 45) u61 61) u173 173),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1325 82),(R Z2458 u176 176),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z399,(R u126 Z1546 126),Z2898,Z399⟩,⟨Z788,(R u98 Z1936 98),(R u63 Z3245 63),Z788⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2170,Z4019,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z187,(R (R Z1392 u95 95) u123 123),(R Z2619 u179 179),Z187⟩,⟨Z486,Z1649,(R u126 Z3004 126),Z486⟩,⟨Z820,(R Z2007 u119 119),Z3500,Z820⟩,⟨Z1156,Z2230,Z4075,Z1156⟩⟩,⟨⟨Z281,Z1427,Z2692,Z281⟩,⟨Z565,Z1778,(R Z3092 u188 188),Z565⟩,⟨Z936,Z2046,Z3906,Z936⟩,⟨Z1211,Z2265,Z1211,Z1211⟩⟩,⟨⟨Z336,(R (R (R u29 Z1469 29) u61 61) u157 157),(R u126 Z2799 126),Z336⟩,⟨Z616,(R u98 Z1837 98),(R u126 (R u125 Z3211 125) 126),Z616⟩,⟨(R u82 Z997 82),(R u57 (R u45 Z2083 45) 57),Z3946,(R u82 Z997 82)⟩,⟨Z1230,(R u126 Z2367 126),Z1230,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1332 82),Z2474,(R u65 Z125 65)⟩,⟨Z404,(R u63 (R u29 Z1566 29) 63),(R (R Z2907 u119 119) u128 128),Z404⟩,⟨Z792,(R u98 Z1943 98),(R u63 Z3270 63),Z792⟩,⟨(R u82 Z1108 82),(R Z2195 u171 171),Z4030,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1399,(R (R (R Z2642 u113 113) u119 119) u123 123),(R u65 Z225 65)⟩,⟨(R Z510 u66 66),(R (R Z1656 u95 95) u128 128),(R u63 (R u57 Z3019 57) 63),(R Z510 u66 66)⟩,⟨(R Z824 u79 79),Z2011,Z3633,(R Z824 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2242,Z4110,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z293,Z1432,(R Z2699 u114 114),Z293⟩,⟨Z596,Z1789,Z3112,Z596⟩,⟨Z950,Z2053,Z3918,Z950⟩,⟨Z1215,Z2269,Z1215,Z1215⟩⟩,⟨⟨(R Z348 u79 79),Z1500,(R u63 Z2814 63),(R Z348 u79 79)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1850,(R u126 Z3221 126),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1008 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3957,(R u82 Z1008 82)⟩,⟨Z1235,(R u126 Z2371 126),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1364 u155 155),(R (R Z2484 u111 111) u128 128),(R u65 Z129 65)⟩,⟨(R u65 Z440 65),(R Z1627 u160 160),(R (R (R u57 Z2933 57) u61 61) u185 185),(R u65 Z440 65)⟩,⟨Z796,Z1958,(R u63 Z3274 63),Z796⟩,⟨(R u82 Z1115 82),Z2211,Z4041,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1410,Z2652,(R u65 Z232 65)⟩,⟨Z546,(R u98 Z1736 98),(R u63 (R u57 Z3029 57) 63),Z546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2031,Z3866,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2254,Z4122,Z1182⟩⟩,⟨⟨(R Z298 u66 66),Z1438,(R (R (R u53 Z2726 53) u61 61) u181 181),(R Z298 u66 66)⟩,⟨Z600,(R Z1794 u97 97),(R (R Z3119 u123 123) u128 128),Z600⟩,⟨Z961,Z2057,Z3928,Z961⟩,⟨Z1222,(R u45 Z2294 45),Z1222,Z1222⟩⟩,⟨⟨Z353,(R u29 Z1506 29),(R u63 (R u53 Z2821 53) 63),Z353⟩,⟨Z715,(R u45 Z1867 45),(R u63 Z3233 63),Z715⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),(R (R Z3966 u15 15) u79 79),(R u82 Z1012 82)⟩,⟨Z1264,(R u63 (R u45 Z2385 45) 63),Z1264,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),Z2435,(R u65 Z24 65)⟩,⟨Z393,(R u126 Z1541 126),Z2869,Z393⟩,⟨Z721,(R u34 Z1911 34),(R u63 Z3242 63),Z721⟩,⟨(R u53 (R u29 Z1043 29) 53),(R u98 Z2161 98),(R (R Z3977 u15 15) u79 79),(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨Z176,(R Z1388 u95 95),Z2594,Z176⟩,⟨(R u65 Z450 65),Z1643,(R u57 Z2968 57),(R u65 Z450 65)⟩,⟨Z817,Z1991,Z3489,Z817⟩,⟨(R Z1153 u151 151),(R (R Z2222 u111 111) u123 123),Z4068,(R Z1153 u151 151)⟩⟩,⟨⟨Z244,Z1424,Z2682,Z244⟩,⟨(R Z559 u79 79),Z1763,(R u63 Z3037 63),(R Z559 u79 79)⟩,⟨Z917,Z2043,Z3900,Z917⟩,⟨Z1192,Z2259,Z4156,Z1192⟩⟩,⟨⟨Z330,Z1444,(R u126 Z2793 126),Z330⟩,⟨Z613,(R u98 Z1828 98),(R u126 (R u125 Z3208 125) 126),Z613⟩,⟨(R Z966 u81 81),Z2064,Z3938,(R Z966 u81 81)⟩,⟨Z1227,Z2329,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1328 82),(R Z2459 u176 176),(R u1 Z100 1)⟩,⟨Z400,(R u63 (R u29 Z1557 29) 63),Z2901,Z400⟩,⟨Z789,(R u98 Z1937 98),(R u63 Z3246 63),Z789⟩,⟨Z1076,Z2174,Z4022,Z1076⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1393 u95 95) u123 123),(R Z2620 u179 179),(R Z190 u66 66)⟩,⟨Z497,(R Z1653 u95 95),Z3007,Z497⟩,⟨Z821,(R (R Z2008 u111 111) u119 119),Z3506,Z821⟩,⟨Z1158,Z2233,Z4077,Z1158⟩⟩,⟨⟨Z282,Z1428,Z2693,Z282⟩,⟨Z593,Z1779,(R Z3093 u188 188),Z593⟩,⟨(R Z938 u17 17),Z2047,Z3909,(R Z938 u17 17)⟩,⟨Z1212,Z2266,Z1212,Z1212⟩⟩,⟨⟨Z342,(R (R (R u29 Z1470 29) u61 61) u157 157),(R (R Z2802 u114 114) u117 117),Z342⟩,⟨Z617,(R u98 Z1838 98),(R u126 (R u125 Z3212 125) 126),Z617⟩,⟨(R u82 Z998 82),Z2094,Z3949,(R u82 Z998 82)⟩,⟨Z1231,Z2368,Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1337,Z2476,(R u65 Z126 65)⟩,⟨Z405,(R u63 (R u29 Z1568 29) 63),(R (R Z2909 u119 119) u128 128),Z405⟩,⟨Z793,(R u98 Z1944 98),(R u63 Z3271 63),Z793⟩,⟨(R u82 Z1109 82),(R Z2196 u171 171),Z4035,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1400,(R (R Z2644 u113 113) u123 123),(R u65 Z226 65)⟩,⟨Z512,(R (R Z1657 u95 95) u128 128),(R u63 Z3023 63),Z512⟩,⟨(R Z825 u79 79),Z2019,Z3641,(R Z825 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2250,Z4112,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z294 u66 66),Z1433,(R (R (R u53 Z2721 53) u61 61) u181 181),(R Z294 u66 66)⟩,⟨Z597,Z1790,Z3113,Z597⟩,⟨Z951,Z2054,(R (R Z3919 u15 15) u79 79),Z951⟩,⟨Z1216,Z2270,Z1216,Z1216⟩⟩,⟨⟨(R Z350 u79 79),(R u29 Z1501 29),(R u63 Z2815 63),(R Z350 u79 79)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1852,(R u126 Z3222 126),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1009 82),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3959,(R u82 Z1009 82)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R u126 Z2374 126),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1366 u155 155),(R (R Z2485 u111 111) u128 128),(R u65 Z130 65)⟩,⟨(R u65 Z443 65),(R Z1628 u160 160),(R (R (R u57 Z2934 57) u61 61) u185 185),(R u65 Z443 65)⟩,⟨Z797,(R Z1979 u167 167),Z3317,Z797⟩,⟨(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z4044,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1411,Z2678,(R u65 Z233 65)⟩,⟨Z547,(R u98 Z1739 98),(R u63 (R u57 Z3030 57) 63),Z547⟩,⟨(R u82 Z906 82),Z2039,Z3868,(R u82 Z906 82)⟩,⟨Z1185,Z2255,Z4135,Z1185⟩⟩,⟨⟨Z300,Z1439,Z2753,Z300⟩,⟨Z601,(R Z1795 u97 97),(R (R Z3120 u123 123) u128 128),Z601⟩,⟨Z962,Z2058,Z3929,Z962⟩,⟨Z1223,(R (R (R u45 Z2297 45) u61 61) u173 173),Z1223,Z1223⟩⟩,⟨⟨Z382,(R u29 Z1508 29),(R u63 Z2823 63),Z382⟩,⟨Z716,(R u53 (R u45 Z1872 45) 53),(R u63 Z3234 63),Z716⟩,⟨Z1021,(R u98 Z2152 98),(R (R Z3969 u15 15) u79 79),Z1021⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u63 Z2390 63),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1322 82),Z2450,(R u65 Z25 65)⟩,⟨Z395,(R u126 Z1542 126),Z2874,Z395⟩,⟨Z723,(R Z1929 u166 166),(R u63 Z3243 63),Z723⟩,⟨Z1052,(R u98 Z2163 98),(R (R Z3979 u15 15) u79 79),Z1052⟩⟩,⟨⟨Z184,(R (R Z1389 u95 95) u123 123),(R Z2615 u179 179),Z184⟩,⟨(R u65 Z452 65),Z1644,(R u57 Z2969 57),(R u65 Z452 65)⟩,⟨Z818,(R (R Z2005 u111 111) u119 119),Z3496,Z818⟩,⟨(R Z1154 u151 151),Z2223,Z4070,(R Z1154 u151 151)⟩⟩,⟨⟨Z263,Z1425,Z2690,Z263⟩,⟨(R Z560 u79 79),Z1765,Z3071,(R Z560 u79 79)⟩,⟨Z924,Z2044,Z3901,Z924⟩,⟨Z1202,Z2261,Z4163,Z1202⟩⟩,⟨⟨Z332,Z1446,(R u126 Z2794 126),Z332⟩,⟨Z614,(R u98 Z1829 98),(R u126 (R u125 Z3209 125) 126),Z614⟩,⟨(R Z967 u81 81),(R u57 (R u45 Z2070 45) 57),(R (R Z3940 u15 15) u79 79),(R Z967 u81 81)⟩,⟨Z1228,(R u45 Z2333 45),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1329 82),(R Z2460 u176 176),(R u65 Z117 65)⟩,⟨Z401,(R u63 Z1560 63),Z2904,Z401⟩,⟨Z790,(R u98 Z1938 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z790⟩,⟨(R u82 Z1103 82),(R Z2191 u171 171),Z4025,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1394,Z2630,(R Z191 u66 66)⟩,⟨Z498,(R (R Z1654 u95 95) u128 128),(R u126 Z3010 126),Z498⟩,⟨Z822,(R (R Z2009 u111 111) u119 119),Z3613,Z822⟩,⟨Z1161,Z2236,Z4105,Z1161⟩⟩,⟨⟨Z287,Z1429,(R Z2696 u114 114),Z287⟩,⟨Z594,Z1780,(R Z3096 u188 188),Z594⟩,⟨(R Z941 u17 17),Z2051,Z3914,(R Z941 u17 17)⟩,⟨Z1213,Z2267,Z1213,Z1213⟩⟩,⟨⟨Z345,(R (R (R u29 Z1471 29) u61 61) u157 157),(R u63 (R u53 Z2808 53) 63),Z345⟩,⟨Z618,(R u98 Z1839 98),(R u126 (R u125 Z3213 125) 126),Z618⟩,⟨(R u82 Z1000 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3952,(R u82 Z1000 82)⟩,⟨Z1232,(R u126 Z2369 126),Z1232,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1341,Z2479,(R u65 Z127 65)⟩,⟨(R u65 Z434 65),(R u63 Z1571 63),(R (R Z2910 u119 119) u128 128),(R u65 Z434 65)⟩,⟨Z794,(R u98 Z1948 98),(R u63 Z3272 63),Z794⟩,⟨(R u82 Z1113 82),Z2200,Z4038,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1401,(R (R (R Z2646 u113 113) u119 119) u123 123),(R u65 Z227 65)⟩,⟨Z522,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3024 63),Z522⟩,⟨(R Z827 u79 79),Z2020,Z3810,(R Z827 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2252,Z4115,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1436,(R (R (R u53 Z2722 53) u61 61) u181 181),(R Z295 u66 66)⟩,⟨Z598,Z1791,Z3117,Z598⟩,⟨Z952,Z2055,Z3923,Z952⟩,⟨Z1217,Z2271,Z1217,Z1217⟩⟩,⟨⟨(R Z351 u79 79),(R u29 Z1502 29),(R u63 (R u53 Z2817 53) 63),(R Z351 u79 79)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u45 Z1854 45),(R u126 Z3223 126),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),(R (R Z3963 u15 15) u79 79),(R u82 Z1010 82)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u126 Z2375 126),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩⟩,⟨⟨⟨Z139,(R Z1367 u155 155),(R (R Z2486 u111 111) u128 128),Z139⟩,⟨(R u65 Z446 65),(R Z1629 u160 160),(R (R (R u57 Z2935 57) u61 61) u185 185),(R u65 Z446 65)⟩,⟨Z814,(R Z1982 u167 167),Z3318,Z814⟩,⟨Z1126,(R Z2218 u111 111),Z4046,Z1126⟩⟩,⟨⟨(R u65 Z237 65),Z1413,Z2679,(R u65 Z237 65)⟩,⟨Z548,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u57 Z3031 57) 63),Z548⟩,⟨(R u82 Z907 82),Z2040,Z3895,(R u82 Z907 82)⟩,⟨Z1188,Z2256,Z4137,Z1188⟩⟩,⟨⟨Z307,Z1440,(R u53 Z2756 53),Z307⟩,⟨Z606,(R Z1796 u97 97),(R Z3121 u123 123),Z606⟩,⟨Z963,Z2059,Z3931,Z963⟩,⟨Z1224,(R (R (R u45 Z2299 45) u61 61) u173 173),Z1224,Z1224⟩⟩,⟨⟨Z387,Z1538,(R u63 Z2824 63),Z387⟩,⟨Z718,Z1882,(R u63 Z3235 63),Z718⟩,⟨Z1023,(R u98 Z2154 98),(R (R Z3970 u15 15) u79 79),Z1023⟩,⟨Z1288,(R u63 (R u45 Z2394 45) 63),Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1323 82),(R Z2456 u176 176),(R u65 Z28 65)⟩,⟨Z397,(R u126 Z1545 126),Z2897,Z397⟩,⟨Z777,(R u98 Z1932 98),(R u63 Z3244 63),Z777⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2166,Z4017,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z185,(R (R Z1390 u95 95) u123 123),(R Z2616 u179 179),Z185⟩,⟨Z471,Z1646,(R u126 Z3003 126),Z471⟩,⟨Z819,(R Z2006 u111 111),Z3498,Z819⟩,⟨(R Z1155 u151 151),Z2229,Z4073,(R Z1155 u151 151)⟩⟩,⟨⟨Z275,Z1426,Z2691,Z275⟩,⟨(R Z564 u79 79),Z1777,Z3081,(R Z564 u79 79)⟩,⟨Z935,Z2045,Z3903,Z935⟩,⟨Z1210,Z2262,Z1210,Z1210⟩⟩,⟨⟨Z333,(R u29 Z1464 29),Z2795,Z333⟩,⟨Z615,(R u98 Z1836 98),(R u126 (R u125 Z3210 125) 126),Z615⟩,⟨(R u18 Z972 18),(R u57 (R u45 Z2076 45) 57),Z3944,(R u18 Z972 18)⟩,⟨Z1229,(R u45 Z2338 45),Z1229,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1331 82),Z2472,(R u65 Z118 65)⟩,⟨Z403,(R u63 Z1562 63),(R (R Z2906 u119 119) u128 128),Z403⟩,⟨Z791,(R u98 Z1942 98),(R u63 Z3269 63),Z791⟩,⟨(R u82 Z1107 82),(R Z2193 u171 171),Z4028,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1395,(R (R (R Z2641 u113 113) u119 119) u123 123),(R u65 Z221 65)⟩,⟨(R Z507 u66 66),(R (R Z1655 u95 95) u128 128),(R (R Z3015 u114 114) u121 121),(R Z507 u66 66)⟩,⟨Z823,(R (R Z2010 u111 111) u119 119),Z3632,Z823⟩,⟨Z1167,Z2241,Z4108,Z1167⟩⟩,⟨⟨Z288,Z1430,(R Z2697 u114 114),Z288⟩,⟨Z595,Z1781,Z3111,Z595⟩,⟨Z948,Z2052,Z3916,Z948⟩,⟨Z1214,Z2268,Z1214,Z1214⟩⟩,⟨⟨(R Z347 u79 79),(R (R (R u29 Z1473 29) u61 61) u157 157),(R u63 Z2811 63),(R Z347 u79 79)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u98 Z1841 98),(R u126 Z3220 126),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u82 Z1007 82),(R (R Z2112 u97 97) u109 109),Z3955,(R u82 Z1007 82)⟩,⟨Z1233,Z2370,Z1233,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1363 u155 155),(R (R Z2482 u111 111) u128 128),(R u65 Z128 65)⟩,⟨(R u65 Z437 65),Z1606,(R Z2911 u128 128),(R u65 Z437 65)⟩,⟨Z795,Z1955,(R u63 Z3273 63),Z795⟩,⟨(R u82 Z1114 82),Z2205,Z4039,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1404,Z2647,(R u65 Z231 65)⟩,⟨Z542,(R u98 Z1735 98),(R u63 Z3025 63),Z542⟩,⟨(R Z828 u79 79),Z2021,Z3817,(R Z828 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2253,Z4118,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),Z1437,(R (R (R u53 Z2724 53) u61 61) u181 181),(R Z296 u66 66)⟩,⟨Z599,Z1792,(R (R Z3118 u123 123) u128 128),Z599⟩,⟨Z960,Z2056,Z3925,Z960⟩,⟨Z1218,Z2273,Z1218,Z1218⟩⟩,⟨⟨(R Z352 u79 79),(R u29 Z1503 29),(R u63 (R u53 Z2820 53) 63),(R Z352 u79 79)⟩,⟨Z703,(R u53 (R u45 Z1866 45) 53),(R (R u126 Z3229 126) u128 128),Z703⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),(R (R Z3964 u15 15) u79 79),(R u82 Z1011 82)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z2377 u109 109),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩⟩⟩,⟨⟨⟨Z172,Z1375,(R Z2487 u128 128),Z172⟩,⟨(R u65 Z447 65),(R Z1630 u160 160),(R (R (R u57 Z2938 57) u61 61) u185 185),(R u65 Z447 65)⟩,⟨Z815,(R Z1983 u167 167),Z3328,Z815⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z4048,Z1129⟩⟩,⟨⟨(R u65 Z238 65),Z1421,Z2680,(R u65 Z238 65)⟩,⟨Z554,Z1746,(R u63 Z3035 63),Z554⟩,⟨(R u82 Z910 82),Z2041,Z3896,(R u82 Z910 82)⟩,⟨Z1190,Z2257,Z4139,Z1190⟩⟩,⟨⟨Z310,Z1441,Z2769,Z310⟩,⟨Z610,(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),Z610⟩,⟨(R Z964 u81 81),Z2060,Z3934,(R Z964 u81 81)⟩,⟨Z1225,(R (R (R u45 Z2300 45) u61 61) u173 173),Z1225,Z1225⟩⟩,⟨⟨Z388,(R u126 Z1539 126),(R u63 Z2826 63),Z388⟩,⟨Z719,(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 Z3236 63),Z719⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u98 Z2157 98),(R (R Z3972 u15 15) u79 79),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R Z1311 u154 154),(R u63 (R u45 Z2396 45) 63),(R Z1311 u154 154),(R Z1311 u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
