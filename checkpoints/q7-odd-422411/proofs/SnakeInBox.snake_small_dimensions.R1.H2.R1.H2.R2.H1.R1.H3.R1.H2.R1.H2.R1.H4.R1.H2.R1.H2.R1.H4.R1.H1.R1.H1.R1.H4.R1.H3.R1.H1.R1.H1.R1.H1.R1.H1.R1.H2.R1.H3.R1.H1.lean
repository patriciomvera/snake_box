import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (lf 56628540137479) (lf 14564270279) (lf 1941613)) (node (node (lf 5301739535) (lf 113262180548666) (lf 5301739535) (lf 5301739535)) (lf 1360112928808026126) (lf 63227757764691) (lf 16712114409)) (node (node (lf 3691192343) (lf 138555109113976) (lf 3691192343) (lf 3691192343)) (lf 7852236853) (lf 66526963769417) (lf 3244315)) (node (lf 85837127663781805736280084) (lf 68723570810909) (lf 9298167940976811278492) (lf 3490127))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 113263389532298) (lf 13577380161132188991536)) (node (node (lf 113811198697607) (lf 131954281152576) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622097) (lf 981902380739747986) (lf 14020102025498824900668)) (node (lf 118209782145171) (lf 100617327796375) (lf 123709622395033) (lf 3211559)) (node (lf 1288081172622131214) (lf 1581121) (lf 106390194929471084095537184) (lf 3244381))) (node (node (node (lf 1812062219) (lf 136349643374616) (lf 1812062219) (lf 1812062219)) (lf 96218878664843) (lf 1695823) (lf 1666395090623021106)) (node (node (lf 1204243) (lf 1753174) (lf 1204243) (lf 1204243)) (lf 132503030849681) (lf 14832836821) (lf 8658034785)) (node (lf 119307817394313) (lf 16711688345) (lf 990912328639266970) (lf 3473719)) (node (lf 35736342732817) (lf 14228750536) (lf 1892455) (lf 3211625))) (node (node (node (lf 9887797121270329483274) (lf 1425454) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12685025453) (lf 53331750412361) (lf 136905641320661)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 63225610002451) (lf 119311441649815) (lf 3482023)) (node (lf 85232590957988797898440714) (lf 12685107371) (lf 105181121531399715324264476) (lf 3547567)) (node (lf 864779649611399312) (lf 127008023109831) (lf 66527500755017) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 83572547584016) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 14564270217) (lf 1639378441399271468)) (node (node (lf 43433863536651) (lf 126456320278586) (lf 43433863536651) (lf 43433863536651)) (lf 96218744414351) (lf 63227757748243) (lf 2072819)) (node (lf 5838659603) (lf 1548469) (lf 123709622509781) (lf 3408159)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 794719) (lf 3293523))) (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 6241755211) (lf 16175169768)) (node (node (lf 927837190414786694) (lf 117661569302606) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 5973385299) (lf 16980549853)) (node (lf 963870386017198226) (lf 16711606453) (lf 1794139) (lf 3359023)) (node (lf 2214830097) (lf 1441222253865304096) (lf 15101296856) (lf 3408225))) (node (node (node (lf 5033385995) (lf 105563585773596) (lf 5033385995) (lf 5033385995)) (lf 102266125508746) (lf 12322848423588720623686) (lf 16309182643)) (node (node (lf 3422740499) (lf 138552827412566) (lf 3422740499) (lf 3422740499)) (lf 106114751733905) (lf 14832803989) (lf 8657838145)) (node (lf 1269787) (lf 1116992775226982552) (lf 68725987057755) (lf 3391803)) (node (lf 53330676293657) (lf 56630687899719) (lf 1612345298024710182) (lf 3309933))) (node (node (node (lf 95118293049483) (lf 102266795671606) (lf 95118293049483) (lf 95118293049483)) (lf 15906349229) (lf 62127843434513) (lf 136905641074869)) (node (node (lf 15944596496403) (lf 133056342933606) (lf 15944596496403) (lf 15944596496403)) (lf 11289920815357093109778) (lf 118761685827734) (lf 3244301)) (node (lf 120407060603019) (lf 1548349) (lf 123709890977949) (lf 3260741)) (node (lf 160532187676712) (lf 963883583378350214) (lf 13282160193960348811304) (lf 3506553)))) (node (node (node (node (lf 2617319431) (lf 102264245534736) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 50033081294923) (lf 139104127393965)) (node (node (lf 5301985295) (lf 136351925076026) (lf 5301985295) (lf 5301985295)) (lf 96768768688270) (lf 120410953392339) (lf 1990843)) (node (lf 5838921751) (lf 1499191) (lf 136904298930391) (lf 3522847)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 6376054863) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 113259898847256) (lf 40133852274697) (lf 40133852274697)) (lf 1908905) (lf 7315496973) (lf 16175136944)) (node (node (lf 82209907429036952849072136) (lf 1687630) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783085) (lf 7852466261) (lf 1139544861982818492)) (node (lf 48929945346069) (lf 12282306713) (lf 12765570287955625001034) (lf 3211569)) (node (lf 4362346521) (lf 12953559201) (lf 15101264032) (lf 3514795))) (node (node (node (lf 13624254603) (lf 123155772080156) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 113813078204559) (lf 66528306159701)) (node (node (lf 5570453523) (lf 131956025983066) (lf 5570453523) (lf 5570453523)) (lf 8855234388183685070992) (lf 48934106587159) (lf 3219847)) (node (lf 50031738724379) (lf 33539064487963) (lf 68725718605853) (lf 3277117)) (node (lf 123705863938201) (lf 12027736546106405347334) (lf 127008828350631) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 119858981978166) (lf 112711552868493) (lf 112711552868493)) (lf 26941189349415) (lf 62128917192777) (lf 1135043461982617780)) (node (node (lf 99516339626131) (lf 1982578) (lf 99516339626131) (lf 99516339626131)) (lf 133602945163411) (lf 66526426882133) (lf 3522833)) (node (lf 981870491076804746) (lf 68723839311931) (lf 123709890928797) (lf 3211591)) (node (lf 12081004712) (lf 5436416071) (lf 136904835915977) (lf 3375485)))) (node (node (node (node (lf 2617434119) (lf 119856431841296) (lf 2617434119) (lf 2617434119)) (lf 1035927981128999046) (lf 120410416455883) (lf 62129722695729)) (node (node (lf 96216999387271) (lf 119859653066816) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622125) (lf 133605361377491) (lf 68727329366077)) (node (lf 118207768879251) (lf 1396146124410372118) (lf 136903762043033) (lf 3260709)) (node (lf 1812127759) (lf 139101174472861) (lf 53332555800657) (lf 3391835))) (node (node (node (lf 900812294652502150) (lf 126454038577176) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747488267) (lf 15906611405) (lf 63228563054643)) (node (node (lf 792713258540826760) (lf 138552290541646) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524493969) (lf 14564368595) (lf 8658067569)) (node (lf 10268893333) (lf 16711688373) (lf 14832853203) (lf 3326259)) (node (lf 6510092321) (lf 178126521466952) (lf 23757471843) (lf 3342691))) (node (node (node (lf 11476885643) (lf 133051376877596) (lf 11476885643) (lf 11476885643)) (lf 7315234829) (lf 13893157006) (lf 68727597867061)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 63225610018867) (lf 12617996333166656798742) (lf 3293443)) (node (lf 6107127819) (lf 1414163272303001626) (lf 53332555702301) (lf 3440961)) (node (lf 106113677861009) (lf 127007486189767) (lf 127558852591782) (lf 3539315))) (node (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 11142049619144025096206) (lf 101553310987325458780586000) (lf 1693423836756607080)) (node (node (lf 954862087519273109) (lf 136355548954736) (lf 954862087519273109) (lf 954862087519273109)) (lf 1482805) (lf 66526426882121) (lf 3375385)) (node (lf 1286173) (lf 35738221977629) (lf 139103053717661) (lf 3293515)) (node (lf 56628540153895) (lf 5436416009) (lf 132506789159081) (lf 3539325))))) (node (node (node (node (node (lf 141838208024582) (lf 3473791) (lf 141838208024582) (lf 141838208024582)) (lf 10847144907794660253702) (lf 15638012103) (lf 68727060930637)) (node (node (lf 43433863553039) (lf 117660227125306) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510375) (lf 63228026200147) (lf 16712114393)) (node (lf 5838675991) (lf 7852171285) (lf 53332287234073) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3539279))) (node (node (node (lf 10134610055) (lf 133050571571216) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 119860459298954) (lf 13577380161132188794928)) (node (node (lf 783705509597364358) (lf 133053792796736) (lf 783705509597364358) (lf 783705509597364358)) (lf 62126769446959) (lf 1089988771796639890) (lf 14020102025498824769596)) (node (lf 118209782145159) (lf 100617260679318) (lf 136904298930329) (lf 3162411)) (node (lf 1288081172219478030) (lf 35738221944865) (lf 106390194929471084095471648) (lf 3342685))) (node (node (node (lf 2885804043) (lf 138548666662936) (lf 2885804043) (lf 2885804043)) (lf 102816082649227) (lf 44535523139599) (lf 16443662547)) (node (node (lf 1812111379) (lf 131955757547606) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 16443449557) (lf 8658034753)) (node (lf 14563942553) (lf 16711491737) (lf 1810525) (lf 3506487)) (node (lf 53328528777233) (lf 1630279) (lf 57731273482279) (lf 3342697))) (node (node (node (lf 86321394720907) (lf 131953073193006) (lf 86321394720907) (lf 86321394720907)) (lf 11879686285) (lf 62127843434569) (lf 136905641320629)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 118211661586583) (lf 3514795)) (node (lf 102814874558611) (lf 12550824107) (lf 123709890978005) (lf 3178821)) (node (lf 1008894837687255184) (lf 118211393151111) (lf 66527500754985) (lf 3408249)))) (node (node (node (node (lf 9799024774) (lf 85771570872336) (lf 9799024774) (lf 9799024774)) (lf 127005875314855) (lf 15638012041) (lf 139104396091597)) (node (node (lf 3154239495) (lf 1523770) (lf 3154239495) (lf 3154239495)) (lf 792729753094504590) (lf 63228026183699) (lf 2072795)) (node (lf 47832446984211) (lf 1482901) (lf 136903762043093) (lf 3440927)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 6376087639) (lf 3359063))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 1450153) (lf 6241787981) (lf 132506990739632)) (node (node (lf 1187857) (lf 119860592590926) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 6241820755) (lf 16980484317)) (node (lf 963870386017198214) (lf 12953510057) (lf 51133398278171) (lf 3457327)) (node (lf 4362346525) (lf 11806492703664571285536) (lf 123709823844512) (lf 3440993))) (node (node (node (lf 5033517067) (lf 113260167282716) (lf 5033517067) (lf 5033517067)) (lf 102266259726474) (lf 12322848423588720623630) (lf 1099011914909499570)) (node (node (lf 5570224147) (lf 123159932829786) (lf 5570224147) (lf 5570224147)) (lf 132504104607913) (lf 16443416725) (lf 3162371)) (node (lf 3959660571) (lf 1116998272785121432) (lf 53332555816989) (lf 3440955)) (node (lf 53330676293649) (lf 56630687948871) (lf 128108608643271) (lf 3285391))) (node (node (node (lf 112711552835723) (lf 105565330604086) (lf 112711552835723) (lf 112711552835723)) (lf 15906218125) (lf 62128917192781) (lf 1135043461982863540)) (node (node (lf 10182981059645553156114) (lf 136354877866086) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816619602099) (lf 118211594469526) (lf 3162383)) (node (lf 120409073885339) (lf 35738222026805) (lf 121510733455517) (lf 3293509)) (node (lf 1417385) (lf 1035941177416278150) (lf 136905372803303) (lf 3539321)))) (node (node (node (node (lf 1543626759) (lf 105562780467216) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 50033081278475) (lf 138554573168812)) (node (node (lf 81605370723237347941498886) (lf 138550948364346) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96768768655502) (lf 133605092925651) (lf 1794235)) (node (lf 47832446984199) (lf 170427993702438) (lf 123709622509721) (lf 3178789)) (node (lf 2214813719) (lf 139101174472885) (lf 778327) (lf 3539287))) (node (node (node (lf 84122371432583) (lf 117657945423896) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 14832738507) (lf 132506990739632)) (node (node (lf 88520417992841) (lf 131955220676686) (lf 88520417992841) (lf 88520417992841)) (lf 97318524526737) (lf 7852499029) (lf 1056863)) (node (lf 48929945346057) (lf 16711606441) (lf 12765570287955625000986) (lf 3162419)) (node (lf 6509830169) (lf 12953460897) (lf 123709823844512) (lf 3539297))) (node (node (node (lf 10403045515) (lf 126454307012636) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 13893189830) (lf 66528306159669)) (node (node (lf 10403094675) (lf 133055537627226) (lf 10403094675) (lf 10403094675)) (lf 8855301943827363070096) (lf 48934106488855) (lf 3227907)) (node (lf 3959644179) (lf 33539064422427) (lf 68725987057749) (lf 3350935)) (node (lf 106113677893777) (lf 12027736550504451858438) (lf 127558852821190) (lf 3359091))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 26941189349391) (lf 53331750363153) (lf 2039929)) (node (node (lf 117108525670547) (lf 2031736) (lf 117108525670547) (lf 117108525670547)) (lf 837769598330101906) (lf 53332287348809) (lf 3178773)) (node (lf 981886983818403986) (lf 33539064504349) (lf 139103322218701) (lf 3342663)) (node (lf 1368103) (lf 5973286983) (lf 136904835915945) (lf 3391869)))) (node (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 113813212455051) (lf 62129722499121)) (node (node (lf 113809185431687) (lf 123158187999296) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688749) (lf 120410953375891) (lf 68727329235005)) (node (lf 100615582834823) (lf 12282388647) (lf 136904298930389) (lf 3309861)) (node (lf 1288047087359016974) (lf 139100905971869) (lf 53332555800609) (lf 3490139))) (node (node (node (lf 1138699) (lf 1245208) (lf 1138699) (lf 1138699)) (lf 1342097980676988938) (lf 14832738445) (lf 1666395641519816786)) (node (node (lf 792721505079378060) (lf 119861129461846) (lf 792721505079378060) (lf 792721505079378060)) (lf 132503030849705) (lf 14832804051) (lf 8658067553)) (node (lf 10805780631) (lf 16711590041) (lf 121510733439131) (lf 3359031)) (node (lf 18143888220177) (lf 1679561) (lf 1884387) (lf 3359079))) (node (node (node (lf 13624369291) (lf 136349911810076) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 113813011087502) (lf 13724918087124272185396)) (node (node (lf 12013723795) (lf 1835104) (lf 12013723795) (lf 12013723795)) (lf 63225878454323) (lf 12617996332616565440534) (lf 3326211)) (node (lf 6107389979) (lf 1414163272302936090) (lf 68725987057693) (lf 3473729)) (node (lf 123705863905425) (lf 113812943986823) (lf 127008761233574) (lf 3309941))) (node (node (node (lf 1140973579) (lf 136351656640566) (lf 1140973579) (lf 1140973579)) (lf 1360113478899417126) (lf 101553901283135817486237712) (lf 1693423836756607064)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 66526426882073) (lf 3424537)) (node (lf 33537319477275) (lf 68723839311925) (lf 139103053652125) (lf 3342667)) (node (lf 30239724199943) (lf 7047159881) (lf 1080992019110232232) (lf 3359103))))) (node (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (lf 10847144912192706764806) (lf 13490512009) (lf 68727060930605)) (node (node (lf 3154239499) (lf 119859250413626) (lf 3154239499) (lf 3154239499)) (lf 97318524510351) (lf 63228026216531) (lf 16712016089)) (node (lf 47832447000599) (lf 1482931) (lf 66526963769369) (lf 3522845)) (node (lf 121506572181645) (lf 106115557187765) (lf 6510338139) (lf 3244369))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 1384615) (lf 1679437) (lf 13577380161131920359472)) (node (node (lf 927820697673220230) (lf 136352327729216) (lf 927820697673220230) (lf 927820697673220230)) (lf 62125695688721) (lf 1089990970819895442) (lf 14020102025498287898684)) (node (lf 819738705199775878) (lf 12953510069) (lf 9150562459341049888920) (lf 3244331)) (node (lf 1318945) (lf 1441187618913386528) (lf 106390194929471083827036192) (lf 3318163))) (node (node (node (lf 5033287691) (lf 100066027552796) (lf 5033287691) (lf 5033287691)) (lf 102266259734699) (lf 44535523106831) (lf 16309313747)) (node (node (lf 3422724115) (lf 133055269191766) (lf 3422724115) (lf 3422724115)) (lf 132504104607917) (lf 14564368533) (lf 8657969249)) (node (lf 14563877001) (lf 864791196094234776) (lf 53332555817045) (lf 3522871)) (node (lf 53330676293661) (lf 47834058006599) (lf 1612345848116297798) (lf 3244397))) (node (node (node (lf 95117487743115) (lf 136351119769646) (lf 95117487743115) (lf 95117487743115)) (lf 15906250925) (lf 62128917192783) (lf 139104933028053)) (node (node (lf 7748434236364146507923) (lf 1884262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289668611578937106450) (lf 118761685926086) (lf 3547567)) (node (lf 120407060603027) (lf 12550758555) (lf 123709890977997) (lf 3195205)) (node (lf 1008911880453062808) (lf 127007486173319) (lf 66528037642313) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 95667175669776) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 1044953874296258696) (lf 139104396091565)) (node (node (lf 5301723143) (lf 131953878499386) (lf 5301723143) (lf 5301723143)) (lf 96768768688294) (lf 12470404365078758055954) (lf 2072763)) (node (lf 3691175943) (lf 2007221) (lf 119311441764505) (lf 3473695)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 6376087631) (lf 3408215))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 7315529805) (lf 132506990739632)) (node (node (lf 44533509398543) (lf 123159127523406) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446929) (lf 5704933397) (lf 16980484285)) (node (lf 963870385950048390) (lf 12953510041) (lf 51133398212635) (lf 3506479)) (node (lf 6509830173) (lf 1441222253865205792) (lf 123709823844512) (lf 3473761))) (node (node (node (lf 10403029131) (lf 117658213859356) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 12322848423588720590862) (lf 2007157)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 9003002018649834406036) (lf 3187075)) (node (lf 6107144219) (lf 1531963) (lf 68725718605909) (lf 3506491)) (node (lf 88521223381137) (lf 47834057990151) (lf 128108608643239) (lf 3375473))) (node (node (node (lf 95118293082253) (lf 113261912113206) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 53331750395921) (lf 1117027414004367540)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 102816485367955) (lf 1777753) (lf 3244303)) (node (lf 120409073868947) (lf 35738222026797) (lf 121510733389981) (lf 3342661)) (node (lf 1482921) (lf 1035945575462789254) (lf 132506789404873) (lf 3187075)))) (node (node (node (node (lf 2617368583) (lf 113259361976336) (lf 2617368583) (lf 2617368583)) (lf 819750800968704134) (lf 1486230763086635018) (lf 138554371571884)) (node (node (lf 96216999387275) (lf 113262583201856) (lf 96216999387275) (lf 96216999387275)) (lf 96218677297294) (lf 118211795902611) (lf 138554707230906)) (node (lf 84023517546404981246148614) (lf 170427993702422) (lf 136903762043081) (lf 3195173)) (node (lf 2214813711) (lf 106115557073053) (lf 778319) (lf 3211609))) (node (node (node (lf 110511187435657) (lf 119856968712216) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 15906480331) (lf 1990771)) (node (node (lf 97317584773263) (lf 133054732320846) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849709) (lf 6241820693) (lf 25636634718)) (node (lf 10330573015638421454868) (lf 16711606425) (lf 12765570287955624935450) (lf 3277107)) (node (lf 4362346513) (lf 106115489988768) (lf 1859683) (lf 3162467))) (node (node (node (lf 11476787339) (lf 1277980) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 113813011087502) (lf 68727329415253)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 12617996333166656897094) (lf 3260675)) (node (lf 6107127827) (lf 32439015923739) (lf 53332555767837) (lf 3375425)) (node (lf 123705863938193) (lf 12027736550504854511622) (lf 127558852821158) (lf 3391859))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189316623) (lf 62127843385361) (lf 66528306077785)) (node (node (lf 117108525703317) (lf 2064508) (lf 117108525703317) (lf 117108525703317)) (lf 1089971177462849682) (lf 66526963769431) (lf 3277077)) (node (lf 981886983818403978) (lf 33539064438813) (lf 123709890863261) (lf 3424585)) (node (lf 30239724216359) (lf 5973352521) (lf 136905372803273) (lf 3416479)))) (node (node (node (node (lf 9597689991) (lf 126453501706256) (lf 9597689991) (lf 9597689991)) (lf 3288670247) (lf 120410282221707) (lf 62129454063665)) (node (node (lf 113811198713999) (lf 126456722931776) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622121) (lf 133605092909203) (lf 68726792364093)) (node (lf 118207768879239) (lf 12282388631) (lf 123709622493337) (lf 3326245)) (node (lf 1288081172622163990) (lf 139100905906333) (lf 53332287299617) (lf 3539291))) (node (node (node (lf 1812045835) (lf 131951596797976) (lf 1812045835) (lf 1812045835)) (lf 1342104577746755594) (lf 15906480269) (lf 1666395641519816754)) (node (node (lf 792721505079378056) (lf 123159664394326) (lf 792721505079378056) (lf 792721505079378056)) (lf 106114751783057) (lf 16443416787) (lf 8658067521)) (node (lf 14563877013) (lf 12953395353) (lf 14832853195) (lf 3408183)) (node (lf 35736342732825) (lf 1745097) (lf 16242229475) (lf 3424615))) (node (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 53331750412365) (lf 13724936101522781667380)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 119311441748167) (lf 3350935)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 68725718491165) (lf 3506497)) (node (lf 123708011454617) (lf 127008023060679) (lf 1908841) (lf 3342709))) (node (node (node (lf 1140973575) (lf 138550679928886) (lf 1140973575) (lf 1140973575)) (lf 1360113478899417102) (lf 1728595) (lf 1693423836756508760)) (node (node (lf 1677910035) (lf 136355683172466) (lf 1677910035) (lf 1677910035)) (lf 7852171315) (lf 66526963769429) (lf 3490073)) (node (lf 51129505521691) (lf 68723839311917) (lf 9298167940976811344076) (lf 3359055)) (node (lf 56628540203047) (lf 7047028745) (lf 1117020816129196200) (lf 3383707))))) (node (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 15638143177) (lf 1639371844329504812)) (node (node (lf 5301723147) (lf 123157785346106) (lf 5301723147) (lf 5301723147)) (lf 97318524477583) (lf 50033618214931) (lf 136905574121688)) (node (lf 3691175955) (lf 12148170901) (lf 103972048106303450790821912) (lf 3359007)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 6510338127) (lf 3162451))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 5436448843) (lf 132507057856689)) (node (node (lf 927837190414786698) (lf 138551351017536) (lf 927837190414786698) (lf 927837190414786698)) (lf 62126769446957) (lf 1089990970954113170) (lf 16980549869)) (node (lf 963853893275631750) (lf 12282405017) (lf 9150593986187708924056) (lf 3309867)) (node (lf 2214830105) (lf 1441222253865304112) (lf 123709890961569) (lf 3375457))) (node (node (node (lf 2885902347) (lf 102265050841116) (lf 2885902347) (lf 2885902347)) (lf 95669055742090) (lf 43435743043599) (lf 16309313715)) (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 16443482325) (lf 8657969217)) (node (lf 7969714099905612644488) (lf 1116998272919437480) (lf 53332555817037) (lf 3359035)) (node (lf 53328528744465) (lf 56630151028807) (lf 1612345848116068390) (lf 3260781))) (node (node (node (lf 112709673787531) (lf 138550143057966) (lf 112709673787531) (lf 112709673787531)) (lf 12684992653) (lf 53331750412305) (lf 139104933028021)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 11289920813158069854226) (lf 118761685926038) (lf 3383707)) (node (lf 102814874558603) (lf 846779546229620890) (lf 139103322218715) (lf 3227973)) (node (lf 1008911880453030032) (lf 127008023044231) (lf 66528037642281) (lf 3449251)))) (node (node (node (node (lf 1006706695) (lf 100065222246416) (lf 1006706695) (lf 1006706695)) (lf 127005875364007) (lf 1663051) (lf 132507057627309)) (node (node (lf 43433863536647) (lf 133053390143546) (lf 43433863536647) (lf 43433863536647)) (lf 792729753094504590) (lf 12470512451469814947858) (lf 1990875)) (node (lf 5838659591) (lf 12685058197) (lf 123709622509769) (lf 3490079)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 778331) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384585) (lf 7315628109) (lf 16175169712)) (node (node (lf 82209907429036952849072140) (lf 126457662455886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 91882494582086001678942224) (lf 6241853525) (lf 139104664527069)) (node (lf 1253401) (lf 16711688375) (lf 50033349713947) (lf 3522863)) (node (lf 2214797329) (lf 12953559217) (lf 15101296800) (lf 3490145))) (node (node (node (lf 11476770955) (lf 119857237147676) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 12322848423038629232654) (lf 68727597867123)) (node (node (lf 5570256915) (lf 1785946) (lf 5570256915) (lf 5570256915)) (lf 132504104607889) (lf 1761367) (lf 3195139)) (node (lf 50029725442067) (lf 33539064487979) (lf 68725718605901) (lf 3522875)) (node (lf 106113677893785) (lf 56630687883271) (lf 128108608413863) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 62127843418129) (lf 1135041812513849524)) (node (node (lf 99516071190675) (lf 1966192) (lf 99516071190675) (lf 99516071190675)) (lf 102816619585683) (lf 53332287348821) (lf 3457297)) (node (lf 120409073868939) (lf 35738222026781) (lf 139103322218709) (lf 3162439)) (node (lf 1482925) (lf 1646665) (lf 132506789404841) (lf 3219847)))) (node (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 1035923583082487942) (lf 1486237360156401674) (lf 1974385)) (node (node (lf 113809185431691) (lf 117660629778496) (lf 113809185431691) (lf 113809185431691)) (lf 1450033) (lf 133604958691475) (lf 2072701)) (node (lf 100615582834835) (lf 170427993604118) (lf 119311441666201) (lf 3227941)) (node (lf 2214780943) (lf 139101174472877) (lf 1843297) (lf 3359067))) (node (node (node (lf 756688309946753158) (lf 123155503644696) (lf 756688309946753158) (lf 756688309946753158)) (lf 32438747504683) (lf 13758980237) (lf 64329148424243)) (node (node (lf 720655664502898824) (lf 136353267253326) (lf 720655664502898824) (lf 720655664502898824)) (lf 106114751783081) (lf 7852433429) (lf 8658067577)) (node (lf 10330573015638421454856) (lf 12953493657) (lf 12765570287405265141786) (lf 3309875)) (node (lf 6509830161) (lf 696397) (lf 23757373539) (lf 3309923))) (node (node (node (lf 13624270987) (lf 131951865233436) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 13893189774) (lf 68727597867093)) (node (node (lf 14161191059) (lf 138553095848026) (lf 14161191059) (lf 14161191059)) (lf 32439284441139) (lf 12617996333166656897046) (lf 3285391)) (node (lf 3959644171) (lf 1414163272303001642) (lf 68725987057741) (lf 3408193)) (node (lf 123708011454621) (lf 118211393167559) (lf 1044962122311188646) (lf 3424627))) (node (node (node (lf 918828892453707914) (lf 1490998) (lf 918828892453707914) (lf 918828892453707914)) (lf 25841409253391) (lf 62128917192721) (lf 13872528070710125199448)) (node (node (lf 954862087250813074) (lf 133057014022256) (lf 954862087250813074) (lf 954862087250813074)) (lf 1089973376486105234) (lf 53332287348761) (lf 3211543)) (node (lf 981886983751221386) (lf 68723570860061) (lf 139103322218653) (lf 3162443)) (node (lf 56628003282983) (lf 7047094345) (lf 136905372803241) (lf 3441021)))) (node (node (node (node (lf 11208302727) (lf 1179664) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 120410416439435) (lf 13577380161132188991568)) (node (node (lf 113811198697611) (lf 1572928) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688745) (lf 1089990970954121427) (lf 14020102025498824900700)) (node (lf 118209782161559) (lf 12282290327) (lf 136904298930377) (lf 3162407)) (node (lf 1288081172622163982) (lf 9298010295745849426076) (lf 106390194929471084095537232) (lf 3178845))) (node (node (node (lf 2885787659) (lf 133051108442136) (lf 2885787659) (lf 2885787659)) (lf 102816082665643) (lf 1062970472097464460) (lf 1666395641519685682)) (node (node (lf 792721505079361672) (lf 126458199326806) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607919) (lf 14295916693) (lf 8658034801)) (node (lf 10805780617) (lf 16711688361) (lf 14698569931) (lf 3424567)) (node (lf 53328528777241) (lf 1745101) (lf 1982691) (lf 3457383))) (node (node (node (lf 7453250302387237781643) (lf 105564793733166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 62127843434573) (lf 139104933028083)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 119311441748119) (lf 3449251)) (node (lf 50031738707979) (lf 12685107379) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 123708011454609) (lf 118210990497927) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 3154255887) (lf 105565599039546) (lf 3154255887) (lf 3154255887)) (lf 1360113478899384334) (lf 50033618231379) (lf 136905641238745)) (node (node (lf 1677910023) (lf 138554706460786) (lf 1677910023) (lf 1677910023)) (lf 4094074901) (lf 53332287332377) (lf 3522841)) (node (lf 33537051025421) (lf 68723839311901) (lf 9298167940976811344028) (lf 3457359)) (node (lf 56628003266567) (lf 99135754527527676485877768) (lf 1117024664621220008) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217e15282ad10bd 0x217c40682a31025 0x11942c38448901b 0x240e03f827c90bf) (w 0x1c1a3ddc7fd0f75 0x24163aa87078ffa 0x177c4704907833a 0x141441c490991b2)) (q (w 0x1d52486c5df1217 0x24141d5490f8ffa 0x2374282883c9223 0x56c0ce491391f2) (w 0x22442c281b9122b 0x27422b491791aa 0x1d7e372875e9233 0x242e475890b11b1))) (q (q (w 0x1c3c1d686e30eb9 0x24763f387e49237 0xeb433c891f8eb2 0x248e0ad88869243) (w 0x1c4433d86e50fd5 0x145e28b83c0924b 0x1eaa394c7fd0e51 0x1f963f289278fce)) (q (w 0x16242d249298b4a 0x19da496c1b91257 0x56c444492f8bbe 0x1c1c3d34931919a) (w 0x1ad249ac1a11267 0x1e9a373c6e70ff6 0x1ff43fd49378ffa 0x1ad449dc7a71273)))) (q (q (q (w 0x1f8249fc5a5127b 0x1ff43a347bb8f76 0x239c23b881c8e8f 0x250e37087be9283) (w 0x17fa49cc9390fc1 0x8c22c49458452 0x252602b800a928f 0x252e3fd87fd0f99)) (q (w 0x1c424a6c41b0781 0x1f7c3e2494f8dca 0x18261dc86090ece 0xeb24a8c1fd04f5) (w 0x152c42b49538546 0x201435a495591a2 0x1ad4372880692af 0x1f4438647118e22))) (q (q (w 0xdbc42b49598e56 0x25761e1845892b7 0x257e1d4836f109d 0x6e44b0c15b033d) (w 0x6e40da881a92c7 0x259e3aa83ac92cb 0x25a645d83e11199 0x17f2399c7ed0e65)) (q (w 0xe9a4b5c4030b9e 0xc34338496d86e2 0x7e00f80388ce3 0x6824acc959033d) (w 0xbca4b7c1b30202 0x1d1c3aa42f3860a 0x1b5c38c81e892e3 0x73c0e8889a92e7))))) (q (q (q (q (w 0x25de3ef876692eb 0x8ea4bcc20f0ba9 0x6824bdc6cd0e46 0xee24bec3ab120a) (w 0x7c23b4c6d70ed2 0xcf4158897f866e 0x260e121800a9303 0x26163f987f50f51)) (q (w 0x1d744c3c7b10f5d 0x1dfe3e8877e9313 0x1cb43c0c7b10f01 0xe4e1c981f09317) (w 0x168a36fc6df0e7d 0x1fd43ab473f9266 0x263e1d5898d8fe6 0x26460b181670015))) (q (q (w 0x1e9c3cbc7fd0f2d 0x1d263fa87489327 0x1af447149958e12 0x26663cb87f0932f) (w 0x25ee0f4897b0e25 0x1c741dc86dd0ed9 0x26761f084529337 0x16ba400c8010d69)) (q (w 0x148428e83c10ae6 0x15bc1e0499f8b62 0xcf44bf49a18ae6 0x145e28685169347) (w 0xafc4d2c20f0519 0x1b343bb8414934f 0x1caa4d4c3b90ec6 0x240b949ab8dc2)))) (q (q (q (w 0x164c454417382ea 0x26b60ee899e82eb 0x1cea0bac59502e9 0x247c33d473b8ffa) (w 0x26c639d8754935f 0x1d0a492c9250335 0x26ce38783170dc6 0x1c2c4dac7e70f1d)) (q (w 0x1e2a4dcc4d9136f 0x26ee3f0878b8ffa 0x200a4dec6df0e15 0x26fe35a872b0fa2) (w 0x1b9439749c184fe 0x270e12082908e5f 0xe5c4e2c2b10769 0x27261078322938f))) (q (q (w 0x21cc43784f510f5 0x27363fa87f29397 0x168a4e7c6e30e1d 0x268a3d7c6e30f5e) (w 0xac40f849d1870e 0x9fc371872c93a7 0x1b5c39a46e38e1e 0xee236bc71905d2)) (q (w 0x1b7438e47198ec6 0xadc4e946dd83d2 0x274e1c281f08e3b 0x1b46368871503d1) (w 0x1c561b3869105e9 0x139a4eac9890755 0x1d2439e49d78936 0x2a4ecc31906b2)))))) (q (q (q (q (q (w 0x1ff43be49db85de 0x1e624eec7a70efb 0x1e363c689df8fea 0x22920cdc9bd0335) (w 0x11624f0c6bd0d6e 0x18e42e449e387c2 0x23e415f88648b93 0x1a1a31cc6b90d6e)) (q (w 0x1dfc386465f8cbe 0x1adc4704865889a 0x1b1447049e58d76 0xb141da49e78d7e) (w 0x7c44f5c39713d3 0x25aa4f6c32b064a 0x1c340d0496b8452 0x28a395c72b0dc2))) (q (q (w 0x27be22c845300ae 0x16bc22984330781 0x15940b9805e93e3 0x83c14a49f38866) (w 0x115c1f6805d13eb 0x21724fbc09f08b2 0x1fea4fcc37106de 0x243e35a83ab121e)) (q (w 0x27ee444836f10a5 0x1a4444c84851145 0xdfc47a49fd8d26 0x97c14649ff90aa) (w 0x177c2e34a018c5e 0x246e48d81a09407 0x232a502c58911b5 0xa42503c851029a)))) (q (q (q (w 0x282e04f8a098486 0x28361e0860f0c51 0x1434507c49509cd 0x22240a588528a1b) (w 0x20163d888049423 0x1c440d0470f8e1e 0x237436088f89427 0x101c31849e793ce)) (q (w 0x285e37087ce942b 0x214447185511195 0x286e2f6840c9433 0xd2250ec3e508b1) (w 0xeb250fc1eb03de 0x1f9c3eb4a218542 0x1f4e3fe87d28faf 0xeec3fec5fd0c61))) (q (q (w 0xea2511c62f0c2a 0x7f4466498d931a 0x1fd439e4a2590e2 0xc241cf4a278faa) (w 0x28ae3f0867c9453 0xea2516c9cd0fc5 0x25c41ac4a2f8eaa 0x7c2519c3a91463)) (q (w 0x1fb43654a358456 0x7a40018713146f 0x28ee328867a9473 0x1f5251ec5050cf5) (w 0xa5c31747d58fea 0x1b343658002947f 0x1b3601584588d97 0x922520c64f0c7d))))) (q (q (q (q (w 0x290e14a829304b6 0x1d3a522c0d90015 0x156c34f46e58dca 0x1d0637087408e9f) (w 0x1d6a523c7e50cf9 0x8d414a46e18dc2 0x1b8637087ce8eb7 0x2a3e7c4c30cd9)) (q (w 0x9841484a4987c6 0x88c1484a4b84ba 0x1d063a087be949b 0x21823dfc2df06b1) (w 0x1b941ab4a4f8522 0x294e14b863094a3 0x1e1e3b187ed0f0d 0x22e23bbc7ed0eed))) (q (q (w 0x177433e4a558c9e 0x102405f4a578c62 0x218c150882094b3 0x297613782a314b7) (w 0xf0252dc80d14b5 0x13ac27383d70a12 0x298620083ea94bf 0x13a2531c4eb09ce)) (q (w 0x1ef2532c50f07ae 0xf5c1e047bd8fce 0x29a62b283c094cf 0x29ae014802d09d5) (w 0x114a536c4c10781 0x7bc1694a6f87ae 0x18bc11685fc94e3 0x143c1e04a738c52)))) (q (q (q (w 0x13aa53bc50914eb 0x147c1e04a7987c6 0x28fe3008a3e94f7 0x19ba53ec4bb0781) (w 0x29a253fc687061a 0x13ec33d4a818ac6 0x171c3a083169507 0x1a1c11885fa8e83)) (q (w 0x2a1e1128216950b 0xc241da4a898646 0xc51b87629517 0xb7451c47638772) (w 0xe540c342d785ae 0x8ac1a442dd80d2 0x14942d84a37876a 0x7a2546c3bb077e))) (q (q (w 0x1b24453499b9336 0x10041f44a8f8d76 0x27564ea85a09523 0x15fe2bf83bf0b01) (w 0x116a2c0c4770b49 0x8c43434a9380b6 0x1b5e36b81e8952b 0x168254bc2bd0521)) (q (w 0x2a6e0ce8a999266 0x2a762c981030339 0x1c2254fc3250e39 0x77c2d74aa18fea) (w 0x1ad449c867a9547 0x1682552c64f1273 0x277c3ff4aa7927a 0x152435a85311553))))))) (q (q (q (q (q (q (w 0x1d8a555c5850d76 0xd6a556c4110826 0x14442734aaf932a 0xc544de81a09563) (w 0x1af41bf83a89567 0x1b0c4d783a8956b 0x2ade21c8614935f 0x2ae627184e10999)) (q (w 0xe255dc2cb0c55 0x8bc010c021080a 0x2afe2f58630957b 0x1e123cccaa10f31) (w 0x11e623c83b912ee 0x25de243847f0ec5 0x1476290851d0781 0xa5c550c5dd0c61))) (q (q (w 0x29ea560c3ad0cfa 0x99455b4a7b8a36 0xf02561c6310c52 0x2b1650a862b0c1e) (w 0x672563c9330b49 0x24a433e4ac98296 0x20a2494c5df0a0a 0xe2565c8090352)) (q (w 0x2b3605f80bb003a 0x14d2567c3e109d5 0x293414a4ad18a92 0x116401289ee949b) (w 0x2b56029845695a7 0x264c2d04ad780b6 0x1c3c0cf4ad98a66 0x1d4c3bd470f8d6a)))) (q (q (q (w 0x105600184150db6 0x168256dc9bd0629 0x6823c7c78f124e 0x672493c4d7136e) (w 0x119430f4ac7958e 0x4444dc819c95bb 0x82c2f785d49373 0x2b8623085a495bf)) (q (w 0x1e42571c5050b41 0x1364402c6b5100a 0x2b9e3ff86b495cb 0x2a9a574c55b154d) (w 0x1fd43ff4aeb8a92 0x1a7c3f9c6b50fe6 0x1db63b683b88fff 0x1fee3fd89370b3d))) (q (q (w 0x2b923c8c7b10f21 0x1b9440349378222 0x2bb635a835d15cb 0x2bbe3d9875f1569) (w 0x201c3a2c7610e89 0x414578c6b5062a 0x139401584e695e7 0x115c013845295eb)) (q (w 0x2be61bb835895ef 0x139257dc7450631 0xfb257ecaf507d6 0x67a57fc45315ee) (w 0x14445424b019266 0x2c1628885a89607 0x16a2583c1110339 0x252c35a4b098872))))) (q (q (q (q (w 0x1dac3d287da9297 0x17523edc3b90cba 0x1752585c5f3044a 0x1d9c1dc420b8416) (w 0x175401683e88ecf 0xf942ed4b0d8ba6 0x174c4a285da961f 0x2c462f58686928b)) (q (w 0xee2589c15b0a69 0x163c35a476b8ed6 0x95612a8608962b 0x1ad258bc51115f9) (w 0x1e1c1dc47fb8ff6 0x1e6e3d8879a8f0f 0xc52572cae50d69 0x142457e4b198222))) (q (q (w 0x2bbe57785a08a13 0x168a572cae506b1 0x24ee2a48b151276 0x2aa635a8aa90a65) (w 0x2c562d784c10b61 0x18a258dc3e109c9 0x2040cf4b1d8bd6 0x2c861e1844c963f)) (q (w 0x21960408865033d 0x278200fc227003d 0xe8452d42278c72 0x24be35f892e8c73) (w 0x25ba496c6c91259 0x464286496f8b12 0x286e1ec8a1a8a1b 0x245251ec6c11479)))) (q (q (q (w 0x161456849158b1e 0x1606362858094b7 0x16a24b1c58912c5 0x15d44f94ad18ae2) (w 0x275636489d493e7 0x2b1a575c58515d5 0x161456c4ac78b12 0x21962ca886495b3)) (q (w 0x24ea4f8c3bb13e1 0x1b04494493b8b12 0x2c8e36189669253 0xa592c1af1229) (w 0x1b6c00146d98db2 0x1b3e36780028db7 0xa369c6d30005 0x1c4c0f440038daa))) (q (q (w 0x1c4e38b81e88dab 0xee20f4c71b03d1 0x1dd41ff43b98eca 0x1c5e40386b487ff) (w 0x1c0a35ac8030d69 0x1f9c37d47038fea 0xffe3f383fe8df7 0x1bf2377c7d10ddd)) (q (w 0x1d8437846fd8f62 0x1bfe3b086fe8de3 0x1ed2382c7610e09 0x1fb43b7471b8fda) (w 0x1bae3f686ea8ec3 0x1c8a38fc7ed0e3d 0x1fbc36747238fda 0xee63f783b88d9f)))))) (q (q (q (q (q (w 0x1c4a369c7df0da5 0x1f7c3b347138fbe 0x1d9e3e587c68ecb 0x1de2001c7cb0005) (w 0x1e943c4476f8f4a 0x1b663d286d88eeb 0x1ce23b5c7a50ed5 0x1d4c36d47398ea6)) (q (w 0x1d4e35e896c8db7 0x27ca3bcc593160d 0x144fb47898876 0x1ec635d8aea8f4b) (w 0x24ea3dac593126d 0x13c43b547c78d76 0xf0c22947cb89f2 0x136c0cc844e8fa3))) (q (q (w 0x277c4da877f0a6e 0x1f7e57388010d6a 0x185413281eb0ff9 0x2be23f6ca730fcf) (w 0x9419147ef82a2 0x200e1b783a88feb 0xecc403c4390c5d 0x17842f1899a926f)) (q (w 0x1c06e8a889277 0x27ce373875492db 0x135a39bc6d90e6d 0x1de24fbc67b1376) (w 0x182c5394aeb829a 0x2c1e02b842295f3 0x1852593c45908a6 0x2ca6314863104ca)))) (q (q (q (w 0x2cae08781090db5 0xdf436e4b2d8342 0x2cc63308b10965f 0x2cce1e683c50ec5) (w 0x2b9a59ac3950769 0x1b6c3dc4b3793be 0x2cee0ea85ae9673 0x1541234b3d8aea)) (q (w 0x2d064f983ac967f 0x2d0e1d6891f0cf9 0x18bc31482970bba 0x2d1e16281f0968b) (w 0x2b0a5a4c14d1539 0x48c0054b4b8bd6 0x13aa5a7c121169b 0xf9c2754b51893a))) (q (q (w 0x255c4e7819c96a7 0x2d5e2458aac96ab 0x1a8a5acc75f0751 0x4144fb4b5b8fe2) (w 0xce419f81f093ef 0x2d7e4f983a896bb 0xa5c35286010c5d 0x2d8e1f6845896c3)) (q (w 0x2d962118057000a 0x18dc2994b6795fe 0x1a8a5b4c6a30fde 0x193c2a8837f131e) (w 0x2dae07d84e8931f 0x7c25b6c0250015 0xf145564b6f8596 0x7c25b8c3cd078b))))) (q (q (q (q (w 0x1dac3e44b738656 0x2dde12b8b758c0e 0x1f0636887c10bd1 0x257259ccb390b6d) (w 0x2a725bcc4d900f2 0xe440f84b7b835e 0x1814301899a96fb 0xb141c383b48c0b)) (q (w 0x1b6c3b983d096ff 0x2e0e2f58b0c9703 0x2da25c2c47d09cd 0x18925b4c55102a2) (w 0x14ca370c3ad0dc2 0x25b25c3c14d0aa2 0x34c07b496d81c6 0x13aa5c4c191031a))) (q (q (w 0x1dc41e94b8b804e 0x123e3c3848e971b 0x1fea1e9c01707a5 0x15ec1e0478788ca) (w 0xb1c0f845798af2 0x7241d4457b859a 0x139406e84a48ff7 0x1f143034b8f89d2)) (q (w 0xf742f685d28f8b 0x2e4e2da863c9723 0x11225cac2cf0769 0x18c21e9c44b07a6) (w 0x10a42244b97859e 0x17b45944b998856 0x10d42104b9b8776 0x2e4e16a8b92973b)))) (q (q (q (w 0x7c25cfc0dd0015 0x1e842af4ba18592 0x34424647a18eca 0x16da068c63d0c76) (w 0x11420b4ba38f6e 0x2da5d2c44d0892 0x73405b4ba7886e 0x2d4e0918b529753)) (q (w 0x187c312842f04a9 0xf0c27442558bbe 0x1a8c4c285a09757 0xea44c485a0930b) (w 0x176c20185d4975b 0x2ec614b80bc975f 0x6725d9c3e709d1 0x4640054bb58e7e))) (q (q (w 0x39208ec11d176f 0xdc44874bb981da 0x2ef60878aac9777 0x284a5dfc3cb09a9) (w 0xaac1d34bc18206 0x1a8c32c86570c0a 0x180c30f4bc38d4a 0xef41ee8b8e8c3f)) (q (w 0x2f1e07d8b84978b 0x15ae2b6856b0781 0x18fa2b6c7250475 0x1ebc4ab4bc985c6) (w 0x174c01682148f5f 0xc1417b4bcb8baa 0x42426d42f78646 0x17d41e04bcd8912)))))))) (q (q (q (q (q (q (q (w 0x145428583c0979f 0x2f4e2f885d297a3 0x2c325eac1231765 0x29fa586c5d30802) (w 0x17d453f4bd7898e 0xc240f84bd9877a 0x2f761b883a897b7 0x8525efc3710755)) (q (w 0x175c0148225063e 0x1b6c3bd45d789d2 0x20043eb863a97c3 0x2f96177832297c7) (w 0x7c25f3c5dd0b8d 0x199c0f84be98666 0x2fb62198b0497d7 0x2fbe2fd81ed0cdd))) (q (q (w 0xe6e1cd839d03e1 0x2efa5abc48316ad 0x20164028bbf890a 0x18ca4c6c98d0d45) (w 0x4040ce4bf1858e 0x2f865f0841697e7 0x174a5b4c37716d1 0x100457f4bf587c2)) (q (w 0x16fc2ed4bf788a6 0x2fee10e899a97f3 0xabe15786d10e61 0x1b461f1894709d1) (w 0x1cc61de86651509 0x26c5fec0970015 0x734036818697ff 0x135400d83d09803)))) (q (q (q (w 0xf5c5c74c0389ae 0x15422b4c05877a 0x30260908ace980f 0x1682605c64f0d45) (w 0xee43b847e58fca 0xe4e1cb8392981b 0x303e15382ab0db9 0x29b2608c1110341)) (q (w 0x17742ec4c138866 0x127409084e6982b 0x306621a8628982f 0x306e1e085f51651) (w 0x116260ec22b0c61 0x2c1e1f0899d160e 0x2c9a60fc1111229 0x10d43f34c2187ae))) (q (q (w 0x308e60c8b288fcf 0x2ca23f3c7e714e5 0xeec3478b270806 0x29f62198a7c984b) (w 0x15b2613c73505c9 0x17ac5fa456d8da6 0x13ac22885409853 0x30b61098b0e9857)) (q (w 0x30be10983e50bb1 0x2c6a618c4b90949 0x30ce1f084e901ba 0x30d607080d9159d) (w 0x30de2e984071289 0x2f4a61cc60d03e1 0x88c10a4bd387b2 0x30f621a84529877))))) (q (q (q (q (w 0x169433e861d0759 0x1b9c4c3891d0eaa 0x135a61fc9571002 0x121426a4c41890a) (w 0x31162008b269887 0x193c4d74c478776 0x40c2428926935f 0x16bc28f89a0924f)) (q (w 0x4045594c498b62 0x2dbe1628b6e9897 0x18a2626c6e506b5 0x2d72627c3c10872) (w 0x1a3c53f4c518c1a 0x31562b385a898a7 0x181262bc55b1309 0x1d262cc6590cae))) (q (q (w 0x5442994c5b886e 0x1a8c62c86a498bb 0x2e7e0148b9e98bf 0x13a2630c3e309d1) (w 0x156c5774c638a26 0xdfc2ad89d495df 0x2c8659084e898cb 0x1162633c3770d49)) (q (w 0x179c3024c6987c6 0x14145d646058bca 0xe3c1c681f0975b 0x54c0ab86da98d7) (w 0x31be1bd83a898db 0x31c614c829d0da9 0x31ce0aa81590db1 0x15c62ba85710781)))) (q (q (q (w 0xdac1d44c758b52 0xa6414e81e898ef 0x941438c3a98f3 0x31ee15a82909877) (w 0x128263ec09f08b5 0x86414a4c7f8972 0x11420a4c81949a 0x29a62608a689907)) (q (w 0x14c2642c2090ba9 0x13524c9c5a11326 0x2df2643c5370f1a 0xb0c0f84c89872a) (w 0x2cd61618b349917 0x62a646cb3d0a39 0x1b244ab4c8f82c6 0x323e0788c8e9923))) (q (q (w 0x2d0e15185df1685 0x1eee33e87bb0b8d 0x34e0c680d30321 0xa32649c2290431) (w 0xe1c4e94c958412 0x325e130862e93a7 0x6240c5826700e9 0x5342c7819e9933)) (q (w 0x32761ec83c09937 0x2a64fc4bd0cd9 0x1152650c0d900a6 0x1162651c3e30136) (w 0x114a652c3e30136 0x2f5c3434ca7883e 0x29fc5f78a8497af 0x32a6050800a97df)))))) (q (q (q (q (q (w 0x2e7c2744cab813e 0xad43174cad89ca 0x32c661884e8995f 0x7c2659c0db0015) (w 0x126c5314cb584be 0x32e64fc888a996f 0x174c2ed82290429 0xdbc0e083aa842b)) (q (w 0x32ee24e85be8383 0xf8c53c84b909d1 0x32fe1f085da997b 0xbda660c3e10429) (w 0x32c42754a87950e 0x7fc0fb8a389987 0x7fe16f863e83ef 0x18fa662c3d717dd))) (q (q (w 0x1cbc13d4cc78faa 0x332616f831284f7 0x2392665c4dd08b1 0x100c2744ccd8b8e) (w 0x1ba40304ccf880e 0x9c53040618da6 0xbda374c4eb09ce 0x2eaa530ca87004a)) (q (w 0x9c2ed4cd189da 0x193c33c4cd3804a 0x1a7a66bc91d19ab 0x308266cc9cd0c9e) (w 0xa845ef4cdb8776 0x28b651686a099bb 0x116266fc3db08b1 0x1752670cb290806)))) (q (q (q (w 0x304c2d74ce38bd6 0x339e21a842299cb 0x2682674c42308b5 0x10cc2114ceb87b2) (w 0x33be31a85be99db 0x812678c40307d9 0xfb2390c6cf0e42 0x3a40c04cf38802)) (q (w 0x17d431440e9829e 0x21962348864829f 0x33d6048807f1029 0x33de502851102e9) (w 0x284a67cc4690c49 0x44426b4cfb8122 0x226c0db881299fb 0x22040a5884a99ff))) (q (q (w 0x22340a588569a03 0x34162ad85a09a07 0x2aca67fc96519fd 0x1b1456e4d078222) (w 0xdc4528871695bb 0x3426048889494a3 0x922685c6d90e4d 0x2db2686c28d04ba)) (q (w 0x2db6148828d00a6 0x1292687c38703e1 0x19e229dc53b0976 0xad45b64a2d945a) (w 0x344e3f2867a9a23 0x894182831b068d 0xbe1f2802e9a2b 0xa3268bcbaf07d1))))) (q (q (q (q (w 0x128268cc22b044a 0x18346574d1b8976 0x347e1a181f09a3b 0x348623384771165) (w 0x348e2a4854b10b9 0x7c2692c23f10c1 0x14144144d278652 0x141441a4d2990b6)) (q (w 0x333c2fe4d2b91aa 0x34be2df85d49a5b 0x108621085410d29 0x34c60e384771251) (w 0x34ce443854b108d 0x344a69ac5750b5d 0x8341914d378c9e 0x30cc3428bf49a73))) (q (q (w 0x34f62e786869a77 0x7c269fc33903e1 0x350e1958d41864a 0x348c427855b11ad) (w 0x295652a88b49a47 0x208a6a2c64f11e1 0x330a6a3c8270c9e 0x96c0f84cc38d22)) (q (w 0x1c526a5c22b1a93 0x31026a6c36701b6 0x10444bb478f8f1e 0x8fc5ae44118826) (w 0x35461b282949a9f 0x7c41c282ed06cd 0x354e14282b1056e 0x1d26aac3611a31)))) (q (q (q (w 0xef42c14d578876 0x348c50c4d598776 0x356e6ac85ae9433 0x35762a184ed0b59) (w 0x357e2738af50249 0x334c6b0c2110525 0x34be3488d2e9ac7 0xa601180290525)) (q (w 0xaec6b2c2b503e1 0x35a623285a29acf 0x35ae14980550491 0x8ac11281eb1a32) (w 0xa8c2ef86209adb 0x35c62f5862a9adf 0xfaa6b9c9a10b51 0x35d62528b8f000e))) (q (q (w 0x8c46bbc4070bfd 0x17cc2ea4d798d0a 0xfa400384a09af7 0x262e4c5827e9afb) (w 0x5da4fbc4fb13ed 0x10cc5934d7f80b6 0x360e57f83ed1b03 0x279447186c11201)) (q (w 0x2a3c4cb889a93cb 0x15e41ce86b0932f 0x224427d882c873b 0x140168cac9b0b) (w 0x13d427d88369b0f 0x210427b88e09b13 0x14144194d8b9b12 0x362c4638d8d917a))))))) (q (q (q (q (q (q (w 0x20c427b88a89b17 0x3646090800a9b1f 0x2bf26c9c4e715ea 0x20ea6cac4e50806) (w 0x365e46088db09ee 0x18ba6ccc0550519 0x18143114d9b84d2 0x36666cc82929b3b)) (q (w 0xeec6cfc51d0b61 0x8b411482929b43 0x33861dd8ce09b47 0xeec6d2c42308ad) (w 0x36a62fb86309b4f 0x21b25f9c1a717e5 0x2e826d5c87908ca 0x29dc2d84ba18586))) (q (q (w 0x36766ce86249b5b 0x36be3b680850db5 0x316a29dc0e10a75 0x36246c64c5b80a2) (w 0x2f7e35e8bde9b13 0x323a589c58f1625 0x1adc6054c8f871a 0x33f62c98cfc9817)) (q (w 0x34e2620c58b1881 0x163c5c34d398246 0x2c7e2ca8b1e970f 0x2efa4b0c58f12c1) (w 0x14545e24bbf8b1a 0x2f362c98bcc9b1b 0x31ba5a4c1a71691 0x164c6084c6f8d6e)))) (q (q (q (w 0x32462c48c909823 0x35ba6b4c6c51ad1 0x1b243fd4d6f8d7e 0x27c61df89f08ff7) (w 0x3192402c58d1009 0x1adc5524c65838a 0x263e35b898e954b 0x26323c3c6c50f0d)) (q (w 0x1b045d6498d8d7a 0x321e2c58c86975b 0x2cb2493c58f124d 0x16543ef4b2d8b26) (w 0x2d163618b448fbf 0x2a2560c6c31581 0x4aa053c0a7000a 0x310a054c129000e))) (q (q (w 0x145460241298b16 0x310e3498cc28257 0x314a661c5871ad1 0x1af466e4c538d16) (w 0x1e1e2c3878699bb 0x2eea0e4c1c91759 0x1af45284bad8d7a 0x2d0e3638b4294a3)) (q (w 0x24a12ac6bf04a9 0x2e2a5ddc6d30dda 0x83417b4b8b8046 0x11fe23f8aac9ad3) (w 0x36c601685cf1925 0x36ce45c8467104d 0x36d640584671095 0xa346cc825f0491))))) (q (q (q (q (w 0x36e667884529b6f 0x16e26ddc3cb0b8d 0x11f453145b98f72 0xed41ca8d429b7b) (w 0x37061f584e89b7f 0x2fa26b5cd6b0519 0x369c1f64be98652 0x371602e84569b87)) (q (w 0x115c1e1840f190d 0x17545d785fe990f 0x23b42ef89009b8f 0x372e1cb8d429b93) (w 0x2a342d78a6d0b61 0x373625d85a894db 0x25da6e5cdcb0769 0x11a44564dcf8792))) (q (q (w 0x27c0054dd19036 0x37561bb8c0a9ba7 0x375e47485df11f9 0x376647285df11e5) (w 0x22f268bcd170bb5 0x376e46f88cb1882 0x23226eec5df11c9 0x37864628ddf8c9e)) (q (w 0x139a3f2c7e50cf9 0x3640b84de3897a 0x366401180a49bcb 0x36dc3174de78526) (w 0x2e1c4cc86a29bd3 0x102e20580389333 0x350a6f5c09d0171 0x350a6f6c3b50586)))) (q (q (q (w 0x37c61da8def870e 0x7c26f9c20f1b8d 0x12f43374df585d6 0x23ec32788f68cdf) (w 0x216c2a888d49bef 0x1d464b987509bf3 0x31024b9c64f10f5 0x131c5f74dfb8206)) (q (w 0x37fe2ef86789bfb 0x1b6a700c02d08b1 0xb041484e0381fe 0xe3417583669c0b) (w 0x38260b183669c0f 0x303c3b64e0b8712 0x32860118ca09c1b 0x3642707c4fb1881))) (q (q (w 0x59c7034d919a72 0x1adc3f98c0a9c23 0x385615b8c949c27 0x2d6a70bc16d16d9) (w 0xb7c18a4b5b8dce 0x255c3c0844e9c33 0x3876619800a9c37 0x387e45781fd10d9)) (q (w 0x2584710c14b109d 0x1b8e3718e23833e 0x3882712c5eb1795 0x1a146b94e2182b6) (w 0x16a2713c6290bea 0x182c53d86870d5e 0x17d46b946af9c4e 0x1a0431546af8d5e)))))) (q (q (q (q (q (w 0x38a616f888a9c4f 0x38ae08881011065 0x18ba3a0c1fd0e81 0x31445ae8e2d858a) (w 0x389e71386b098a3 0xb14717c30d03e1 0x2aee55d862b0d62 0x2a9a718c6c10f5d)) (q (w 0x236c41d86c10a0a 0x38ce479897f140a 0x236c71ac54b10a9 0x25fc41b4e37919e) (w 0x6ee40d88510376 0x21540e181bf1011 0x38cc0dd81f1066e 0x13403a41bb9c6e))) (q (q (w 0x7c203ac1910316 0x6ec03a81c38616 0x8ac1d982cf0b5e 0x38ce360893e8377) (w 0xa4271bc50511e5 0x38e600280250492 0x56c66489bd17e5 0x38f60a688469c77)) (q (w 0x220a71dc58f1c75 0x21ba71fc82d0206 0x21be715882b0206 0x38ae0fe81011071) (w 0x183430581bb0c61 0x6ee3458c511576 0x2aee1d786ad0c55 0x39060d781b31035)))) (q (q (q (w 0x2aec0dd86ab0c51 0x2aee0ee883a8377 0x207a721c9cf12c1 0x9ec38b4e4580fe) (w 0x391e35c86b484f7 0x2fca724c111062d 0x130c3384e4b8296 0x393e0d883a89c9b)) (q (w 0x376a728c0911159 0x12140ff4ddb8f22 0x196c39c87dc83ff 0x239232dc2fd05ce) (w 0x228239cc44d0796 0x2392406ca5d101a 0x9fc729c87703fa 0x23d43a9889e9cab))) (q (q (w 0x1b1c36188f89caf 0x396e0d888389cb3 0x266272ec2bd0769 0x26661bf85510d7a) (w 0x139a68fc33b1a3d 0xb0c1da4e5f81b6 0x398e1e5844c9cc3 0x399613582650175)) (q (w 0x67a733ca4d10c1 0x1daa734c15b00fe 0xdec5974e6b8aa6 0x187e235861e965f) (w 0x7c23eecc0f0fb9 0x1db2736c2b30572 0x2b82737c5570aa6 0x155c7354ae18a02))))) (q (q (q (q (w 0x80e00c82029cd7 0x39c62ea8da31b8d 0x188633c86990c41 0x182234cc07908b1) (w 0x5245804609885e 0x282604a8a089ce7 0xa4273ac5490b45 0x334c68b4e77813e)) (q (w 0x39ee0508a429cf3 0x115a5cfc41f173d 0x39fe04b8e7d883e 0x35ea740c1570d95) (w 0x1c4c3e24d7b8412 0x1a9451f83aa8e27 0x28fe62687168f8b 0x31362c481b916bd))) (q (q (w 0xa4a646cc8d0b61 0x7cc1454e8380f2 0x1ae423b8e749d0b 0x11dc2ad87ae9ceb) (w 0x3a1e35c8a05117a 0x2ed2744c10d0d95 0x1aec2c4815b0a92 0x3a3618281f09d17)) (q (w 0x3832747c263030d 0x946494e0d88d6 0x3a4e2a58c5c9d23 0x1b5274ac7270475) (w 0x17d43184e978e3e 0x28146c589389d33 0x3a763888b1e9d37 0x18bc50a84390781)))) (q (q (q (w 0x3a860fa83129d3f 0x1b54740c1531d01 0x3a260838e889d47 0x3a9658a8e9f0b5d) (w 0x7d416b4ea7859e 0x3aa611b823903f6 0x16c2755c5490d45 0x3abe2ba8ead94f6)) (q (w 0x1c6c2db4eb18b5e 0x194c31e471b8daa 0x3ace3db81e90b6e 0x3ad604580850db1) (w 0x1b5274fc4c11d3d 0x2346364eb79d12 0x39ae7358c789d73 0xee61dc87950a0d))) (q (q (w 0x18bc318860f179d 0xf1c23084488a0f 0xf1e3bd876d082e 0x2ea3bdc0fb1229) (w 0x1fc40b479580da 0x3aee08b800a979f 0x82a75ec543154d 0x7cc2e34ebf8462)) (q (w 0x19f4258865c8b8f 0x17b431844b18cf2 0x3b061518bac8cbb 0x2582761c5691675) (w 0x29ec2d64ec58122 0x3b260ed85ae9d8f 0x1aec2a48a991cd1 0xfc12c80609d97))))))))) (q (q (q (q (q (q (q (q (w 0x1a9407e80ff0862 0x2734564818306b6 0x1ea44a787050dca 0xfe0a583770f66) (w 0x18642c864f10b9 0x290212cc4f511e5 0x1cdc1744ecd890a 0x24042a488d48e6f)) (q (w 0x3b463bc88769d9f 0x26a2769cc1110ed 0x5b40054ed58092 0x1b4c38081609daf) (w 0x1c0636c8c7882c3 0x218276cc0a10525 0x33439b4edb8526 0x35860508d608e6f))) (q (q (w 0x218276ec11110ed 0x11cc7374edf96da 0xa344304ee18b4a 0x44456d87789dc7) (w 0xe0e3a8838295b7 0x23ea1e8cc0d07a1 0x282c430475188ee 0x293604f8a4c981b)) (q (w 0x25f2772c04f031d 0xdfc425497d80fe 0x260e4c188609dcf 0x582774c0911161) (w 0x35c2775c087011a 0x141a6b8c26904c2 0x28414a4eed858e 0x25f6150897c9ddf)))) (q (q (q (w 0x3bc636c87270479 0x202a587c5bf161d 0x348440f4ef380fe 0x21542ad88f49a43) (w 0x3bde2fb81f09deb 0x2a6a77cc71d10c1 0x273c7694a9b829a 0x3bee2f985d89da7)) (q (w 0x152477ec4671155 0x2d6a77fc5a10b4a 0xb343184b5b8a92 0xacc14842cd8bee) (w 0x41441d4f01847e 0x3c164fa88609e07 0x40c783c0910341 0x3c2e151890e9e13))) (q (q (w 0x3c363cd84d10a65 0x20824a5c94b0c49 0x10a420a4f0f80fe 0x27060fe89c09e23) (w 0x12a4213808b1b5d 0x14cc29a8c9b0916 0x2a9c4ef83f5129e 0x152c57387af0e2e)) (q (w 0x1b3c37b448b829a 0x122c42a4115822a 0xbf439b46f791e2 0x255c7868b549b5f) (w 0x152c54d4f0d954e 0x1e4429584d69537 0x14ae4ab8aa716aa 0x22c2789c5010ec5))))) (q (q (q (q (w 0x348449f4f1588ca 0x2e7602e8b9c9e2f 0x3c6641385491031 0x23424f9c9f31441) (w 0x1db278dc857029a 0x1c622aac5590aaa 0xdfc709455989fa 0x3c7e1b888f49e3b)) (q (w 0x2d52786c15b1e19 0x1b2446d4f2182b6 0x7f44c58e629e47 0x3c9619d81f09317) (w 0x23c2793cb2d0ed9 0xa8440f4f298d12 0x3cb6734881e9e57 0x28fc4e7827312c1))) (q (q (w 0x56c1b88957175a 0x3cc67408c709e5f 0x2302722ce4510c1 0x4444384f338222) (w 0x273c64d4f359176 0x1a8c2168b769e6f 0xb1c3ca4b778d3e 0x3ce60a688548f2b)) (q (w 0x277c79dc4270a69 0x3cf62a38ae70f5e 0x7c279fc2130015 0x84c01747958f2a) (w 0xbe019811b0136 0x3d06002800702e1 0x39ba76bc16f1dad 0x1c0bb4f43965e)))) (q (q (q (w 0xda41364f45800a 0x3d1e0ad886884db 0x2d527a4c06f0311 0x109c76a4f4b81f6) (w 0x3d3635e8f2e9dab 0x2b92785c6c71e15 0x2d5c2994f4f85be 0xa8c4774b578a6a)) (q (w 0x36ee0fe8dba9ea3 0x3d4e36484f50cf9 0x22c47aac46511dd 0x13cc230893e9eaf) (w 0xb7c24286409eb3 0x3d762a488ce9eb7 0x4a44784f5f91ea 0x5740af86d89ec3))) (q (q (w 0x3d8e240876282bb 0x373e26b8dcf09b1 0x15143b685e10cf9 0x65c0848aa70db6) (w 0x13d404580851b9e 0x20044da86e70fc2 0x167c0ca8f3a9b9f 0x277c6e78547154e)) (q (w 0x13d43738ae70f4e 0x373e0d688488b3f 0x18aa79dc60b1639 0x64c2994f6584d2) (w 0x23927b3c4851882 0x67a5dfc8b1177e 0x2e841da4f698296 0x23bc62888f29743)))))) (q (q (q (q (q (w 0x1b0435d8f6b91ea 0x3cb6796888a9edb 0x213c04881ad1c45 0x23ca7b7c8851156) (w 0x37fe47288ef1bfe 0x1cfe2a5873f1935 0x202a7b8c1b7103d 0x207a7b9c1ad036e)) (q (w 0xed27bac8ef054a 0x326c7b74f7783b2 0x3dee4b088929ef3 0xed212cc2591181) (w 0x24444049d193a2 0x22cc15288149efb 0x1cfe232873e9eff 0x211a7c0c1ad1591))) (q (q (w 0x3e0e7118f799ef2 0x202a7c2c1a910a1 0x340c15288110296 0x3cb679688ce9f0f) (w 0x3cb27c4c1ad10a9 0x39827c5c957139e 0x11dc49f4f8d870e 0x3a1e74388169f1f)) (q (w 0x196a765c1b71d95 0x2da435180c5095a 0x27340c087ef170e 0x1c24381874913be) (w 0xddc03f81a91936 0x6e40d9882e895b 0x20d4762882c8cb7 0x40c2954b699062)))) (q (q (q (w 0x2a6c42d452b89ee 0x6b44144f9191aa 0x34045aa4f938366 0x20c428288b69f2b) (w 0x1cfe048873e9f2f 0x3e664088ec51031 0x189413f85e70e41 0x3b144684721854a)) (q (w 0x24a43904f9b911a 0x23540ad88908e43 0x3e7628288909253 0x34ac7cb8b691d8a) (w 0x209428288089f3f 0x16842d18f9708ce 0x3e8e03f88109f43 0x3e9642185051201))) (q (q (w 0x20b27bccf7d1ef1 0x40c67d4f9d9f3a 0x3ea667a8a129f4f 0x22e27d5c55b10b5) (w 0x36ca7d6c84b0ab6 0x36ce2d285a10a92 0x3b14425803f1171 0x3e927d7c7b3129e)) (q (w 0x24027d8cfa10a92 0x3ec46d94fab9f56 0x3ece081883a9f63 0x363e6c78fad0b41) (w 0x2a9a098c1310301 0x2d2442e4fb59432 0x244a7dbc8431192 0x16842d18f9708ca))))) (q (q (q (q (w 0x6cc4044fb98b2e 0x34c44574fbb836e 0x20c445b88151166 0x231c6f086a29a63) (w 0x326c4244fbd9192 0x63426480f69f7f 0x2a6448a44c9830e 0xb146904a998a92)) (q (w 0x74c7d44fc18586 0x40c7e08395076a 0x4bc2678d8f03e2 0xe540e983b49b1f) (w 0xc947d38d8e9f83 0x2de26c7c93d0b4a 0x2de64008a13136a 0x7c26c7cd8f0206))) (q (q (w 0x363a7d3c8551f82 0x2a644554d8f8366 0x33ec7ca4a999102 0x363e27b8d8e9f2b) (w 0x20042ef891d0cf9 0x3f163448d8e9f87 0x24527e3c68b1b1d 0x22ac45a8c41136e)) (q (w 0x6cc7e38cfb1102 0x3f167e2810309ee 0x40c27b81b316f1 0x1a346c74b799f8a) (w 0x24fa5bcc32b16f2 0x329c0054d8f88ca 0x2d4c56783e10242 0x16947d88d2a994f)))) (q (q (q (w 0x34840cf87070f4e 0x6440a481d319ea 0x34ac77f4fc5831e 0x3e847d88f1911ae) (w 0x1e9c57188f29dff 0x2b8e2cb8a190e0e 0x3de47b7815b15b1 0x165c50c8ae31f3e)) (q (w 0x235a7cfc1b3025e 0xecc7474f7b9ef6 0x11347bf4e8f872a 0x33d449a8efe9eff) (w 0x22e47cb8a98926b 0x34847bf827e9533 0x1c844794f7f99ea 0x3e6c7cc844b0092))) (q (q (w 0x253c3be8a17033e 0x1eb407e80ff0e5e 0x24d469887b30f4e 0x4bc67a8d211dfe) (w 0x1a47e247218366 0x1fc7d747ad872a 0x34c67c18f791ede 0x3e6618f84e30bb5)) (q (w 0x13a47cdc5cf0c61 0x2e465c882c50a4e 0x3dfc16181d3017d 0x7c397877d0786) (w 0xeec3d987a7128a 0x1eb42a1857d1f72 0x84c00580691722 0x3dc7cc832303e6))))))) (q (q (q (q (q (q (w 0x124c3228f9f03e2 0x4bc2cb847d093a 0x6cc5bc868f1182 0x2b8a00fc32f064a) (w 0xb0c04881a11f82 0x4bc49a8a9903e2 0x130c325477d8366 0x139c1ee85d10a4e)) (q (w 0x165c00f832309d6 0x3ec5bc88c1025e 0x1a3c192832f0efa 0x33d45808efe803f) (w 0xed40c781d30292 0x1682261c39500d2 0x130c50c8ae31a62 0x131426081f1058a))) (q (q (w 0x139c293800b09da 0xc6c6e38baf16a6 0x7c17886470c92 0xc94197877d01f6) (w 0x1a3c460812f0b2e 0x1c8200fc1b316f2 0x3a3c50a83b503a6 0x7c407b8527072a)) (q (w 0x29ac23e84931f3e 0x2a240038d871e8a 0x165c13783110646 0x7c5bc88c1025e) (w 0xcbc192877d01f6 0x3ebc7b744c38d1e 0x28645718fb91ef2 0x2ac16180bd03a6)))) (q (q (q (w 0xefc0f887ed0e42 0x1ba401083df0a4e 0x192427584e714c6 0xc943be80fb0986) (w 0x165c188801f065e 0x2de434788c1025e 0x1d4200fc32b0366 0x16942d08f191eba)) (q (w 0x224c0ad88d687bf 0x3e747c08d288987 0x1c8650c8ae3154e 0x2c1c4ce84350c5d) (w 0x3c623bec2cf0ea3 0x39d441247ad80fe 0x3e942828d2b1226 0x2b3a49ac12f0b2e))) (q (q (w 0x30dc2744ae38c92 0x35e43be89ee9603 0x32fc2ec86451636 0x48c18f826f07c2) (w 0x2de4347801f1182 0x39d61df8b289a63 0x1c82747c26f13dd 0x1c860d9812f0b2e)) (q (w 0x1a61ca8069031d 0x131c0f8800b15ae 0x138c32586710996 0x2cd2265c8c11d1e) (w 0x132c0f88b3583a6 0x48469885bb0e42 0x3ec18e88c10246 0xcbc192868f16f2))))) (q (q (q (q (w 0x2cd442644cb803e 0x3b2c2d08817007e 0x220c0f88d8b0a92 0x4bc2cb88bb1192) (w 0x2b4c191403f8366 0x1c8657183e10efa 0xc8c54483e315a5 0x139c73a852695c7)) (q (w 0x34b45cb8ae30c92 0x165c1378c250e42 0xfc265801f025e 0x2de43478325065e) (w 0x336c32289448e43 0xf7a571cacf07c2 0x253c7964935926a 0x1a3c0d989350f66))) (q (q (w 0x361c6d38526926b 0x2a240028cbd0136 0x2cd47da4c258646 0x13b4698c1f119b7) (w 0x39d62cb864909ce 0xe455e840909d1 0x24d473a8c248813 0x132c01f872115c6)) (q (w 0x6cc097859704de 0xc9400f868f16f2 0x56c408401f865e 0x6840ce807f1032) (w 0x7e195801e807f 0x7a265c3bf0a4d 0x28340f8401f8d22 0x27bc1eb8ab90bfa)))) (q (q (q (w 0x4d42d080e70a86 0x1c2c38386fb0f4e 0x165c698472181f6 0x20945528826926b) (w 0x28360d0807f1046 0x6cc0f88b351f29 0x38dc3888a0c9573 0x2e2506c0fb0366)) (q (w 0x25c03284550042 0x24d4161800b083e 0x48c55c8e3703e2 0xc9450688c10242) (w 0x7c5bc81b3025e 0x1502010c32f01f6 0xf84569406582d2 0x16fc65f8420941b))) (q (q (w 0x108469686308843 0x13041df81f1058a 0x13ac27384010a4e 0xc8c00480df01c6) (w 0x3e6c275442185ee 0x7c41628b910922 0x1a542df812f0b2e 0x165c09783250842)) (q (w 0x13a425c8ac49573 0x7c40168a6b058a 0x108455c82171a5a 0x165c13783251182) (w 0x2de400f8021065e 0x2a944624217825e 0x23244638d8b0843 0x22344b088d09573)))))) (q (q (q (q (q (w 0x23ec55288f6957b 0x16942328fac958b 0x2b147d54ad38b42 0x3c5a569c5a115a6) (w 0x6cc19782171c6e 0x2b4c2828faa9723 0x7c459a893d1f72 0x4bc0d9832f064a)) (q (w 0x2b4e5c88217003e 0x2b4c580c3e11601 0xcbc10b88c10b7e 0x865bc801f0042) (w 0x24fc49c84771a8d 0xcbc71b88f3158a 0x2b4e10b801f0366 0x19f4030855b1b91))) (q (q (w 0x2b14400891d1272 0x38dc030c5a11f56 0xc940f88b35127a 0xcbc10b802115a6) (w 0x2672010c01f0366 0x251458d8bc5173e 0x85e6e383e1186e 0x2a1a569cf3f05ed)) (q (w 0x2c6e17b8a611c02 0x25b417b802d150d 0x8619580209723 0x7c466d893d1dfd) (w 0xcbc34981b3064a 0x2e7e2cb812f0042 0x1a4c2cb877d1571 0x28365068cbe8efb)))) (q (q (q (w 0x9bc5cf877d1572 0x7c2df832f16f2 0x1df62cb812f0042 0x24e2612ccfb116d) (w 0x309461bccfb14aa 0x309619781b301f6 0x336e69682c50c61 0x30941928ab903e2)) (q (w 0xcbc5bc812f0b2e 0x682612c01f0efa 0x24f439085a10f5a 0x9bc07d89350246) (w 0x4bc5bc8ab90366 0x336c00f866b0b2e 0x1a4c1928ab903e2 0x165c3be832f184a))) (q (q (w 0x8400f8b79025e 0x1df618f8dc68e43 0x85a3d6cac511f1 0x2c0249ac8c10b7e) (w 0x2e7c49a88c10b7e 0x1c8400f8b79065e 0x20846a3892e926b 0x18255cc8251282)) (q (w 0x261c19281f1166a 0xf7a5cfc32f12ae 0x255c4c38b9f0d26 0x7c0d98721126a) (w 0x38da00fc32b0042 0x7e00f8021865e 0x28aa1efc3e109d1 0x183471647218dce))))) (q (q (q (q (w 0xcac19281f1126b 0x2e7e2ee87209457 0x22aa515ca2b003d 0x6740488f7d02b6) (w 0x39cc0344c258342 0x34840f18cf50b4a 0x1c4401f40698b2e 0x214c54d88cc99b7)) (q (w 0x235439f885a9537 0x149a39fc8b711f2 0x34c627384eb0802 0x1df2716c689003d) (w 0x28ac2df832f0656 0x35e42e9477d9c5a 0x1c447c14e7589ba 0x1c4659a80b900f2))) (q (q (w 0x9ac13283b500d2 0x12ec0f883970d62 0x1a656984a5097e 0xf043088ebd0d61) (w 0x7c41cb8069092a 0xc9473a8bc5193e 0x371c10984090d16 0x1a619585bf065e)) (q (w 0x33d42d28e73031d 0xed43888d2103c6 0x1304358826b04ca 0x139c69887cf098a) (w 0x10240f8839700d2 0x165c3458dc70426 0xcac19783250b7e 0x2de40d9812f1182)))) (q (q (q (w 0x1df400f8e2d1456 0xcbc58088c080d3 0x16fc5bc877d00d2 0x860108a2b1c5a) (w 0x1c8404885df115d 0x2cd439f8f8312aa 0x24fc55389cf1a42 0xcac0f8868b12ae)) (q (w 0x2c82034c325065e 0x11944ab80fb0f02 0x362c7cb809119f6 0xcbc27685971226) (w 0x7c0d9812f00d2 0x2212034c0211456 0x378c336412f9a66 0x74c0c544098f9e))) (q (q (w 0x25547e18a9a898b 0x13122d2caa71f22 0x52407385a50732 0x1bf45aa813519b6) (w 0x6cc553854312ae 0x1e4711812e81cf 0x37c06a8457031e 0x18441358a890846)) (q (w 0x2c6c0f880070012 0x10241c985430d62 0x273c34580e701f6 0x165c4608957154e) (w 0xcac192826f0366 0x1a41978e37065e 0x7c5bc8e2d0042 0x7e00f868d1456)))))))) (q (q (q (q (q (q (q (w 0xb2c010c5ef0c61 0x39e24c8ca680d3 0x2a4200fc01f1075 0x20c2204c02b09c2) (w 0x53444245a588ca 0x1c3a388c8470cdb 0x3bd4553470f80fe 0x23540a584ac8e7f)) (q (w 0x2404448882510b6 0x1df627a88c0895b 0x252a3e7c07f1ed1 0x1640c3494b8bbe) (w 0x24544274955809e 0xcb400f4a2b9592 0x25664ac827c803f 0x2a46405847710ad))) (q (q (w 0x2a6e41684f71105 0x2a4649f8ae91521 0x2a444138f8f11f5 0xb147b283b49523) (w 0x177458dc1f115a7 0x1f8452b8faa9643 0x27a25bcc6e7154e 0x8cc20549e9872a)) (q (w 0x102e137880c8467 0x3a4a406c5911cc5 0x16247c04c9f8b0a 0x254e3638952994f) (w 0x2b8230fc6b90c3d 0x1aec3a74ae18b0e 0x336e25c8dcc8e9f 0x3232683c5931a0d)))) (q (q (q (w 0x16447844c8d839a 0x26e62c989b88b23 0x2ed24bec1b512f9 0x162c39c45898b12) (w 0x28b635b8a2c8e73 0x2d6a5dac6c91899 0x1aec5774b5b8d76 0x31362ca8cfa95df)) (q (w 0x386a3c7c5850f1d 0x165474e4cfb8b1a 0x162e2c58f669a63 0x2f0a6cec6b71b39) (w 0x16142454bc38d8e 0x2b863608ae08917 0x39a26e6c6bb1d55 0x1b0c5a04de38b1e))) (q (q (w 0x16162c28b5a9683 0x2d5a0e2c1c515dd 0x161c1e3458d8b1a 0x122e0d6848a878f) (w 0x350a2c3c4670895 0x11dc55c4aef96fe 0x230c6fb8a829573 0x32c25abc83d11f2)) (q (w 0x266a5adcb8b004e 0x18343174b8b8ca2 0x37de4f58b729963 0x236a70dc32b1a59) (w 0x2f044214e2d803e 0x38de6a3864f00fe 0x20ec5e0c07f1781 0x10844644e63903e))))) (q (q (q (q (w 0x21045e088c68843 0x193c47a4bc1904a 0x39ce27d883a9cd3 0x774731ce631181) (w 0x39d60d28e2d03be 0x3a4e41284fb1011 0x2a9274ec1031591 0xda4755ce131aba)) (q (w 0x21342a88e129d7b 0x232446388bb1912 0x343c5d04ecb86d2 0x121459b8c5c9743) (w 0x2cde46a8df91122 0x343e1da8325168d 0x2cdc4804df98656 0x101c5364b3790b6))) (q (q (w 0x255a77ac5b10c66 0x362c41b81031bb6 0xbbc70548bd917a 0x1c845528dc89c17) (w 0x21040d78bc09b93 0x2dec4214bc1904a 0x2dec41f4f09954a 0x24e46f08d471e12)) (q (w 0x160c70584c90292 0x16c42d78b1509da 0x255c4e78325151a 0x2dee7db88d6962b) (w 0x98c12d8b151781 0xed4195826f05a2 0x322c73a801f117a 0x39d4192832b076a)))) (q (q (q (w 0x20640d7883485a3 0x23145a48858962b 0x6bc4054b49907e 0xb466f782d09e13) (w 0x1fc78bc1a91935 0x209c46b885d1e33 0x234c78c88589e7f 0xcb41684f199046)) (q (w 0x3d1627685b085a3 0x40c5924f5d954a 0x210c44988d7164b 0x378a7b2cf5d104e) (w 0x205c44188bb035e 0x2c944694de39066 0x3d9441f8823111e 0x7c41618bc11bc6))) (q (q (w 0x39d41da832b064a 0x273c00f88bd05a2 0x3aac5bd4b2592ae 0x32241b48957139e) (w 0x2dec6448b3696f7 0x32245a44b379d96 0x2c941958b3711a6 0xb4473a8957139e)) (q (w 0xb46196801f117a 0xb4245ec1a710b9 0x362c5524b258d26 0x7c4708b3791c6) (w 0x6bc71b8a829693 0x3d7446488271086 0x2d245e086e70fc2 0x150c2d74b7b9cea)))))) (q (q (q (q (q (w 0x217445e8ac89783 0x224c0f881030722 0x98475e88c91086 0x3a721c8c957139e) (w 0x210c449885d117a 0x2dcc7558b351192 0x37b41b483911516 0x2c945a48957139e)) (q (w 0xe4673a8b7b0656 0x2df25a4c1a71591 0x40c5a4885b166a 0x231c42088911bda) (w 0x39d45bd832b0722 0xe465928957139e 0x21645bdc5690b5d 0x231444781031692))) (q (q (w 0x7c1c888df107e 0x255c4e782d11cea 0x237a168c32d164a 0x3c221c8c8e1166e) (w 0x398c42ccacb034e 0xb44167832b1912 0x231673a82d11bf2 0x2a2c5b982691de9)) (q (w 0x7c1c88df9118a 0xcbc19682d11cea 0x31041e588cc85a3 0x2efc467439189b2) (w 0x388a462c8f31ce6 0x2c964ab8acb939e 0x159c4d08c450b61 0x26d454688c5166f)))) (q (q (q (w 0x255c4e78de31002 0x2cdc67a48c58ace 0x23146e381f304fe 0x1ad44d585bf151a) (w 0x236c2d781f10586 0x1a3400f832d052e 0x39d4192832b076a 0xcac1c988f105a2)) (q (w 0xb441928df705a2 0x29b2168c32f1cea 0x1daa462c5b1188a 0x17940f48d9d08de) (w 0x1c8432c86570bce 0x207c41d84fb1506 0x1f3447988f51182 0x11be47786e70fc2))) (q (q (w 0x11ba5bec4691019 0xa5c6a0824d0586 0xcac73a83b5065a 0x231654688c4988b) (w 0x39d41958d0f1889 0x317a1d7c3af151b 0x31161f785af0a86 0x317e5468def1115)) (q (w 0x1c842f38c451599 0x1fc4460883b09f6 0x11bc47988db0dce 0x23d4133824d003e) (w 0xebc196832b1a82 0x23bc73a8a8d06d2 0x1dac2ae8c6688df 0x1c840f485e50c0a))))) (q (q (q (q (w 0x2a0c27d86590cae 0x207c4608fa71076 0x23d437387f10fc2 0xa9414f829b11e6) (w 0x39d4196832b1516 0xebc62f846f11de 0x362448487208537 0x16c452c8acc853f)) (q (w 0x7a42ae876a875f 0x157673988c088df 0x2b4c47985dd0e42 0xa6c73a832b03e2) (w 0xb4214dc32d064a 0x16ba14dc29b0d12 0xadc43042d18ace 0x2a36349888a94b3))) (q (q (w 0x24fc56287e11571 0x2b166c581a50dce 0x74c37387a700c1 0xcb46c581a5158a) (w 0x74c55c406191b6 0x2a9c49f87e11f56 0x18447088f90dce 0x37cc0d2832d1b16)) (q (w 0xa6c430832b0b7e 0x220c27a888680c3 0x2ae64a78e229107 0x375a001c003184d) (w 0x20e2562c7211b92 0x210a569c8bf09f6 0x378427d883f0c9e 0x2b1456985df0cf2)))) (q (q (q (w 0x77437387e116ae 0x210a030c8f300c2 0x309e414883f1baa 0x1842df8df310c1) (w 0x215a030c32b0536 0x236a622c83d1d3a 0x1a4c2ee8a190fca 0xa6c43082bf0c62)) (q (w 0x23cc6c58061034a 0x382c5b683668fcb 0x97c14687e50636 0xafc192862f03e2) (w 0x184196832b10c2 0x2a9446f47e58536 0x23cc6c58b7911c6 0x3b825bcc2bf034a))) (q (q (w 0x43c41b880918da 0x67c34f8e3f0206 0x253c4e689870342 0x19ec3f587e30fd2) (w 0x23c447a88c10c9e 0x1e45bc81d311e6 0x7c4300825f0522 0x218415f83250c5e)) (q (w 0x362c19581a50fca 0x1f9614d8061065a 0x7c45bcc25f0c5d 0x18bc1348a2298bf) (w 0x7c41038d6a9a1f 0x1f961d887e49b13 0x108c229896b0c61 0x183c1b38053014a))))))) (q (q (q (q (q (q (w 0x18bc106831b0d26 0x7c411f828d0522 0xafc0ef832b064a 0x372629e85a89b3b) (w 0x23c43f1854319b1 0x177450a867d0b52 0x23cc2ae86310fda 0x83c300860f11ea)) (q (w 0xc940f88a010c5e 0x218415f81dd0656 0x18603087e50536 0x37c23f1ccf10c61) (w 0xa6c0308861153e 0x3dcc7c2881a8fcb 0x1eb456288f29403 0xcb412e89a51b16))) (q (q (w 0x2a7c54583b5073e 0x336654f8dbe934b 0xa6c43087e5134a 0x2a7c43049a580c2) (w 0x2b143d64dbf8536 0x361427d8c26958b 0x16b42a187f31f7a 0x23cc1b48ac509da)) (q (w 0x1f944d28b73072a 0x36fc19683b51516 0x16fc6f947e580c2 0x218419587e50fe7) (w 0x2a2c0f847e58536 0xcac43082bf134b 0xb146cd83b4984f 0x1843f28c271b37)))) (q (q (q (w 0x74c42940618536 0x1f9649f8ae91282 0x16047d581d31049 0x15747e14dbf954e) (w 0x20e474e88528abb 0x22326eac8bf1112 0x216a622c8c3188a 0x231c42088911d3a)) (q (w 0x3754622855d1bc3 0x37b654888da9bc7 0x23426f7cd8b1f85 0x23ec46e87b10d1e) (w 0x1f9446c4df1834a 0x23823f2c1a511da 0x37c43f28def1b7e 0x1b9c3d381a51b16))) (q (q (w 0x273c74e88548fcb 0x222c41d88c112ae 0x69434887e503ae 0x6946f647e580c2) (w 0x37b6743884c9b7f 0x37b46f7c4f511b5 0x7740e781d9034a 0x238c27a88c89bdb)) (q (w 0x7646df8ded1be3 0x2a426dfc1dd039e 0x36fc46188dd09ea 0x7740e781d9034a) (w 0x16823f2c7e511e6 0x3ec5094a918a92 0xcac6f986470646 0x1f94107829300f2))))) (q (q (q (q (w 0xa6c43081a50766 0x3f0c47647e580c2 0x319c126846e9b7f 0x22244298c5903e2) (w 0x179c2f286590cae 0xcac33e867b1f86 0x1b9c3f887e1064a 0x2b4a237c0610d22)) (q (w 0x11be479846f0aba 0x11bc480855d11d9 0x1f9414d886119b2 0xe544e2446f91de) (w 0xed46cc8d0c8abb 0x11ba4e2ca9f041e 0x21843f289c5065a 0x11be030829b0d22))) (q (q (w 0x18c451182291ad5 0x319c55c87f88fcb 0x23d403c88550aa2 0x238255cc8cf034a) (w 0x24743d38a571522 0x362c4b0870b0e0e 0x222c4678ab903ae 0x9a447a83b5034a)) (q (w 0x180412f829100f2 0xafc34787e5195e 0x11bc14d869110c2 0x83c6f44a5780c2) (w 0x295c3488861057e 0xcb4030846f0536 0x11be6a2867880c3 0x23d437387e11bba)))) (q (q (q (w 0x214252bc8f311de 0x1a4452b4a91834e 0x31665058ca89573 0x236a5b5c3c316d5) (w 0x23947e184ed0b62 0xc9438e8861003e 0x34a4428471d8766 0xddc2a881309953)) (q (w 0x75c42a815b1456 0x1a3c2d888cf034a 0x1c14276850511b6 0x20ec38b8fc3129e) (w 0xcb452b8ab91116 0x31a44e1800a8263 0x1e404088671172 0x75c7bd88271e7e))) (q (q (w 0x1a3c2d881a503be 0x13b47d28c1711c6 0x7c438b8fc3129e 0x295c55c80610262) (w 0x1c74195832d064a 0x4c647988ef11ca 0x29da382c50f0b61 0x8a410b471d9a6a)) (q (w 0x85e5fa8cbf1602 0xa9413f81f31b8d 0x16fc38b872f103e 0x236c0ef89c399ea) (w 0xcac2df8217003e 0x295e030813110c2 0x253c58f86931e35 0x23740ef88210e2e)))))) (q (q (q (q (q (w 0x295c4598863003e 0x4c42df8217034a 0xcac6f94a5780c2 0x295e09885bf14ae) (w 0x2a9405881331075 0x340440f88f108d2 0x253c378819f1f0e 0x2c67d48cf50e2e)) (q (w 0x209c099c14b1a61 0x2c4449885d1172 0x77c058c5bf042e 0x218400f832d11b6) (w 0x295c0d2813100c2 0x1bc6098832b0fe6 0x77c681870f1041 0x694430801f11ba))) (q (q (w 0x295c19586f10fe6 0x52c1ac46f18262 0x48c4f7470f86ee 0x27be34783e115c6) (w 0x1a3c4f78cf51649 0x69446d81df1116 0x1bc43488861003e 0xc8a4f7c0610262)) (q (w 0x37cc6cc8647169e 0x27bc107832b0766 0x1bc609880610de2 0x1eb646e8f450f59) (w 0x218400f832b1386 0x4c437885bf042e 0xc943788ba100c2 0x2c43d649c38656)))) (q (q (q (w 0x99c1d740b190b2 0xc9464583b51452 0x2c43d6c32b065a 0xcb4378813111b6) (w 0x270c430801f00c2 0x270e0d3883a8163 0x39c2ec831f15c5 0x52c43240e787c2)) (q (w 0x176442a881f0786 0x2196477888b1162 0x219444581f30dc5 0x1b8e67a88591eea) (w 0x218400f87ad11b5 0x17fc073868f0dc6 0xcb419588db0e0a 0x2c43488861003e))) (q (q (w 0x2c6378813100c2 0xa341b0825d1451 0x2c41078a9f076a 0x2182058c1310de2) (w 0x75c46d40e79c5a 0x218400f80b10bff 0x1bc629988ce8dc7 0x1c742d8470593be)) (q (w 0x18400f88db0e3b 0x2c605886e310c2 0x4c4371c32b0fe5 0x36645a747ad8162) (w 0x1a4419189c50766 0xcac6f987ad0c8e 0x4c403080b1041e 0x13b45c240b191e6))))) (q (q (q (q (w 0x219c00f88e28263 0x183c61085fc8c8f 0x18bc3188a230d26 0x1fce6c383228f5b) (w 0x11f431f82d51512 0x193c55284ed09ce 0x21943498f1890cb 0x1eb467a8a1301f6)) (q (w 0x273c0d2832b0766 0x218457387d512ae 0x1eb647a80b100c2 0x1f5450980fb10c9) (w 0x206c46f8ae700fe 0x75c3238861003e 0x191e0d280610f5a 0x2bbc32381df01cd))) (q (q (w 0x2a8433c46478162 0x1b9c3f0864f0f5b 0x21961d988f11037 0x224c42e87cf104d) (w 0x39c0eb81df10ca 0x6944308957139e 0x35023e7c6470162 0x2d1c40d486793d2)) (q (w 0x2c419588f1064a 0x386c5cb88269037 0x22f40cf80fb00fe 0x2174421814b1692) (w 0x255c4e7881b1126 0x191c430832d0162 0x27a46a1464780c2 0x23cc3e786470162)))) (q (q (q (w 0x1e44f18cf48c8f 0x193c1d987ac8f9f 0x1f844e78f191e7e 0x236c0ef86e712ae) (w 0x17fc058801f0d26 0x21723d6c861003e 0x219440dc8931ed2 0x77c3e78957139e)) (q (w 0x191c03080e7034a 0x17fc3d688610162 0x17fe4798861003e 0x193c1928b210cf1) (w 0x255c3f089cf1036 0x1f3c42c88f10dce 0x1eb6577832d0656 0x2b34317826b1451))) (q (q (w 0x19765ca82cf0cba 0xcac577832d0f5a 0x2c403086470bfe 0x206e75385b08f5b) (w 0x219c3d647cf8f9e 0x1eb605885ff0656 0x158c2b28b9b0781 0xcb432e84ac90cb)) (q (w 0x21942a18aef0622 0x2c400f88e10b5e 0x17fc43087ad10ce 0x12b605886470656) (w 0x211c408807f1935 0x6947c545ff910a 0x2184073868f03be 0x3e2a323c4ad0d22)))))))))) (q (q (q (q (q (q (w 0x9a4514465d90b2 0x19745ca82cf0c5e 0x191c3478861065a 0x219c25680b10d22) (w 0x12b605886470656 0xb9c30387670e69 0x1a8c11b84310606 0x60c0c080e90d4a)) (q (w 0xddc387855106b6 0x233c47a88551076 0x60679c88ce81d3 0x34b40c1c0791b45) (w 0x34a407d86311936 0x255c3d88b55139e 0x60419688db11ea 0x12b434982bf119e))) (q (q (w 0xb9e0d280b100c2 0x3164052816706cd 0xa44705820d0636 0xb9c65a81d3051a) (w 0xcac6ce83250c5e 0x2c425682bf0762 0xb9c5bf8c2685cf 0xb9e256826f0162)) (q (w 0x36dc18f8e1b0c61 0x12b417382bf0c5e 0x3022030c0b100c2 0xc9462f42e7893a) (w 0x184107828d0656 0x18605884ad057e 0x15cc59b40b18d1a 0x216471185fe8607)))) (q (q (q (w 0x7c4161830319ea 0x236c2d785670aee 0xcb41958957139e 0x7c03083b3064a) (w 0x3cb2181c0b110c2 0x273c46d81df0d16 0x218400f806112ae 0x372c00fc1a50162)) (q (w 0x10fa181c0610606 0x3f0c6ea406b80d6 0x20721d8cc451bc2 0x261c14f8fc30b02) (w 0x266a14fcd8b12ae 0x28ec329893f08da 0x237441085e10bc6 0x1c8414f88e711ee))) (q (q (w 0x362c400891d1d36 0x23842c08824853f 0xec40e9829f11f2 0x6946c581f1049a) (w 0xa7e4ab8987139e 0xcac14f81d71bc5 0x255c4e78325065a 0x237214fc1a50162)) (q (w 0xec647c88c309ea 0xa7a218c8831121 0x2dca14fc0610d12 0xa7c1928303138e) (w 0x271c6a1429f80c2 0x12b67e188d8887f 0x179c6eb86531715 0x7c412687211272))))) (q (q (q (q (w 0x2a9c49f842b08e2 0x152c46a44ad895a 0x20940e9885b0d16 0x6944708aa70b02) (w 0x12b22f0c957130e 0x69419585e1064a 0x194c49d44ad80c2 0x1c8449c8a3b0bc3)) (q (w 0x1f842158d41049a 0x23743738aa7127e 0x12b447c88e711ee 0x18434481a50656) (w 0x12b60308303087e 0x178e1e181f31405 0x12b4282832d1075 0x35ca256c8f311b6))) (q (q (w 0xc41ff45e794ca 0x120c38c85e508ea 0x115c212840f0a6e 0x1dc41ea85e714ee) (w 0x1ec46686cf0d96 0x1e6c0cf868b00f2 0x3f407f88af139e 0x34c44ab880101f6)) (q (w 0x20e4508881d16aa 0x6942678fc311d2 0x12b40ef81dd03ae 0xc60588061053e) (w 0x23ca1eac1f31485 0xc603086890062 0xa4a1ffc0b11115 0xf0c50181f30766)))) (q (q (q (w 0x28ac03c80fb09d2 0x273c0d2868b164a 0xffc40087bd12ae 0xc427684ad03ae) (w 0xffe0308303053e 0x34c407d85e7115d 0x11d6508881d16aa 0x2c423a83ff11e5)) (q (w 0x75c0d28061053e 0xc427684ad03be 0x23bc0308303087e 0x18400f89ec8063) (w 0x34746a1401f8062 0x7e0308031003e 0x22c442a8133103d 0x16fc10b888b0063))) (q (q (w 0x77c0eb81a5003e 0x2c4430829b01ce 0x16ba058c0610d12 0xe5c73041338aee) (w 0xa7c42c8030853f 0x222c099832d03e2 0x39c2df832b042e 0x1a34430829b064a)) (q (w 0x1a24030801f0162 0x1a24371403180c2 0x7e030801f0062 0xc61928cb103e1) (w 0x7c1958303057e 0x6dc2c0401f80c2 0x2c61038d9880c3 0x1f8441f85df19a9)))))) (q (q (q (q (w 0x14144858fa51226 0x275a073cac50dce 0x1194406429b8242 0x2e403181e48607) (w 0x1a3c44241e5817a 0x20f41b887fa864b 0xcb645088fb111a 0x2a22073c59701cd)) (q (w 0x39a1cbc2ef0242 0x3f0c46643ff8d22 0x10fc2a48dbe887f 0x2a9c3aa832d0d1e) (w 0x39c00f865b0dce 0x31bc60740e787fe 0x2f0c3b6859b175a 0x285c3aa87f10c3e))) (q (q (w 0x20bc72383710dce 0x3e747d28913121a 0x39c28284fd0a02 0x39e2cb801f07fe) (w 0x1b9c3f08d451bfd 0xffe34888f5065b 0x10fe1d48371111d 0x38c17b44758c9e)) (q (w 0xcb447644ad8646 0xf0c40087bd1406 0x139c25681f309d2 0x13d4460811f09da) (w 0x23bc1ff8ac501ce 0xc963d8832481cf 0xaac1538c6f1335 0x1d542ab855308e2)))) (q (w 0x1b9c5538e33175a 0x227c0dc8dbf064a 0x23bc00f83ff01ce 0x1db460783ac81cf) (w 0x6e463785df0c3e 0x1b9c3aa87cd11ca 0x227c47a850109fa 0x39e477801f01ce)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(15,1116998822741934174),(16,132506654736553),(20,96768768532615),(23,8523328107792261324935),(24,9335137974922383851688),(31,708167595791243879978815979542),(48,12987016787982040104977),(50,8117553796212875042955),(52,132506654875817),(53,8707854107422429126795),(58,544755279439118145865691332752),(83,113261375783055),(84,117659959230615),(88,824255500577480843),(104,916177787583101432530488442964),(105,8117414157133615882380),(115,5111781310923741998831822839750750),(116,2329628210755845732575729892122248234918803943168820903962),(138,25993897478173524536410118),(142,118207768879242),(148,12618090910408166268998),(149,9187568539678377894089),(151,8265123232005697019962),(152,118207567044691),(153,139103321718941),(167,136905372827849),(174,1824007880823758854),(176,27202970889757340920266758),(185,119859250954395),(186,14362984543),(192,14631010331),(193,128104850071567),(205,1400637078043279374),(221,139104396050625),(224,96718788228419618215272465),(225,11544101013),(226,4612122919274195460125),(228,36573585135081779058147353),(242,554655172533130406168439644296),(244,222104838832168),(251,31131758528153741401669642),(255,111829918476942290041921591),(257,10847144907794660253719),(261,1044962122311065769),(266,8523413684433464967302),(267,74962330121229603585056975),(275,1116990023025008686),(281,128103306305670),(298,7464233779847732961745848897241160),(300,136353803935833),(310,8707655931444491026493),(317,4722789847626051567654),(333,986407080079843475),(335,1139516820207960209),(343,33851841631294956146851856),(358,136905372278929),(360,139103322202272),(363,17833685210871661313736710),(366,58337054090517623562469515),(371,8966158069548157690003),(377,102266796662930),(379,8929061901822569136274),(385,100949475365906288218857486),(449,37478951172067865624117276),(456,6937153602757642903437406078885910),(457,139101174472872),(459,69521167570066619963170950),(461,139100905865373),(462,9335151509361906786461),(471,68008571363929545369591948),(472,9150666047630171045977),(476,36271058496239748084465688),(482,225331384385924658206408327174),(483,8276050093369543095791263295307786),(488,30830707804499984368852998),(489,6775131975356348764950071230414920),(490,837765747488931879),(495,1040450275608486038),(516,119310837670039),(517,1080969473349263407),(520,27506272503543844001349638),(522,2878034390303264292870),(528,76171255823690160449192022),(536,9150593984536695742522),(543,792354772017495385899893530656),(567,13873041484916540252264),(570,6490970292367322201295779583762464),(572,29017319088589939268976656),(575,225331384349031170059056332806),(581,4722884450159214059549),(583,34457559077345613054541842),(598,8929174493463661822102),(600,931043344366755122988932988980),(609,1135026965348057115),(610,66498041368780108440174737),(612,465519862336850895076083253388),(613,9150593986187239162008),(643,1121528812594921645),(644,69521536631065378811396296),(646,118211795427475),(651,119311441690777),(654,123709622419609),(661,38689205319406831834234905),(669,133055739748507),(682,1837521980522823709),(684,14315218390085811142728),(686,869290946961080477),(693,121510733349021),(694,1697298636805591089158),(696,123709890822301),(700,139103053611165),(701,132503232192657),(703,1135030266232520860),(704,106389641527148872540094481),(706,563013731606028348),(707,100948885029553636389298190),(708,38689205310393581574504470),(709,856757874586225719177231654945),(710,856689267197407851383156326406),(712,10551929466763308433433),(719,2596448041890339823107173245116431),(722,7600743167640612773912),(732,27381350499),(739,1612380482799722566),(740,108203104070562660382826534),(747,70126220951342823417364654),(752,299616854830509825973505589292),(753,13208765064919227703399),(767,708167595791297950662873440288),(770,37783396483989687744757812),(772,4575283473772280610860),(784,7627097173532180577970737516093488),(796,1080959577744744497),(813,105563317608481),(815,1139547611231748312),(822,981886977240703003),(823,1135041812513841332),(824,138555110105300),(844,13893156879),(855,1139547611097473240),(858,28455207006),(869,213856219643910),(870,113809588076679),(871,216055242899462),(872,118761685901447),(873,218254266155014),(874,213308745809960),(875,34456525915544702910005266),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,38689795660247138023374880),(882,3547451),(883,27717009502),(884,8486470663288824971407),(885,3186959),(887,3481873),(888,12766128735408997679130),(891,599210131843892407305643614240),(893,3449113),(894,3514649),(895,3547417),(896,19646963250823611354791942),(897,3416349),(898,15385566393875754008602),(899,3383583),(903,1414199006430904349),(904,981886983817609243),(905,4132561606655254822952),(906,56826413423925238221193362),(907,28992077918),(908,213310893555784),(909,459421591307386920),(910,123709487841437),(911,3186983),(912,576527279736995928),(913,3186987),(916,3383599),(917,1364642366287429646),(919,3547439),(920,9335174029561080512725),(921,3186995),(923,34456525915544701768908806),(924,100953791849970842697588750),(925,3383607),(927,76168082596386720312918048),(928,3837386676579804241942),(930,3547447),(931,3383611),(932,3416379),(935,14020088509751603503133),(936,8892371094903123992752),(937,1441220604597854256),(941,96218408665131),(943,3547457),(944,3187015),(945,3099395317538511470598),(946,218258695880776),(948,220457719136328),(949,222656742391880),(950,224306009833544),(951,3318091),(954,3318099),(955,3187019),(956,1288077325875019802),(957,1288112512663248928),(958,117655865139289),(959,3481935),(960,3514703),(963,508960090381549647),(964,68010231737543660301041803),(965,3383639),(966,2842967),(967,2596433184796295188168745448374294),(968,3514711),(970,72844422216340652080373902),(971,3383643),(972,2842911),(973,3514715),(976,37480131907821365445066780),(978,7896138818633998917771),(983,4722803383716721328160),(984,563003285842886688),(986,576509136654090295),(989,38690090808164963303604262),(990,3449191),(991,11585073225236054728730),(992,33853797224871843798024232),(994,7708108003855280965740703668207648),(995,563003285842821152),(997,1824024375511933004),(999,596756922703639250539009925135),(1000,13893189703),(1001,3383667),(1002,3416435),(1003,3449203),(1005,37481017459623294560436276),(1006,1679904787778666545),(1007,38688983926947801589170246),(1009,8892366589103399370886),(1010,623996742093014339266683461804),(1011,9298276038363789746376),(1014,9298276038363789754568),(1015,11585118278274758623261),(1017,7969961814379671502983),(1018,824256598411174023),(1021,1441205211435073561),(1022,9150670554527394300072),(1023,4722929496601989464156),(1024,28186771550),(1025,11806492703664504045597),(1026,38689869442725882091987023),(1027,132505983885488),(1030,12322888959833724805134),(1037,1085491218207735953),(1068,85772108693537),(1071,12322934001327489499206),(1074,9298244507668504617179),(1079,117659959230487),(1122,74961702832842558533795992),(1153,1360113478899417105),(1154,2629919),(1155,1445707159580131350),(1156,9150621011627119288416),(1157,9150621011629736509529),(1159,4722789856972772868128),(1160,10589007594799740878880),(1162,1288079525166710806),(1163,708176663915671775896394014742),(1164,113813010899089),(1165,38689094508314357192114190),(1166,3449209),(1167,3088705),(1168,38690090862208707044180000),(1169,1008908577555570715),(1170,316949224343141652368466296846),(1171,34759975017706602023297038),(1172,1117012566838542363),(1173,12987084341976047943712),(1174,1585320401054597185),(1175,13872496542763753201752),(1176,1035947773545725979),(1177,2892063),(1178,139104395731117),(1179,1085489019990057121),(1180,576527280542302296),(1181,36573880323514957748928556),(1182,23690477662),(1183,4722803383716452892704),(1184,8855473062466563088465),(1185,3481959),(1186,9150666051479267770566),(1187,113812742267015),(1188,111610229284998),(1189,38690090848697360352673840),(1190,954876934080757899),(1191,3547423),(1192,11142297321521979711530),(1193,1441214007527989280),(1194,6936745975222539288715),(1195,28723642462),(1196,28411527860067136100843534),(1197,8855139778499468304443),(1198,13892698183),(1199,792347517355773034457530327072),(1200,1288079525166710798),(1201,10551974509357860085774),(1202,123154966519841),(1203,1855553419583291424),(1204,8043712770668483002454),(1205,136355079839911),(1206,1035943925054292115),(1207,1288082823433101326),(1208,2629947),(1209,9150404784419448447030),(1210,725165861937872960),(1211,27506272503542194532073478),(1212,1044962122311065775),(1213,1918668573440794230794),(1214,38689094508320955268513809),(1215,106114416181401),(1216,106114751783065),(1217,842267148361449518),(1218,2596457949339663019897467078934560),(1219,3514721),(1220,2892097),(1221,2089320948200596116642836349575182),(1222,4612208486566060326944),(1223,309521584070549411513952895005),(1224,102814874558598),(1225,2596388618048186549767876863672352),(1226,2580767),(1227,138553499058305),(1228,4612208486017445404701),(1229,3099395317540793450536),(1230,127008023109834),(1231,139103321718937),(1232,139103322218696),(1233,12953419929),(1234,869291496649851040),(1235,8892371081157080899754),(1236,3099404326940615180298),(1237,3481903),(1238,139103321989273),(1239,37783396492985339442855968),(1240,2629943),(1241,157783609884694),(1242,3449175),(1243,2810143),(1244,3247018808627060539418),(1245,3088727),(1246,2547999),(1247,20335034462),(1248,38689426680315922522431502),(1249,10200817693),(1251,1139516820342284448),(1252,1040432131183337622),(1253,9150593984536427307062),(1254,3416445),(1255,3514655),(1256,869297544232173721),(1257,106115557187752),(1258,240188780772721979183956623392),(1260,18136064257745605194104854),(1261,842273747645841542),(1262,2892111),(1263,3416411),(1264,136352327803005),(1265,127008023109774),(1266,138555109933185),(1267,136355549806721),(1268,1085473624679514269),(1269,1139543209829310624),(1272,1013423729370775712),(1273,4722789856971900321809),(1274,1040432130981970062),(1275,316949224343168704206558650393),(1276,1134992872366907451),(1277,8486340029205837258813),(1278,864793938631483456),(1279,138548934615101),(1280,123155772473377),(1281,13208413754460270542886),(1282,1835103),(1283,1008926173768187931),(1284,842269899086766219),(1285,932347939015483531),(1286,8523413693780991525008),(1287,972895731307430035),(1289,576512431497592846),(1290,132505715417264),(1292,1135030266030686301),(1293,8892371093803075444872),(1294,127007485706375),(1295,136351657074840),(1296,11806492703663698739217),(1297,76171477306276163790143656),(1298,8486484158686758821927),(1299,3039543),(1300,1135011022429847708),(1301,86446239585475346231984150),(1302,4612231017761222754364),(1303,1855553419583389728),(1304,1445688469694595098),(1305,38688024574646132423262234),(1306,12081045676),(1307,74960522106096258303393944),(1308,1918659564040838266886),(1309,13872528070710057959509),(1310,1693419988130209817),(1311,4722789854223926640666),(1312,13651153631026661179442),(1313,837765749099577482),(1314,85222285721734),(1315,1589841045326987352),(1316,968387732693991562),(1317,103915594293390),(1318,932341341543014539),(1319,96768432914478),(1320,4612109392530448465962),(1321,16175136817),(1322,9298248997517256466510),(1324,106114751733806),(1325,12765709902292852490266),(1326,1080943079768596527),(1327,8302003222551797006486),(1328,599232499111764944048062873743),(1329,8486470663288824971398),(1330,1013428127551529110),(1331,968390482010407111),(1332,1013431426891849928),(1333,118211594215559),(1334,9150598488137263218840),(1335,118211393175753),(1336,8855301946026721869968),(1337,1117025214578606280),(1338,1013429227600117964),(1339,123709622509772),(1340,968389382498336903),(1341,136904298930380),(1342,121510196502728),(1343,9298280542513307254996),(1344,123709890977992),(1345,13872528070710125060121),(1346,9187577558973267247304),(1347,599232499111764944048062873734),(1348,8486326530506415587462),(1349,106115020226720),(1350,1794106),(1351,138551351058529),(1352,1008892084880678937),(1353,932353984919879819),(1354,136905573990569),(1355,869290946759630990),(1356,2810231491348485608866204468810543277118062614),(1357,7896044216647773003834),(1358,1288077324331466777),(1360,16174678121),(1361,123709823656081),(1362,563016481593081944),(1363,4722803383716721393696),(1364,4722789871818260496410),(1365,563003285842837578),(1366,27506161805062804009533446),(1367,1292566082363932698),(1368,1121520016703504534),(1369,3468235611326839439374),(1370,1441220604597633053),(1371,138554371711148),(1373,123708011454488),(1374,86447051521488347440873486),(1375,136905372786864),(1376,113650834045416353091297312),(1377,138554640236765),(1379,38689205292379183065022486),(1380,10551960980964577091606),(1381,129665337636698339227729934),(1383,1040449725517127830),(1384,123709555384477),(1385,8486466127797655748697),(1386,113813010735243),(1387,13892804747),(1388,316941969902793790644325449754),(1389,391843407506702362),(1390,13577312604388730871887),(1391,1085494518957400233),(1392,12987052816778052313120),(1394,4722789854223926706202),(1395,27918336094),(1396,38690238350587407785787421),(1397,10551947485560401297437),(1398,4722789853673566847002),(1400,576512433041326102),(1401,4722789869067065245721),(1402,118761685926023),(1403,13893189767),(1404,9335169526511208865992),(1405,1950088878576943126),(1406,8486475169637500305608),(1407,1035945575932575944),(1408,74962256293718162583183510),(1409,75264635363109005894017224),(1410,136904298954967),(1411,1040451375120113868),(1412,130307229155533),(1413,136904701657257),(1414,8560329705974532849870),(1415,1089998117309563015),(1416,1121530463808970968),(1417,1558296054712582203),(1418,981868291314892833),(1419,75264118786712700272099528),(1420,170430141227058),(1421,8892375584756506886304),(1422,136905372827879),(1423,1288072926284955665),(1425,1855549571292594208),(1426,65892213129660720711204878),(1427,119860660633798),(1428,138554640236748),(1429,224855966539786),(1430,15090724729618744590346),(1431,1842040971433844776),(1432,9187573055923462799573),(1433,26297235985448724523532298),(1434,106114483200145),(1436,459421589025406982),(1437,123709823361169),(1438,123708816728209),(1439,95669055742095),(1440,544987236320804896),(1441,36574175471422335386771488),(1442,8892393559566422908960),(1445,1135044011470151901),(1446,968374535333232778),(1447,118209782145162),(1448,1094492920239800467),(1449,1040449725516931207),(1450,576512431497625622),(1451,7626810007715158032282968411603056),(1452,1950129011758170144),(1453,73148055835457595490033799),(1454,16711688364),(1455,576512433712496672),(1456,114856844770562777555632177),(1457,8486466158039527440518),(1458,69521278372141448312742088),(1459,8486484176286797889736),(1460,708167596529302825997384810520),(1461,118761684787223),(1462,792729753094414482),(1463,132504104632497),(1464,27506272508047443628711954),(1466,4132561611054912176172),(1467,7707632599820903830486333428211784),(1468,132502963724459),(1469,123709756276893),(1470,100949475365900790123339790),(1471,1085473625619144864),(1472,30830486416546749686562822),(1473,75264524642109967228846280),(1474,118761685434451),(1475,1558314196654506013),(1476,544757697290793403921059741836),(1478,14462706768234112671750),(1479,8929206035155875692742),(1480,599232500034174211926862971030),(1481,1666456668710273139),(1483,132506721984657),(1484,12322848430735546228806),(1485,138554640228553),(1486,130305953980587),(1487,1049409090042445912),(1489,27112816739),(1490,827043686091145484349154623558),(1491,7564079388915934544008),(1492,5792966769611910512776),(1493,118761685434439),(1494,4612109392530448449568),(1495,127008761258150),(1496,720655664502865969),(1497,1040450275608019079),(1498,6510092348),(1499,968358042658750598),(1500,63475173277808086433841299),(1501,23575750664013640577925126),(1502,225331384385924658206475477010),(1503,103371644007129452095668311),(1504,15100805213),(1505,7708107968796173888456230609363004),(1506,8929264583050610270409),(1507,118761684885527),(1508,13651113095329265180691),(1509,8560329705972183711912),(1510,1540294300318351379),(1511,963849490866233359),(1512,136903762043084),(1513,1121523315976560841),(1514,1040450275608289415),(1515,9298280542513307295960),(1516,9298280542513911234761),(1517,12684984488),(1518,11806492736650255753248),(1519,11806479192865622065184),(1520,3320756248072293531654),(1521,4722888963654916227154),(1522,842273746773524627),(1523,1612416766616059942),(1524,16711606444),(1525,1139547611365474472),(1526,1121520016703463627),(1527,623997044361407791259610415304),(1528,1085497268139040913),(1529,10551960978765352484889),(1530,1044962122311327951),(1531,1035947225669820618),(1532,133056410730662),(1533,25390246441294180282368039),(1534,932325396946477190),(1535,113809252556943),(1536,56825896802486888877424785),(1537,6937391252185562137352696987500616),(1538,8929206035155875651785),(1539,113813010866315),(1541,14020088512500852293692),(1542,932347939015188526),(1543,1842034374364004401),(1544,1288077325875019790),(1545,121510599155912),(1546,127006881923177),(1547,1094493471136735379),(1548,132506722083019),(1549,1135044011469996236),(1550,16175136937),(1551,10551947485560669921312),(1552,981902930159960265),(1553,138554640236747),(1554,708167596529302794111547605014),(1556,9187564043226314367183),(1557,544759813907237043329574289551),(1558,1040455772629557383),(1559,1044962121035997319),(1560,1089990971155439762),(1561,1040450275608486035),(1562,1040449725315375251),(1563,41875590720418919977052311610022166550),(1564,1139543212782157992),(1565,100067437764751),(1566,130306021105862),(1567,316949224232501754411876884512),(1568,12618090910408166268950),(1569,968382784086392978),(1571,119861331747017),(1572,139104932864160),(1573,3468235611326839463950),(1574,576504186167099414),(1575,1085495068377907400),(1576,139104932995265),(1577,1121523865262686420),(1578,139103322202328),(1579,2596457949339663019895266176401437),(1581,111611974123661),(1582,104575551798932480008347677),(1583,1085466478055350440),(1584,972895730904776839),(1585,1013428126947156118),(1586,37782510954694209209499677),(1587,114852675792881974466011165),(1588,118211392684167),(1589,103916399558813),(1590,224854087524358),(1591,11806479223652350337056),(1592,1747432393037717551),(1593,222657211752454),(1594,123709555277981),(1595,11806492703664504217632),(1596,1819489987075645487),(1597,1085463729074946190),(1598,932356186829086859),(1599,981904030141407378),(1600,8486322025257252274310),(1601,2878034390303264333830),(1602,1044962122311000233),(1603,512567325562958454493633200154),(1604,106115557032093),(1605,869293696008650897),(1606,123705595469969),(1607,8117409665079062012051),(1608,28723388481),(1609,1049465169229701254),(1610,1040428282691272873),(1611,132506990387373),(1612,544755278406032920444406988938),(1613,1288079523354746894),(1614,1040448076048335047),(1615,12765583798204147130397),(1616,10403111055),(1617,968387732895309959),(1618,118211392708743),(1619,1288082823701569558),(1620,9150593952648576835612),(1621,113811198722191),(1622,972895730300936330),(1624,139104395591853),(1625,98416425255046),(1626,130304208887976),(1627,69521315270132641979064454),(1628,1135009371148263485),(1629,124808999886995),(1630,968391031765778567),(1631,1040455773166624934),(1632,69823804979453883109982342),(1633,12987016787981905813536),(1634,41875732786451682312181585703694098631),(1635,1878064824006098994),(1636,1396179110363324454),(1637,977399330801049742),(1638,1612415117415727142),(1639,128107534688406),(1640,118207567044679),(1641,127008760782983),(1643,15532735039543343734888),(1645,15101239507),(1646,96718677547955175890878481),(1647,113812943519879),(1648,1135039611141693582),(1649,1121528813870399654),(1650,1013429226794713248),(1651,130306759286922),(1652,8043712773423704948874),(1653,9335092956520846581959),(1654,121510666264714),(1655,1859699),(1656,1049465171377447046),(1657,1035947225669755014),(1658,113259361722383),(1659,136903761969247),(1660,111225898279992691517685777),(1661,4722776353871411855374),(1662,1540279456911474743),(1663,123158188392481),(1665,1080966175620202523),(1666,871548477895258300936769241117),(1667,391843407506702350),(1668,927847080649941007),(1669,164378196393990),(1671,76171477306276164662591656),(1672,8892118868581959295122),(1673,316949224343182218854402818080),(1674,136352328212647),(1675,8523413693231168536710),(1676,11745444009),(1677,995415378779332754),(1678,139104395583661),(1679,16711516313),(1680,1080977169931051089),(1681,1135026963334570077),(1682,102815948431406),(1683,136901479989416),(1685,9150566928848098377817),(1686,9150634525731381903510),(1687,127558852501670),(1689,8264979100320718872634),(1690,123708816752797),(1691,2596457950851484390714305753579552),(1692,968374537145409671),(1693,9187519004480523329683),(1694,9187577554024525258919),(1695,136902151078056),(1697,12953510060),(1699,9298248963432396005392),(1700,98967926169768),(1701,12081045675),(1702,56826413423925238221193367),(1703,1121502422638125227),(1704,842269348727054478),(1705,58337570675922776699854991),(1706,103916399616169),(1707,995390085313699978),(1708,1135028616763613340),(1709,9298172442926029996188),(1710,123705796304985),(1711,7969961829223346929810),(1712,1040445325188653191),(1713,1040455770549117063),(1714,1085466478122492072),(1715,132503232192687),(1716,73146875099735434166681735),(1717,837766299459616934),(1718,12483682473),(1719,111225640025577860217970735),(1720,1121528813870096557),(1721,139103322177736),(1722,4908912642396202648349303235002568),(1723,1117024664621359272),(1724,16108036313),(1725,1121523315976298665),(1726,65894353330339971014918343),(1727,981896331680506002),(1728,995415378309505222),(1729,69521389070624137571532934),(1730,9150422813659485626426),(1731,118761685573767),(1732,6863013053119621095596),(1733,1117015867252736089),(1734,9187568546825404866761),(1735,38689795628729638756933664),(1736,7932924208295196156042),(1737,972895731106373770),(1738,8597218685024632193230),(1739,123159664853081),(1740,96768768655499),(1741,132504104575136),(1743,123708749643929),(1744,123708548317337),(1745,128104850071694),(1746,981898531911614602),(1747,981898531710288010),(1748,136905372336297),(1749,8855364996965891448886),(1750,123709488201888),(1751,35365286342613526883942406),(1752,128106460790951),(1753,58491143491831240866600528985042124832),(1754,7600761199081552486428),(1755,1067455378080784550),(1756,8597218683924583628934),(1757,108202698242195238399959087),(1758,8486470661086043488339),(1760,69521204589668203077222534),(1761,569518312424582741825109966982),(1762,113810930253963),(1763,9150666051479267508390),(1764,123709756735691),(1766,14020088509750865256508),(1767,864776896872185889),(1768,8265069165717538734161),(1769,932341339932188806),(1770,5801338663746843256998559864307744),(1772,136354877808745),(1773,1062225701984066208323351543830),(1775,9298122849998177460310),(1778,981870491076845706),(1779,7600851288121161212048),(1780,1085469776590266534),(1781,7637744776267170939016),(1783,123153423212631),(1784,9298167937122211668057),(1785,74962256293718160435437736),(1786,842273747646120104),(1789,12618090910408166268953),(1790,5111783788315420822729688700616904),(1792,113810661818503),(1793,1841985993033531402),(1794,1085463728873414798),(1795,6899906541816393212058),(1796,6936818042713054355603),(1798,279803768429039432424491483185),(1799,103367622207080622914215958),(1800,6899906541816393212043),(1801,4612231017210527318076),(1802,1040437628540108969),(1803,8080516174183870578843),(1804,1396179110363324438),(1806,8523368657784717525126),(1807,8486430115490425069607),(1808,119857236893723),(1809,86446239585475346231984142),(1810,75264524642109965081100456),(1811,76473745654671269990727856),(1812,102262299353139),(1813,8486186851289478258711),(1815,16443080872),(1816,4464548966684787605536),(1817,4464548966684519170080),(1818,85768417288283),(1820,6862981525173181931655),(1821,34759974887084621046194201),(1822,837755298705260571),(1823,963872585039691799),(1824,123154966257689),(1825,1932094271880691726),(1826,11678121999),(1828,170430141227046),(1829,10551960980966120595481),(1830,138555110105305),(1831,1441222253865304089),(1832,1008919572671488015),(1833,126456051392551),(1834,11142869348493644128270),(1835,1441290432109043760),(1836,136355549028417),(1837,1035911484024561697),(1838,869298093920878737),(1839,972895731106341011),(1842,1067448230181216398),(1843,93469830922286),(1844,138546586230899),(1845,309514329703889416103032922159),(1846,98967926202513),(1847,1837537373954220104),(1848,74962256293718159898493070),(1851,932341891634380939),(1852,8523413693231168536719),(1853,7637789812264853913735),(1854,120410415939723),(1855,120410415964299),(1856,213858971246598),(1857,96768768655375),(1858,792729753094307879),(1860,213858702778378),(1861,37782510941179011878092822),(1862,12013895848),(1863,932353984181616687),(1864,1049465169229701263),(1865,9150269686874108518416),(1866,1819479541178261514),(1867,162181455118376),(1868,136905372541104),(1870,86441664482177448709169177),(1871,132505983983792),(1872,1396146124410445865),(1873,2176950012070290743302),(1874,1085491219818479776),(1876,2176963526717933445159),(1878,136904298823840),(1879,1121520017105748125),(1880,136904298463389),(1881,1000367381845531651190460612648),(1882,222654258888719),(1883,2029376059480614297610),(1884,1842015682263474191),(1885,824242854582894726),(1887,127008761110697),(1888,37783101250491923128770592),(1889,123709756252305),(1890,10551947481162623344672),(1891,1121520017038999712),(1892,123709823328401),(1894,111830250545370408986271794),(1895,9298276025712023183453),(1896,1288129554824822810),(1897,1932144301538803726),(1898,3099417838839008919579),(1899,120409073868934),(1900,932341891634348167),(1901,96768164479022),(1902,12214525975),(1903,792727003308638254),(1905,96768433111086),(1906,66497856824778177679360139),(1907,7600761188634916823101),(1908,13824811023),(1909,27203745788116975902408719),(1910,1121528812594897041),(1911,932341341542989959),(1912,2140020494574620327942),(1913,702640709861343247),(1915,1121528814004240556),(1916,106114953125934),(1917,1121523314097201318),(1918,8043708210992957235217),(1919,479159448337125967234458777065634606596128),(1920,842269349196734606),(1921,83568722632727),(1922,1040432130646196270),(1923,10551960991960700026902),(1925,4169387534761486311456),(1926,316941969976585272188394233888),(1927,1080943082922696719),(1928,3431445719713805582342),(1929,299610809242086470554723893254),(1930,113257281757265),(1931,1288079523153321998),(1933,1080983767806246939),(1934,37783396492988639789719581),(1935,138542827675707),(1936,4722789871266356789270),(1937,15033442369),(1938,136900741759129),(1939,708127999707209452966299942922),(1940,2072690),(1941,79169199677487),(1942,86446239720610825192726560),(1943,316950432457318056697459499040),(1944,19647221518752543628550150),(1945,14361747479),(1946,981902378725490711),(1947,1932094270068727822),(1948,10469728283),(1949,1139547611097522381),(1950,38689205319406831163146266),(1952,119857237680263),(1953,37782510950181813489213480),(1954,15100805209),(1955,837769592356388891),(1956,66498483964537087903039633),(1957,680113918785617946),(1958,37782400260706323283697696),(1959,38689869402176441069002778),(1960,131945757810735),(1961,13872496536165609562177),(1962,131947905556559),(1963,131955220553809),(1964,38689205319404632274444320),(1965,111829881506892948957519927),(1967,138553095626845),(1968,12618662867560842321990),(1969,284752506234715910802440798214),(1973,106111194562672),(1974,106111530041441),(1976,9664471073),(1978,131951059410991),(1979,869298093987930257),(1981,86447494243346117275418638),(1982,927843781712404495),(1988,10469777441),(1989,65893320006381431368835104),(1990,869297544030847121),(1993,85772108308513),(1994,510087516992149416944947429398),(1998,9150422813660022513722),(2000,58491062362195244701993486051009331232),(2001,837748699420811279),(2002,9298275989428407902297),(2008,479159448337096240352722143161727146745888),(2009,10201260055),(2013,83572548182049),(2015,86445280354781864403402766),(2017,4722911480553876996184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2332192c01f113d 0x22aa196c8891e42 0x2a1a1ffc8811e42 0x1b9c59145e78d12) (w 0x6e444f461f8546 0x230460b800a8c8f 0x95232ec4ed09ea 0x140427e85330b32)) (q (w 0x13d427388c08dc7 0x187c430473589da 0x227c0dc801f113e 0x1c6230fc8ef003e) (w 0x24c23885450dd6 0x363c7198aa70b02 0x1b8a2c0c6e70f4e 0x3cf42c0873508fa))) (q (q (w 0x25840ad80fb0026 0x1b9c3e6887f1e42 0x1b8e4ab879b139e 0x2274371868b1131) (w 0xcb2371c03b0d2e 0x23344b085810026 0x38cc2358fc31112 0x34aa2c0c957139e)) (q (w 0x3ec08f8f9d122a 0xc043ee84b08dd7 0x18d433c83a9075a 0x177c50181f305ee) (w 0x303c1b583588963 0x1db43658b230192 0x56c0098f3d0e32 0x2224466832d12c2)))) (q (q (q (w 0x1bac27483c30962 0x13d427e85011182 0xec004858109da 0x273c37387e10eaa) (w 0x1ef438b86e512ae 0x1b8c34b868b1002 0x39c346826f003e 0x178c256432d8c3e)) (q (w 0x48460b873509d2 0x13b427a88c10016 0x12c640087bd1f86 0xd6c16a8bb913f5) (w 0x1b6c0cf804315da 0x40c08788391d02 0x11f425587190eda 0xf0c26c84d501f6))) (q (q (w 0x2504457809d08b2 0x1e44372846b08e2 0x38cc5538d8f139e 0x227446089570e2e) (w 0x24e22f1c0c11112 0x10c2478aed0c6e 0x57c2a289630a6e 0x2a9c4448581119a)) (q (w 0x11ac4ab879b139e 0x103c3458e3308e2 0x2504457809d08ae 0x3041378e331b1e) (w 0x7c44e85e3099e 0xda4600881c82bf 0xea40f88853055a 0x1e6c1938c9f075a))))) (q (q (q (q (w 0x255c10388cd0eaa 0x11f406b849b0dce 0x47c60b8735095a 0x13b427a890b1182) (w 0x2274005888902be 0x165c00f868d0962 0x57e196861f01ce 0x2272073c68d01cd)) (q (w 0x39c39a84b1187e 0x7c00580d901c2 0x373a073c15f065a 0x6e444a415f8372) (w 0x123e0dc889c865b 0x39c258c01f0c8d 0x11cc04940e791de 0x1b4c3b686ed1eb2))) (q (q (w 0x160600981090db6 0x31dc390836d1275 0x178e37387550ff6 0x1b9c3aa80ad0759) (w 0x39e07388f2815b 0x1e6c55381310a65 0x4f41a5413192ae 0xc8c07282070616)) (q (w 0x484178849d182e 0x187e0468aac827b 0x1b8e5aa80fb0261 0x1d9e32586891c99) (w 0x1b9c3d3868d1b65 0x1eb61e588b48ee3 0x12941de84b91b81 0x219e3468d228fbb)))) (q (q (q (w 0x43c08483c90ec5 0x23fa441cc410252 0x1a3447648bd8d1a 0x220c34688c89217) (w 0x15142a388bd1216 0x1e4401d8aa70f62 0x233c348877d12ae 0x1bde37b8860917b)) (q (w 0x22f44338f390dc5 0x242e02e8c0690cf 0x2436553868d1ebd 0x23d43d7864f16ed) (w 0x1b9c3f886171ebe 0x244e346850109fa 0x12fc1c784bb031d 0x139c1988df5094a))) (q (q (w 0x20fc031811f1512 0x27cc48980091046 0x24342768505113e 0x22f4073801f10c2) (w 0x254702490d90ce 0x282c5268d649227 0x244c70887711277 0x81c6b247718486)) (q (w 0x284c03c82950522 0x24ec1f5494181f6 0x139c27484a5077a 0x39c3b884ed1282) (w 0x90c70888bd0012 0x233c3488867121a 0x213c50c8f1c8ee3 0xe5c005486791ae)))))) (q (q (q (q (q (w 0x24367af8aa6917b 0x2506346893b8efa 0x34da4b1c771117a 0x271647a88f10a92) (w 0x168a4ebca530759 0x23c42a4864f16ee 0x1d744e6898711ea 0x140444f89d70eae)) (q (w 0x1a3430b89c509fa 0x4845f282071a5a 0x7c4b189410016 0x233c348877101ce) (w 0x13643d688e88ee3 0x3ec2f347ad9882 0x25822f3c0091882 0x179c474888f0b3e))) (q (q (w 0x3d7c4ab8791139e 0x218446084f5154e 0x3c8443f45e78ee2 0x200448e80fb1582) (w 0x2a1c4a0c6e70eaa 0x258e073801f0012 0x179c4b186eb150d 0x1dc40048957139e)) (q (w 0xf3c1f889768bcf 0x310447484d909ae 0x1f763ee8a6292c7 0x223c4bbc58112c1) (w 0x255c3c889cf1106 0x220e55385470a8a 0x22224f6c26f0076 0x151c4b189ed12ee)))) (q (q (q (w 0x38cc4e787910a8a 0x9bc01d8957154e 0x227a4bbc8c109ea 0xa4414b89ed875a) (w 0x25043ee809f1216 0x1b9c3aa89770012 0xa5c485829093df 0x27c3738755075a)) (q (w 0x27bc375889f0fba 0x25dc0048957139e 0x179c00f80e70ee2 0x209c0568f7a8bcf) (w 0x1ec471989cf114e 0x167c7bd497792ae 0x27be76288b08b3f 0x282e3d8868911e9))) (q (q (w 0xf02508c15b0261 0xdc45ac4a1795f2 0x29362d0889f0f66 0x2a7e47a8a578a92) (w 0x1bac5084ab989ea 0x23d42a48957139e 0x222c55c88c1153e 0x179c3b88689003e)) (q (w 0x2c615d80b08bcf 0x22d2508cac1113d 0x258254fcbbf1d8a 0x2a7c55cc45700f2) (w 0x1f843aa8a10958b 0x284600f86e701ce 0x1cd2562cac51181 0x230437584e91722))))) (q (q (q (q (w 0x273c50884ed09ea 0x23b2508c77112ae 0x1d9c60b459f8b3e 0x2c178896d159b) (w 0x19745058a1095c7 0x29ca32eca110bce 0x2c9c22983bb086a 0x4a41e18bbf1423)) (q (w 0x2b4702882295df 0x2bbc451896100f2 0x24fc4e787911116 0x24ec68e824912ae) (w 0x197446084f501ce 0x2b600f87710bce 0x25ac411cc190845 0x258403c8a4308ae))) (q (q (w 0x34b44eb48a39422 0x228c53184ad040e 0x1d544e783250242 0x2c44586e712ae) (w 0x179c32e80ad01ce 0x1e43ca40ad8ee2 0x3dec1938331039a 0x28642f1884312ee)) (q (w 0x229c4e785450a8e 0x1ec44ab8aa711da 0x1a243b8888b0b2e 0xc9600f80e7015a) (w 0xc9209ec13d0015 0x2b409e88c109ea 0x2b600f85e70cba 0x4f615d82070519)))) (q (q (q (w 0x39aa056c0ad119d 0x2eb46378e130a02 0x1b9c3aa8371154a 0x1b9c3aa8bdc864b) (w 0x108626b84208bc7 0x2b22f3c64f1309 0xc9441f465d8d26 0x1e5607d8c368ee3)) (q (w 0x11d435183711115 0xc96192888a88eb 0x23d419285e3111d 0x138c2298794864b) (w 0x25b454380fb0842 0x1e44430854108fa 0x1086553854312ae 0x39c2108b9f1845))) (q (q (w 0x3e92210c65d015a 0x2a1c08f8f9d0ee2 0x13d428288c10536 0x218444f842109da) (w 0x108632e80ad003e 0x1b9c3aa8aa5087d 0x1a8e04f8456887f 0x7c32e843f113d)) (q (w 0x2042c3443f91ea 0xa5c5d688811022 0x17420f8e050522 0x2eaa2c3c40f00ae) (w 0x20ec4588ba5023e 0x255c3c087190eee 0x11d42cc85570d46 0x13f428285290b0e))))))) (q (q (q (q (q (q (w 0x1b9c3f887550a02 0xa6c00589570f02 0x10fc27a88c109da 0x2b432e8421113e) (w 0x108647a801f01ce 0x2b221fc96d150d 0x2b434784210d16 0x58c6918aa6815b)) (q (w 0x2b445e877d0016 0x226443388d28843 0x7c21081670dee 0x2302210c0ad0b2e) (w 0x11d627a87350dd6 0x11d446086eb087d 0x255c4e7890d09ea 0x271446744218842))) (q (q (w 0x32a44c7882e887f 0x47c41a8fa5107e 0x2db414b877d09ce 0x7c004805902ce) (w 0x13b421080ad0b2e 0x139a2c3c43f0a0a 0x2b42c3893b148a 0x215221fc43f09da)) (q (w 0x233c47888f5131e 0x59c1488297113e 0x384005805300b2 0x1084056801f087e) (w 0x5a439f44218d2a 0x193c4fc8c5682d3 0x23d4445889f10aa 0x5a4005816511e2)))) (q (q (q (w 0xc9444f41699dae 0x10fe14b83ac864b 0xc94430889f16da 0x7c02c86e70eaa) (w 0x13b427a88c10536 0x13d4460829b0016 0x108476b816909da 0x1a340b4c0ad003e)) (q (w 0xc9624288c08537 0x23a44478a9f1105 0x233c4b18457177e 0x14c01d8d7f1182) (w 0x1e444e780ad02ee 0x2a9c49f842b12ae 0x25043ee44218536 0x14c6bf80e708ae))) (q (q (w 0xa6c00f80ad02ee 0x1f72210c421119e 0x23040a48f4b15ae 0x2b4210817709ea) (w 0x3bf440c44218536 0x1e84562888a8b0f 0xeec1f784ab0846 0x23041e183ed09aa)) (q (w 0x10ac4ab8791139e 0x230454f888a8cbb 0x28444ab8791139e 0x5e455388610cba) (w 0x5a434b800902e6 0x3640708735127e 0x39c14d80ad0842 0x108c55c465d919e))))) (q (q (q (q (w 0x1bde50883ed0776 0x22d44b080870b01 0x222c79086f7177e 0x255c3c889cf0a8a) (w 0x233c553893f0856 0x1cd4004865d04de 0x2b421080d901c2 0xa6e14d88c101ce)) (q (w 0xc8c4b589d7113d 0x37c07386e70eaa 0xa6c06c84eb003e 0xa6e056842101c2) (w 0xa6a210c1e700e9 0x1a440b4c1690d16 0x1ec4344859e8537 0x21844678717129e))) (q (q (w 0x36ca2c0c8c109ea 0x1644898ad7127a 0xefc3f6459f8016 0x3843258671077a) (w 0x1604344859f01be 0x39c46788c109ea 0xa6c2dd8169015a 0x5a450588ce8b03)) (q (w 0x10145d48f2c8b3f 0x23d456b8a1716d2 0x5cc0bb804d00a6 0x124c09884e90a92) (w 0x1c5c4a784750dd6 0x1604056814901ce 0xa6c4308169119e 0x10162cf850509da)))) (q (q (q (w 0x5a4202800915c5 0x222a202c5810b76 0x11d646788f514ae 0x167e0f883271f49) (w 0x2212098c5490261 0x1bac0988899175a 0x167c00f8717129e 0xa44688829708ea)) (q (w 0x2c02980590162 0x1a242c080ad0292 0xa6c0738169080a 0x3845664131803e) (w 0x2b42c0813101be 0x5a434785bb02d2 0x4c647980ad8962 0x23020b4c4891ec5))) (q (q (w 0x106453d429b8b26 0x11d64b8835a880b 0x39ea244c22b05a5 0x75c2d744b1841a) (w 0x106453084548b03 0x164c53b8a048b27 0xf8c274868f000e 0x14258829b0246)) (q (w 0x16562ca88b08b27 0x20c22cfc1b5103d 0x164c2ca465d8362 0x290447a45938d26) (w 0xf9c24c8bf88dd7 0xa6c2c9821316a6 0x163e2c788ce8b27 0x129453c45938b26)))))) (q (q (q (q (q (w 0x2d6a37bc007197a 0x35e42ec473f800e 0x1dde21684788ee3 0x114a3bec68f0b1d) (w 0x15c22c479589c2 0x220e3308b0290cf 0x2bf2451c1db1075 0x301245acbef0922)) (q (w 0x7cc3dd48bd8a1e 0x14c00580df0646 0x114c1e184dd0a82 0x29dc20c84570f2a) (w 0x13b42c98a050d66 0x143c53488f30bbe 0xa6c47288ef140a 0x1eec2d48a048f77))) (q (q (w 0x14e453384e491d3 0x28142b28563121b 0x165414d87bb11d2 0x2814582829a8f77) (w 0x36e453f48e98f76 0x139249dca0514f6 0x14f449d8511198a 0x23a42b285630a72)) (q (w 0x1a2c3be8593140a 0x1a2c45a48e98f76 0x16a429c8d94916b 0x33dc45a83bd14fe) (w 0x1a2c3dd88e902ea 0x5d62c7877d140a 0x2a2419182870fc9 0x30ac029800b01be)))) (q (q (q (w 0x1e5453984dd0c1e 0x1f9c2b2845308ae 0x164c288850f0fda 0x1a4c14d8175140a) (w 0x29bc1e040df8d16 0x16a42b285630a7a 0x37e14d8a0501be 0x163a0bac18f03c1)) (q (w 0x48465b40df81be 0x37e06f85948a7b 0x1df621c86ab1651 0x16fc0058b4f16a1) (w 0x1d4405a8a0c8f2b 0x16bc65f820f0f77 0x304c20c8795128a 0x3874288850f14ee))) (q (q (w 0x26741f0845900ae 0xa6c06f8593140a 0x1642a040df8b2a 0x106453b45939486) (w 0x1f9606f88768f2b 0x386445ac1011075 0x19ec3f5874511d3 0x1f96359864f0fca)) (q (w 0x66e080819b1c31 0x37c3f2887b1082 0x23c40a48079034a 0x193c08089248fcb) (w 0x21a44478891105a 0x1a4c06f86b30fca 0x1ace0a48079034a 0x224c43e819b1085))))) (q (q (q (q (w 0x15040a486b311fe 0x694349868b01be 0x115c03c8a050b5e 0x1e5422984dd0b2a) (w 0x144c28884ed0b2a 0x28142d4829b140a 0x4ec09240df8b1e 0x163c34780de8337)) (q (w 0x29d4486859481bf 0x281406f85650ac6 0x10cc58340df8536 0x37c2c7429b933a) (w 0x158e6fe8a8481bf 0x16a22c7c1fd0625 0x13ec41845959502 0x21e42c788e68d67))) (q (q (w 0x1e5600284228b1f 0x2dc05e826300ed 0x2de08288c080ef 0x26322c7c58f10c5) (w 0x2c323f2c6870c9a 0x88c6d447eb8bd6 0x38942f585d50447 0x2cc42498b1690c7)) (q (w 0x131c325488f8a22 0x90c64048ff8976 0xed450f8a28921b 0x27e41138892924b) (w 0x2182113c3a5075a 0xe9614b82911e56 0xa5c1488f5110c1 0x1afc35b88fa9277)))) (q (q (q (w 0x89c11a8474927b 0x10cc317805f052e 0x27e40d28b090876 0xa5c518822688eb) (w 0x25ac47f8d9905aa 0x160c25d84e50b96 0x9bc6d185fd08ea 0x2b0c0d28d590d22)) (q (w 0xea2113c68913f2 0x1d5447a84758d7a 0x1c124a0c35b0e8e 0x36c4656470581be) (w 0x23cc35b867892c7 0x1934515870b123a 0xfac2e58cb30c96 0x1a246ac802b09c6))) (q (q (w 0x172e06f80fb0bba 0x160c2ed8b0914e5 0x356427284bb0c8a 0x172c47a46458d12) (w 0x222c3448ac3034a 0x1a2456189630c8a 0x2ecc00545cb8d22 0x12ec2c18b0914e6)) (q (w 0x1a246ac84e7093a 0x2b2c39645cb8b96 0x3422322c0df1caa 0x23d406f8645175a) (w 0x21fc35e89c08c8b 0x3df443488931112 0x782322c0df0c8a 0x218415a82c11e4a)))))))) (q (q (q (q (q (q (q (w 0x18bc14b83b30c8a 0x2d2c2fb85831612 0x1a4456185cb111e 0x172e0d286891ab2) (w 0x32cc32588ff0ce1 0xfac24e85d109ce 0x290c6568d870016 0x174634886891ab2)) (q (w 0x37c479893b1681 0x23cc49e8f8a8c8b 0x92c322889f03be 0x69434485d110c2) (w 0x174606f85cb0d22 0x388c322c707145d 0x1a4444589f91cb2 0x13a249dc0df0d12))) (q (q (w 0x2944b6c0270046 0x1e449d889f03be 0x17462e581a50ba2 0x1d5438389ef119d) (w 0x21847a886bd0756 0x6943f289631486 0x21524bbc8f513f2 0x1c243a4835b06ee)) (q (w 0x261606f8e211456 0x139c14880fb046a 0x361c005849d0766 0x26360d286911486) (w 0x233c42a82d70fdd 0x7ec0fa82370472 0x1d24710827f12b2 0x388c38689ab0e12)))) (q (q (q (w 0x21dc7ba823781be 0x6944c6886119ea 0x25dc44f81df11ea 0x11d211cc6910d12) (w 0x11d6383875513f2 0x23d4386c0df1c46 0x25b405281df113e 0x694344823900f2)) (q (w 0x150c2e585d11116 0x8d41d242398d22 0x1d243aa835b17be 0x21821d2c7090e0e) (w 0xe947118cf5044e 0x27e4710869102e6 0x89e06f81a50d12 0x172e11a87890b05))) (q (q (w 0x76c6af89410976 0x1a244fc8e21044e 0x89e0048691034a 0x18bc12d82bf0489) (w 0x12ec2c18b090f12 0x174600481dd1abe 0x174444f822711e9 0x1f12113c6910d12)) (q (w 0x1c2438389cd0eaa 0x1a244fc86bd1c46 0x36c46cc45d181be 0x49405384e9057e) (w 0x2400281dd03be 0x227c2e888f4814f 0x150c1138079014e 0x29e3448ac3034a))))) (q (q (q (q (w 0x2d2c1f5819b09d1 0x29c445419b8d12 0x1a443448d590336 0x29e11c8009000a) (w 0x11f438287570751 0x28ac07d84e70337 0x39644fc8e21074a 0x66c6af422781be)) (q (w 0x27e472c822703b6 0x66e71081a50d12 0xd6c3a6879b0de1 0x204405422781be) (w 0x388c11383771096 0x1e2411a87050e12 0x357c23e84bb0b06 0x66c44f81dd03be))) (q (q (w 0x69434886890a86 0x66e06f8e210012 0x774382847d1abd 0x24ec711889f0e12) (w 0x150c710819b00f2 0x23d406f8009034a 0x1d6c113419b8d12 0x139c274847d1b62)) (q (w 0x33d4515886101f6 0x37c4fc8e21074a 0x12ec2e58226874b 0x76c6af822788fa) (w 0x27e438687e5074a 0x1a440d286890a86 0xe96710819b0012 0x388c6cc8cf510c1)))) (q (q (q (w 0x1a1c6d887090766 0x11f432184e90e0a 0x7740ef8d5f024a 0x38840048005034a) (w 0x1e41d245cb81be 0x150c2e5889f0e1a 0x23d40cd81a50d12 0x8e4053888b0d12)) (q (w 0x25ac19140a78d22 0x66e27384e90c92 0x139c00586490fe5 0x3a211ccc17169a) (w 0x388443088f30d6e 0x17f44d381e081d3 0x273407480b11226 0x1c2411a87030e92))) (q (q (w 0x3ec08f8a2b130a 0xc4434486350336 0x37c30b81a50472 0xcbc08f81e0874b) (w 0xfac0f884e91dda 0x223c5a583290bee 0x172e3448ac3000a 0x2b0c2e583a511e9)) (q (w 0x29c11c86891ab2 0x1adc35c88f8874b 0x3ec11384e68b97 0x1c3403c84751456) (w 0x1a44344854313f2 0x7a113c0df1c42 0xcbc23ac0df0b96 0x69411c8227113e)))))) (q (q (q (q (q (w 0x29c34483a511ea 0x202a053c6911116 0x2182113c1b50356 0x270c42a4239952e) (w 0x29e05385b0874b 0x3c8450980811031 0xffe06f83ff01be 0x174606f815b0a65)) (q (w 0x1742324c081104d 0xffa378c9150f32 0x333c2fa80fb13c2 0x75c0ea8ac30ae2) (w 0x11f4378470d834a 0x333c46b84e501f6 0x69438685710806 0x1c362a185b11586))) (q (q (w 0x23cc47783711785 0x1c1c4e68755113e 0x207a3adc9150e12 0x17443ce894f163e) (w 0x1d6c07d84e708fa 0x1d6e45888cf02b6 0x23bc40f82ad1cad 0x24543838755113e)) (q (w 0x333a3e2c4e701f6 0x190c378868701f6 0x233c34487c508fa 0x75463a83ef0eb6) (w 0x1c342a181a503ae 0x16c43448691014e 0x1a44445868911ea 0x20ec1b881c8814f)))) (q (q (q (w 0x37c46d889f11e6 0x1fc45b087528393 0x66a321c3710eaa 0x1b8a0cdc11f066a) (w 0x1c1c32146e382b6 0x227c40f815b163e 0x190e2a188b1119e 0x29c3448997034a)) (q (w 0x2d2c23e8d948e1b 0x22ac2a18a990de2 0xcbc00f46f181be 0x1aec378810110da) (w 0x29c34888ad1062 0x1bc606f86891586 0x253c40f815b163d 0x37c46d8fa10f66))) (q (q (w 0x24dc2be4753919e 0x29c5a58d950976 0x1d4a3adc6891586 0x1bc43ad875393ca) (w 0x150c0d2870d039e 0x1bc634480a70afe 0x190e67f89970c85 0x190a0cdc19b0391)) (q (w 0x1d4a0e4c689014e 0x22c45b783370672 0x3eec72088368c87 0x1c3419b8b6e8e1b) (w 0x2adc31786430ea7 0x150c37881c913d2 0x23d434480a70afe 0x258c14641c98d12))))) (q (q (q (q (w 0x8d443089130582 0x227c1b889411e5e 0x233c06f899702b6 0x1a240e48ac30d12) (w 0xcb44564643814e 0x1bc632388da865b 0x190a3adc1b91131 0x3bb2321c0a70de2)) (q (w 0xca46ca81f10976 0x150c0cd8b4b0bee 0x72432186891586 0x6c441b419b814e) (w 0x8c40f846439136 0x74c54586310f8b 0x23d23f2c2cf166a 0x15fc0e487e50336))) (q (q (w 0x1c120cdc689014e 0x16243d480fb170a 0x23bc0ad84651986 0x1a244cb88b1119e) (w 0x66c2a186f111b6 0x11f42e841c9814e 0x3ec3d384e70f2e 0x37c35d8e8b0b46)) (q (w 0x236c46788ef08ca 0x7c22c4c5431162 0xcdc59a8705867a 0x6dc41d881f0f53) (w 0x15fc2c488db0366 0x66c0e488f50d12 0x1a444458689014e 0x227c4f085e2814f)))) (q (q (q (w 0x29c344851111ea 0x21520cdc8db01be 0x6f644f883b037a 0x29c289850f0ae2) (w 0x213a0cdc19b11b6 0x6ac42a41c98356 0x23d411b80e88b13 0x1c243818749139a)) (q (w 0x17f443087cf1c46 0x15c414b82cb057e 0x143c2d38ac31d3e 0x1a2431a85110a26) (w 0x37c30b819b014e 0x40479040e991b6 0x20ec2e5847510ee 0x144c06f88f5119e))) (q (q (w 0x1a2407488db0a22 0xe92074c19b014e 0x236c289850f0ae2 0x2932074c0a701d2) (w 0x23d42cb86f101be 0x13b43448543151e 0x149a0cdc0e9014e 0x3a7c5b783370d0a)) (q (w 0x165c2be83bb1586 0x29c260868901d2 0x2044b7419b8336 0x150c3c388ee846f) (w 0x3a40cd88b109da 0x29e348888b014e 0x37c7278101120d 0x66e06f8bac81d3))))))) (q (q (q (q (q (q (w 0xa0223ac0df16bd 0x149e06f81fd137e 0x3b122bec75b1195 0x1b9a2d3c7550e0e) (w 0x24443045e381be 0x1c0e0eb8eb08dcf 0x23ba3c3c1011089 0x34e443047cf8d72)) (q (w 0x1fce49e89008fdf 0x236a447c6b711e5 0x119446849078372 0x157438249139156) (w 0x24de0e78705866e 0x215249dcec51195 0x16c249ec0df18ba 0x1b0c479494183b6))) (q (q (w 0x196c46d4959913e 0x57e0af88da92c7 0x6724b5c2c10525 0x1b8a4bbc0df1366) (w 0xa8c1d346e381be 0x23cc35f88ee930b 0x235435f88d0931b 0x265e0ef85b0931f)) (q (w 0x22824d3c1d31cb9 0x37c487495b92b6 0x1e1e3c38828921f 0x227a4dfcee71171) (w 0x12ec28449c38b12 0x21740d588a68a13 0x27165c3885490bb 0x20c22e5c5cb0fe5)))) (q (q (q (w 0x2fca3f9c84b034e 0x210442d887b029a 0x1af447a49d781be 0x2e1c42549e1913e) (w 0x281672f8d5e93df 0x176a505c2091df5 0x11321f3c3e70422 0xd22506c0df1eaa)) (q (w 0x130457e4a17839e 0x6d458f4a2f8976 0x239c0fe88789463 0x131e2638a84948b) (w 0x1b6a526c0811021 0x6e44704a57820e 0x29d606f8aa894cf 0x2a1606f80910899))) (q (q (w 0x29c57e8a2f1ae9 0x2a3e52a88b6945f 0xc8a54bc0df1a25 0xb545194a999b22) (w 0x672519c20f0646 0x37c0d0419d81be 0x135606f84d48343 0x67a2d0c0df0b41)) (q (w 0x37c0d1419f81be 0x14d606f85348347 0x14c2299c0df0a65 0x37c2d1453181be) (w 0x136606f84d88b47 0x135a26dc0df09b5 0x37c29b44d781be 0x112e06f844a8a6f))))) (q (q (q (q (w 0x1122226c0df0899 0x37c227444981be 0x1cae06f872a889f 0x246a509c0df1425) (w 0x37c559491b81be 0x2a9e06f8aa6953f 0x2a924eac0df13a9 0x37c5644aa581be)) (q (w 0x2ace06f8af09553 0x24e255cc0df15e5 0x37c38b493981be 0x200606f88008e2f) (w 0x255a562c0df15cd 0x37c35a495781be 0xf4e06f83d28d6b 0x2bb24fbc0df13ed))) (q (q (w 0x37c5aa4ac981be 0x2b3606f8b989597 0x24fa571c0df1805 0x37c528493f81be) (w 0x2b9e06f8c6494a3 0x2f8a576c0df18b9 0x37c3d74aef81be 0x2bc606f8bf28f5f)) (q (w 0x388a3ffc0df0ffd 0x37c7094af381be 0x2b9606f8ae49607 0x2d02586c0df1c95) (w 0x37c7194b1781be 0x2c8e06f8e309643 0x9ea594c0df1d81 0x37c786427b81be)))) (q (q (q (w 0x270606f89c09663 0x7124c5c0df1315 0x37c79e41c581be 0x28fe06f8a3e966f) (w 0x3ec24bec0df12f9 0x37c7a64b4181be 0x14ae06f852a968f 0x3c2a5a4c0df1895)) (q (w 0x37c7a74b4d81be 0x2d4e06f8f2c96a3 0x2c925aac0df1f85 0x37c1c84b2581be) (w 0x28ae06f8a2a8723 0x375201fc0df007d 0x37c74e4b5981be 0x2d7e06f8d0496b7))) (q (q (w 0x1c825b0c0df1dfd 0x37c7ca472181be 0x2dbe06f8c2496d3 0x7a574c0df15d1) (w 0x37c2f3401f81be 0x2b606f80ac8bcf 0x1eb24f9c0df13e5 0x37c07347ad81be)) (q (w 0x2dce06f8d8e81cf 0x252a5c2c0df187d 0x37c790494b81be 0x2e4606f8f069717) (w 0x264a030c0df00c1 0x37c098499381be 0x4c679b895681bf 0x18bc57f843516c9)))))) (q (q (q (q (q (w 0x28be5408a2e96cb 0x2fda5cac79109b1 0x2e7e2888b99880a 0x18c25d0c94f0341) (w 0x2e9634285af0766 0x2c6a5d4c2bf10c1 0x2e944f04b1b8672 0xb142834ba58d12)) (q (w 0x1a1c3318a349757 0x3a640a785f504ca 0x28d65d285a88cc7 0x23c25d2cadb10ed) (w 0x146764a35946a 0x136a5d6cd8315fe 0x2adc31949b7936e 0x21b2319c1eb0456))) (q (q (w 0x21d25dcc8a91a0e 0x27a243ac8bf1a0e 0x198c47848bf83ae 0x21140a888708cc7) (w 0x21d41e5874110d2 0x218467a8ba51772 0x2410c80a5051e 0x2eb416a82f3000e)) (q (w 0xcbc47f88c110de 0x18bc4038cb50b06 0x16ec34881ef058a 0xa3e56185dd1696) (w 0x12ec2dd8a050c95 0xa3c2c18b4b0cc2 0xcfc0d281d703be 0x201c19783410cc6)))) (q (q (q (w 0x23c434489e1058a 0xcfc0f885b1146a 0x23c434489e10672 0xa3e3318a351502) (w 0x23c434486851585 0x3952147ca35051e 0x2e843c942f38e56 0x9410c458389b2)) (q (w 0x21bc67a82f28cc7 0x147c54085af034a 0x2f642ca42f38a22 0x31441a082f30e57) (w 0xa3c31a82cf052e 0xbcc5cf872a85e7 0xbce628828f0c6a 0x22c447283cb0b05))) (q (q (w 0x16bc0d28cf510de 0x2e7c4608a691546 0x3a642ca84ed0a22 0x16fc1a0886305e6) (w 0xcbc430828f0c6a 0x160e5cf859485e7 0xbcc15f8e990b29 0x36dc342862a8b2b)) (q (w 0x2eac71c472b857e 0x146c197872b0432 0xafc19f86930b2a 0xbcc15f8abf05e6) (w 0x16560048d5e85e7 0x1cae628823f0d29 0x864012829116ba 0x34fa3a0cda9157e))))) (q (q (q (q (w 0x36a43a0828d0e56 0x1c244ef85328e57 0xa3474882908e83 0xa3c31a872a900f) (w 0x12144f7472b85e6 0x21d645488b91156 0x22ea39cc7391181 0x1ce639c88cd101a)) (q (w 0x233445d8dbb10e1 0x23d419289c49177 0x277c3de88751176 0x21bc0d087090e16) (w 0x2c142848b8e864b 0x18d41f58cf5064a 0xfb42ca8422864b 0x35321f5c45908ae))) (q (q (w 0x360c52f80a300a6 0x306c34a84bb07d6 0xa3c31a83250b52 0xd0443082f318a2) (w 0x3d0438a8694864b 0x17743428325000e 0xed40d281df0c62 0x3894317860f04d2)) (q (w 0x7bc0f588bf0b7e 0xbcc628828f0c6a 0x67a179c72b1d32 0x245471e4325929e) (w 0x103c29843eb833a 0x317c17981f08a13 0xcbc19f83390766 0x16563e788f485e7)))) (q (q (q (w 0x682395c0810341 0x10644ce47cf80fe 0x1cfe011873e9177 0x19ba45fcb6b0899) (w 0x1db247fcb11061a 0x2c2a4f7c4ff0a06 0xc341a24a058b7e 0x17ac1118d2e868b)) (q (w 0x25844828bdc8447 0x297e2b38b04946b 0x67a585c213161d 0x7060a581c1120a) (w 0x283a587c09708b1 0x10bc3114a0f8242 0x11ac3d387cd0b46 0x2d2e0918c60885f))) (q (q (w 0x168a035c60f00d5 0x17ea5b5c45d0a8e 0x52c0cf4ba1999e 0x2eae07e86da974b) (w 0x49a5dcc2ef1c11 0x24aa5dfc0050012 0x1d8a5e1c7070f4e 0x1d8a5f1c4ab019e)) (q (w 0x2b3a25ac4b50186 0x183464b4bef8936 0x2c741328abe97e7 0x2c763af83ac84cb) (w 0x3f409a80c30339 0x68c4a787168187 0x30064e68ac497f3 0x1132601c7451c91))))))))) (q (q (q (q (q (q (q (q (w 0x2776232892b13ba 0x3922602c51d0b65 0x240a603c70b0dbe 0x1fd45444903854a) (w 0x30267778dd28feb 0x204c60cc1af105d 0x2ee61c78bb8984b 0x383c32789bb1505)) (q (w 0x309e10785da9377 0x3e624f80f901c9 0x29d2541c64f1505 0x3c8c44f4c2b890a) (w 0xb7c0a58ada986f 0x311616f8ada987f 0x14da625c7910251 0x1b1c4774c57890a))) (q (q (w 0x218262ec89f18b3 0x1e6429b4c618576 0x15cc61089a098cb 0x3712610c5a90ace) (w 0x2c9a59fc247167e 0x17dc60e4c9799d6 0x182c2fa8b66983b 0x2d9e3178abf0c62)) (q (w 0x1ac2654cbf317b5 0x17ac3138681175a 0x2baa5d6cb670bea 0x2fda575c14d18ca) (w 0x2c9c5e88cf30f2a 0x30dc53d89588f2b 0x19fc65486b0995f 0x182c3178629045a)))) (q (q (q (w 0x27844ac8caf0ae6 0x6c42c8467f986e 0x227c33f8c589953 0x31664bc88608cff) (w 0x127a657cd6710c1 0x1a4c1224cb79aea 0x17dc32f8a04997b 0xe743328eec8cbf)) (q (w 0x31944b04a058c1a 0x1abc4f04cc582b6 0x31744ac8c370cfe 0x1abe13281f08cff) (w 0x2566588865f0cce 0x2faa4b3c5e312cd 0x18a4343860d183a 0x27842fb8c3893c3))) (q (q (w 0x307677b89e097d7 0x1ac44d08cff12cd 0x30de2fa867f0d02 0x30da61cc07f033d) (w 0x2fcc31782c7052e 0x227c4f08beb183a 0x2fce67f8b5297d7 0x17fa60ec4850a65)) (q (w 0x25c3868421164a 0x2fca210c67f00f2 0x255c4e7842103ca 0x133443084950016) (w 0x1aac6f48b670b52 0xc2c0f7867f0d16 0x182c1e086270612 0x17dc10c868d0bea))))) (q (q (q (q (w 0xcec11986670652 0x226a210c9e117d6 0x259c43f88990dc6 0x150c2bc81bd0cfe) (w 0x108431786b1052e 0xcec5d68c210da2 0x2fac33383090d16 0x108634689e10bea)) (q (w 0x10822ffc48509b5 0x200c428442192b2 0x1b8e33f889b110e 0x256651583eb1109) (w 0x21cc41b8a0701d1 0x292a074c67f1136 0x1467449e180f2 0x2c9621088b09457))) (q (q (w 0x16ca5d6c2a30dc1 0x40c26b4beb8ae2 0x6c454e4bf389f6 0xf3c1568bba9843) (w 0x254c1d6815902aa 0x6c461084db0342 0x1e4426d43cf8206 0x31760d5884a986f)) (q (w 0x1b2a663ccc71589 0x2440d14cd582aa 0x68c22384da99b3 0x53457844478a6e) (w 0x33ae1c489a699d3 0x33de6d085710b5d 0x230a680c5490b41 0x2cd44bf48c392a6)))) (q (q (q (w 0xd161a28686966b 0x198e14886630519 0x168a682c0e305e9 0x14844a04d0788ee) (w 0x343676489a11283 0x34bc2df82251795 0x344e232892a9a23 0x1f02691c2111ddd)) (q (w 0x74467b47c18442 0x34a63c0895699ef 0x18a414b85dd1241 0xf40b049218c5e) (w 0x58661d8458807b 0x34b61798b7f16b9 0x1a92698ca4716bd 0x3dd413f4c019802))) (q (q (w 0x19fc4af88989a6f 0x12a4022876292bf 0x2cdc5768b130196 0x273c0cf80130f36) (w 0xfd40a58acb12ae 0x1db2254c7af154e 0x2b02576c4ef09e6 0x1db269cc7550fc2)) (q (w 0xed269fc46308be 0x29dc2d44d419a96 0x1aec2ad87ae9a8b 0x2e565ca89569ab3) (w 0xbfc51c4d678796 0x4d410f800f04a6 0x68409b83ad0186 0x87e1b88c008187)))))) (q (q (q (q (q (w 0x1c6217fc64f0ffd 0x304a51cc46d08e6 0x100622b84590802 0x28ba600c6911a21) (w 0xda517cb050a22 0x894059801d027e 0x16c420685d908b2 0x7628f85f107b2)) (q (w 0x27d201bc1ab1005 0x30c1d440b399a6 0x103633f8ac48187 0x222a0e4c1c91131) (w 0x10042d845d99cae 0x34462a888549007 0x3cd426c4d7591ea 0x14846724d7f8252))) (q (q (w 0x213c58988468a43 0x22140e4895e99cb 0x148467685aa92bf 0x148420d8d9e8a43) (w 0x148420c8d9e8a43 0x3b244a08a688a43 0x6ac42d45ab8b62 0x253c7df4a69914a)) (q (w 0x226433f871712ce 0xa5c4e1867f12ce 0x115c03c8c8d0b56 0xb0c4bf45ab8a42) (w 0x2232164c5ab0592 0x226a2d5c8d102b6 0x2bec38b4d8f8cb6 0x367602286ca95f7)))) (q (q (q (w 0x32526d0c2df1591 0x1a2c2114db38576 0xd641b586d49b73 0xb5c55981991d12) (w 0xe8433f87170dca 0xe8433f896685af 0xc4c1a783a89b77 0xd3e1d0867f043a)) (q (w 0x21826dfc1011715 0x7442d74dc1852a 0x46c75d4dc58aee 0x372e048844e8237) (w 0x26de08889b71821 0xbac09e8d650519 0x373e1b182949acb 0x15c459e81d51d8d))) (q (q (w 0x375624288ce9ba7 0x255a2ffc3cb0bfd 0x375431f4dd78cfe 0x37861c888aa9bbb) (w 0x236a25ec4bd0949 0x374446e4de3891e 0xa5c4b34d219a42 0xc9619287169ba3)) (q (w 0x255a54bc6c1152d 0x15245984ded9c86 0xace15988609bef 0x29526fcc10509b1) (w 0x218252ac6910d1a 0xcbc00f4dfd841e 0x13862708cf29bff 0x77c704c8031545))))) (q (q (q (q (w 0x38460ee88da9c17 0x23d26ffc98d1bfd 0x308c22b488f911e 0x386e447801e9c27) (w 0x2f3e03f8e93179d 0x2682018c32b0061 0x16c416885af188e 0x174431b8dcc85a3)) (q (w 0x277c4e683590657 0x25840ad87090e92 0x28542d445d18a92 0x89e113889e8e93) (w 0xf0250acf5112cd 0x106422a47498e92 0x389627a85a09c47 0x31c087817f0079))) (q (q (w 0x2c7c040872b015e 0x2be1068860807b 0x236a0bfcf5104fd 0xbcc33f4e2d835a) (w 0x2d6e0d38b5a85e7 0xe5a5afc6bb16bd 0x1c29e4397800e 0x2f7635e8bdc8a7b)) (q (w 0x341a718cb5d0cfd 0x1aec6804d078d8a 0x344e3628d129a03 0x2a0a056c6c10159) (w 0x1b142174a838d6e 0xb260ed82c8885f 0x18ca441c3bd1105 0x1adc4dd46338462)))) (q (q (q (w 0x28d635e8a349377 0x702719c0e309cd 0x6cc29541c18356 0x172e2e58b568a57) (w 0x179a574c6bb15d1 0x1b1c37045e78d6e 0x252e35f894a8dc3 0x34c25abc6c70751)) (q (w 0x133c6bf4d318d82 0x1b263648b849aff 0x1882363c6c71759 0x1b0c49046218d7e) (w 0xe8433f83aa8d87 0x68438387550757 0x82e2f9820a9243 0x2b2270c02b09c1))) (q (q (w 0x1afc5aa40ad8ce6 0x277636289dc96ab 0xbfa06dc0db1c65 0x1af410f42ff8d6e) (w 0x1af63628b72843f 0x122a3b8c3e10ee1 0x24440cf448b8d82 0x36ba488c07f0542)) (q (w 0x303c7374b73802a 0x2eb627a8a96970b 0x278a6d7c2971d05 0x16b2719ccc119a6) (w 0x183c3174e3783ae 0x253c07d81a09c73 0xecc0184e3d89ce 0x23cc35f88ef1c36))))))) (q (q (q (q (q (q (w 0xece08188348063 0x218200fc031003d 0x292c1da403198f6 0x27ac70d4e418562) (w 0x213a00fcd43003e 0x12144e24d438352 0x216c35f8856938b 0x19b6710866c90b7)) (q (w 0x386e44686bf1121 0x218200fc01f1bfd 0x34a439c4dff840e 0x7e197801e8e73) (w 0x20da197c7d51bb9 0x21da548cf931522 0x291c6804d29916a 0x14cc3cc819e948f))) (q (q (w 0x6940c581bc8f33 0x20d408088709bbb 0x391e036818e9c87 0x5dc0b9804d0321) (w 0x5ce6b681f0809b 0x32520c8c1cf0ab9 0x2182116cc85045a 0x56c4404c859e02)) (q (w 0x56c4454c959156 0x222c4fc889e9c97 0x196e19f865a93f3 0x190e32d833f0c85) (w 0x21cc41b8dbf110d 0x1c440cf465b9196 0xa8c4b34af395e6 0x39666df88309c9b)))) (q (q (q (w 0x397e00380090149 0x39867af8cc31161 0x19e2731c2ad12cd 0x279c46e88e11212) (w 0x279e53388a49213 0x2202254c54b0951 0x3966455886d1cb2 0x67a735c0ff0341)) (q (w 0x2046f64bc39786 0x226444a881310fe 0x152445c4e738cfe 0x3a0e04888b29ceb) (w 0x8da743c1b31075 0x2d8441287b3129e 0x8de42081b3116e 0x62a745c11901c9))) (q (q (w 0x39d4455404d809a 0x13561e584d48317 0x2062604cc090529 0x3c543124e758542) (w 0x3a4619b870c8c4b 0x16f432082d51391 0x313a2dec6350b6a 0x119444a4c4f8982)) (q (w 0x13042634e939142 0x131e232888c8983 0x171a74dc2bb1b51 0x118473745c78bba) (w 0x29ba74ec5a11256 0x2462433c3d710ce 0x2cf46d645218a42 0x29be19a81e09233))))) (q (q (q (q (w 0x192a3bec77d0c51 0x1d9c60b82f10d06 0xbc424e82e70b76 0x14442d84767982e) (w 0x3aae4bf88589d4f 0x20e04182a51315 0x262e33f8967113d 0x54475dc68d1115)) (q (w 0x253c3468b529d7b 0x1e740ef82b110c2 0x3af461585330cfe 0x121442a85b1034a) (w 0x16a42a185670aee 0x23c42d48567119e 0x2e3c460479d8d12 0x15bc4d084030f3a))) (q (q (w 0x15be2d485670d12 0x1a1a3cecc3f10e1 0x15be2d4856f0d52 0x243c37789cf0079) (w 0x51a01ec6b512ae 0x15dc42a46a98616 0x30fe0d583ac8ddf 0x3af60a6815b108d)) (q (w 0x2152388ce210e21 0x672710c81f0352 0xdbc44a47418e82 0x13ec69c4ec19096) (w 0x1c2c36f8e189d8f 0x3b5e0ad88ce9d97 0x3b8644c81b51031 0x2182773cf4710e1)))) (q (q (q (w 0x16444174da39b46 0x19fc1d44ef5912a 0x326c60888449def 0x3bf60d588569df7) (w 0x16c277fcc9b10a9 0x15c70e4d779aee 0x3876368899d08b2 0x191232ec65d1129)) (q (w 0x152c2c3464586de 0x161e553893f1b6a 0x24fa5ecc63517b1 0xfe425a4db589ea) (w 0x3c1e3c0844e9e03 0x20824a0c9411501 0x3062784c8a1036a 0x202260cc81319ee))) (q (q (w 0x30640d881b519ee 0x119c0e3893e9833 0x3c2e00f889e838f 0x5642a381991e4d) (w 0x14c426d859b09e6 0x166e24281290a6e 0x14da786c01f12c5 0x103c78ac48502b6)) (q (w 0x2304610883a9e33 0x23b41bf88529e3b 0x2c2e3488b0a9e43 0x3c8e2fe84070b61) (w 0x3c8c3428eaf0b59 0x7c0d28cff044e 0xf6c5934eaf8462 0x17ee2fd83db8776)))))) (q (q (q (q (q (w 0x2bdc317860f0845 0x7c46e88f25800a 0x19fc1ed85fd0652 0x8c43498f0b003e) (w 0x1a4c2fd8b0b1d5e 0x209a1edcb0b0462 0x17ee40c88251d9a 0x1882757c01f19fd)) (q (w 0x209440e88270bbe 0x6947584621836a 0x3b3434686209d9b 0x3abc1d38f09044e) (w 0x259c3af87cd0fc2 0x19fc20587170bc6 0x18865858f0b003e 0x3bbc149823f0911))) (q (q (w 0x188443080a1041a 0xcbc5624489803e 0x255c49f8dda865f 0x144118af68c43) (w 0xf6e24483db0d26 0x11640158dcf0645 0x37d2244c0a1041a 0x259a411c3230462)) (q (w 0x2d0c46e46398c72 0x12cc2f04b0b91c2 0x259c33d88f704a6 0x1d7c33e8b430ff6) (w 0x10ac2f187e10e2e 0x23522f0c93f154e 0x3c2c2f088c70a56 0x14ae349801f0cfe)))) (q (q (q (w 0x14ac42086c91079 0x362c7868f0b1616 0x239c36488d88a57 0x3c346c5852b11d6) (w 0x254c473452b9e16 0x2d0c34685ca8bc3 0x1d7c2f085e30fc2 0x3c2c00f867f0e2e)) (q (w 0x23546fd88408b97 0x11e23fdc8c711fa 0x24bc1e4842d0ca2 0x4a4151894b1ade) (w 0x1e442e587fa88f3 0x172e00f86931bae 0xa8c4a587771add 0x20cc41e84f909e2))) (q (q (w 0x1ddc27d88c28eef 0x20cc4a988f89067 0x2ac78585e10b96 0x178c3e687170ebe) (w 0x165c00f867f0882 0x21022e5c3db0a56 0x1ddc23c45e18362 0x17840d88835107a)) (q (w 0x172c46088f11cb6 0x1f343f0852b0b2e 0x19fc6eb85e30f22 0xf6c0558f0b003e) (w 0x1a4c348844110c2 0x16c420085ae8157 0xa74329899a8803 0x12cc1fb842b04a6))))) (q (q (q (q (w 0x11d44b389390e42 0x234c4658aa71642 0x337c6738a7288f3 0x26c349800515ee) (w 0x166a055c0ab07b6 0x1e443cd812909de 0x23544708c91139e 0x2ec2295c8c711fa)) (q (w 0x281c0c98b1d039a 0x237c2428c5709b6 0x166c27a8f608b37 0x375c38b87910f36) (w 0xf0c207852b0cfe 0x2bdc019801f08b2 0x3c2c34983db0136 0x1d6c27a84788b37))) (q (q (w 0x7c33f859b1196 0xf0c57b840f0a56 0x1a4c1ed809b08b2 0x1a4443088c11e16) (w 0x2e9c03b44798156 0x11e40ed8af719ee 0x2ac019809b000a 0xb2405e407787b6)) (q (w 0x287403b40ab83b6 0x1de24483db0136 0x15ec7924479866a 0x14ae33f8a148913) (w 0x3ac40de457b803e 0x7c0d28f0d0b37 0x12242bd88608b97 0x11e42e586931e16)))) (q (q (q (w 0xccc19481f107b6 0x1a442df447980ee 0xa4c1948e6c8913 0x26c03b8479041a) (w 0x83473d807787b6 0x10cc57b43db800a 0x15ee0cd88f488f3 0x31dc6388e811841)) (q (w 0xa8c41e888d0b97 0x1c5c4b389cf0ebe 0x3400f867f1bae 0xa8c2bd475b90c2) (w 0x1dde7408a9c8af7 0x20f2419cc770daa 0x1d7c5a6890f0b96 0x1d6c78545cb8e2e))) (q (q (w 0x1dc1ed83351182 0x20f4419888c9187 0x234e2f58c2e9067 0xdac421877718e1) (w 0x214061477797ba 0x221c54d8e3f1426 0x30e38b875f105a 0x18343418e9f0d61)) (q (w 0x7c406187770842 0xa5c14e82991066 0x11d44b3895306d2 0x3c2c00683290666) (w 0x273c37e83351182 0x1d7c1ed88611bae 0x1dc00f867f0e2e 0x1dde3c884d68187)))))))) (q (q (q (q (q (q (q (w 0x16fa419c8d311dd 0x2eca47bcc2d0d1e 0x84c0028b4f0ee2 0x30bc4698d788427) (w 0x287404d8b528ee3 0x1dc4a987550e0e 0x3c341ed88611e16 0x234c47b8213066a)) (q (w 0x11e459342139066 0xf943b882130b52 0x241448a421391ee 0x1c6b443e597ba) (w 0x20ce0ea8eb08ee3 0x2b2c4e78711007e 0x12c2469c67f1bae 0x130c54e44b1800a))) (q (q (w 0x3a645b248f79086 0xdc45ef85cb052e 0x1d7c6eb89cf001a 0x2d9a2e5c67f0e2e) (w 0x3c2c00f867f087e 0x1d7c2e588f70eb6 0x19fc6eb8717139e 0x3c2c4608213003e)) (q (w 0x10fe2588861066a 0x7c21f8e3f11a5 0x10fe2588861066a 0x7c21f81a50b35) (w 0x14445a5443f866a 0x11d221fc43f0b37 0x7c33f85b1034a 0x15a478585671972)))) (q (q (q (w 0x29ec2cd8077087e 0x166c03b843f0aca 0x172c5cc85a88b97 0x166c03b8213087e) (w 0x10fe01186cc8427 0x84c19a8f0d0185 0x166e34286288187 0x2d2c57b8bd1086a)) (q (w 0x19fc31c40c38186 0x172e061826f003e 0xf8c37b8e2317a1 0x172c04d8b4b0246) (w 0x230a1f1c0c31186 0xa5c13640c38186 0x1682136c3ad0752 0x9b43ae89871ebe))) (q (q (w 0x1c465184350d12 0x126412581f117a2 0x48c53c869109da 0xccc1f180c31696) (w 0x7c33f80050652 0xf6a038c5cb04de 0x236a061c0a118d2 0x84c061886100e2)) (q (w 0xcd478640719e16 0x29e2038c21300e2 0x3db433f40c38246 0x1404f890c8427) (w 0x8fc15a828c8497 0x6942d8426d841a 0x57c0de851307b7 0x360422943e3803e))))) (q (q (q (q (w 0x7c1ed815e8b97 0x10ec0a280be8c53 0xb240d286290a3a 0x7c0de815f044e) (w 0x89c0af81bd1d92 0x242c02f4145803e 0x25c56b841b00ce 0x1ebc30d821e80bf)) (q (w 0xa443040678336 0xf6156803c8053 0x39c221dc1ed14e1 0x371a314ccd30422) (w 0x1a8231cc5d50462 0x14ca1d3c3a70c32 0x14840af45338f1a 0x14860d28227037a))) (q (q (w 0x1b3640f82ad113d 0x5861f08161197d 0x2bf23adc29b014d 0x1e361de850b0926) (w 0x2bba461c1011229 0x2ab43db86550b6e 0xd12469c4130db2 0x14c38a44098812)) (q (w 0x31ec01280a51cbe 0x7bc11f8387051a 0x60c77f4025803e 0x73c4bf8717129e) (w 0x27940128631034a 0x18c4012897f0bee 0x34c443d402593a2 0x392443988451396)))) (q (q (q (w 0x230477d870b0dbe 0x50c0f9807907be 0xa3463d88070276 0x18c42ee801f047e) (w 0xd044e881cf034a 0x4ec118897e8277 0x9634b8631004a 0x4ee0b1836516d9)) (q (w 0x21ea0c1c505148d 0x8de0058d61046e 0x8dc1efc1831075 0x23ca11bc5290d2e) (w 0x2d043d5891d08de 0x13b4619446f8d2e 0x193c5d68a971182 0x60e2a48183107e))) (q (q (w 0x32fc1f0828908b1 0x23046c5878e8bef 0x21ec47e81010bee 0x8dc23781831082) (w 0x1a5c4f288db0a92 0x4ec1b382430b7e 0xd2451183050d22 0x78c1c48231143e)) (q (w 0x9431885dd003e 0x198a012c697034a 0x946d485eb1a9e 0x1f12012c631003e) (w 0x237a09dca8b16fe 0x2bc4348870b19ae 0x21cc41b88e1140e 0x60e34b89e510a2)))))) (q (q (q (q (q (w 0x27940c183df11e5 0x6942ee801f16ba 0x4ec01281d919d6 0x60e34b85290c62) (w 0x8fc50f85eb100d 0x940ec801f0306 0x23c2012c6310276 0x2de440341838c96)) (q (w 0x78e00f85eb16ba 0x6840ce807d1d01 0x8de0ea891880fb 0x2d7a1efcc771d45) (w 0xce46a0446f89ea 0x16bc2b28eac8c97 0x20fe0808b908f8b 0x24fc2a284610ed9))) (q (q (w 0x261c5b589ef154e 0x3a942d848df92ae 0x16c41648e9e91fb 0x920edc1db1d92) (w 0x26545d24025857e 0x13ec6fc470f8e1e 0x24660ee85ae921b 0x111e2438109088d)) (q (w 0x27ba497c3051391 0xc044cd494b9756 0x19e412983f509fa 0x200448e83a90e42) (w 0x2f924b3c5e30eaa 0x83c056497f841e 0x36c422c420d841a 0x24aa4cac6310526)))) (q (q (q (w 0x27544c385531472 0x266e5ef83710eba 0x2b2c23a83511565 0x367a1a8c3a10cfe) (w 0xeec57c49e583ba 0x28762b485ac942b 0x302a51cc1af0e55 0x18c20bdc17d02f6)) (q (w 0xa84404417d857e 0x29c61f08e1c948f 0x66a53cc5770b59 0x1caa578c2ad036a) (w 0x112245fc081117e 0x136c279859d0822 0x1e443c083cb1ace 0x151c38c459d92ae))) (q (q (w 0x9c41ab47198a8a 0x23c2585c2df1992 0x314441e468f8d1e 0x210c36086c51082) (w 0x2044364b418d76 0x20445b480f901e 0x1b144394b43904a 0x2d0441b4b4f90f2)) (q (w 0x234436288ca9683 0x2d9600f887696bf 0x325a360c6c11255 0x13ec46a4b6d8ace) (w 0x136426d8485106a 0x2de60028d1689b3 0x2b2c509814b1f45 0x233a5bfca131de6))))) (q (q (q (q (w 0x68c0ad8b918d16 0x207c0ef82d09733 0x2e9e048807f1162 0x19fa109c6c50425) (w 0x2dc4ec4bab8682 0x21540a883771d4e 0x20ec47281fd1d62 0x16fc5d588cf10c6)) (q (w 0x3dac31a82df0f8a 0x9bc339828f05e6 0x236c33f801f10ee 0x2e6205bc8ef0426) (w 0x2e9c0808e19137a 0x236c33f801f10ee 0x20ea147cf290426 0x1adc47a828f135a))) (q (q (w 0x19fc44580b711e6 0x23ca05bc21311b6 0x1a3447a86b71a5a 0x236c33f88ef016e) (w 0xb7c79440b78426 0x222c00f8877051f 0x1ae447a867f0d1a 0x1c2c36f8315016e)) (q (w 0x21dc5d381011732 0x23d4346888b003e 0x84c46d80b70d72 0x26341a0883b0cfe) (w 0x2de33f80b70c2e 0x21ea2dfc69111e1 0x19fc00f88790d7e 0x1ade5b2867e8d23)))) (q (q (q (w 0x236a35ccb410cfd 0x1aec43e42138426 0x1aee33f801f10e6 0x26b62b9860b0d61) (w 0xebe2d88523075d 0x27aa4ecc1df1515 0x7c0f781eb142e 0x3b2c0ce4a1798a2)) (q (w 0x17f42018a109683 0xed40ee83488bfb 0x1e725ccc67f003e 0x19fc00f88c1124e) (w 0x1b14443479d94ee 0x3b2c46146c5911a 0x77c62449278202 0xdcc16d8358974f))) (q (q (w 0x210435f883c85b7 0x21846b68b9886e7 0x1afe3468213016e 0x386c42d8e3b131d) (w 0x25da420c69106e6 0x1e744344b99916a 0x1c445cc882b101e 0x2154276867f003e)) (q (w 0x6ec6d885a9164e 0x23c40f98841135a 0x1a2c35886891b6e 0x7c34686bf061a) (w 0x75c0ef81dd034a 0x19fc05b8861076a 0x1aac31741bb8426 0xa3c70d430d8376))))))) (q (q (q (q (q (q (w 0x33a438586df062a 0x216c0dd8567131e 0x7741b9810103ae 0xc34348867f076a) (w 0x26320ddc68d0426 0x2dc43081bb057e 0x310446041bb8cfe 0x2d72147c4ed0a22)) (q (w 0x2dc430830d8562 0x1b121b9c1bb0cfe 0x31445a789270d1a 0x1ae4794867f003e) (w 0xed40d281bb0682 0x222a348c67f06e6 0xd0445a83eb1d96 0x1a2434688f1034a))) (q (q (w 0xed434881d70376 0xdce35b867f06e6 0x221441a8ecb1619 0x7c438884f1c86) (w 0xce40dd46918cfe 0x75c34846b78cfe 0x23c435b81f1138e 0xd04344868d0d16)) (q (w 0x2dc43081bb067e 0x2d7a344c3730cfe 0x31441b986890d16 0x2baa0ddc67f0376) (w 0x2045be4373890a 0x19fc1c981ba8d13 0x2dc6b688608727 0xe4c33f81bb0716)))) (q (q (q (w 0x16521c5c88f0377 0x35c433143938376 0xed419f8b5d0d23 0x4044d981a08d6f) (w 0xe2c0d283410d72 0xa4403c828d03e6 0x19fc05b8861057e 0x38c235cc1bb0d76)) (q (w 0x1ae41da833f0d22 0x19fc15f838b003e 0x1ada348c0b710c2 0x7c15f869105e6) (w 0xe2c33f80b710c2 0x2d720ddc1bb0b2a 0x6ec1c583b504ba 0x2dc430867f057e))) (q (q (w 0x2dc1798212816f 0x20a05bc38b0726 0x3234412408388d2 0x61c6ab8c8e8377) (w 0x7bc0b1838d01e2 0x89c4e888588427 0x2db2109c1a50426 0x3bf448742f38ae6)) (q (w 0x2dc44688a112b6 0xe4e28985b08717 0xc922b9cc5d1129 0x2182192c0b70122) (w 0x157454845959d36 0x218233fc1a51b1e 0x6d444e4691812a 0x2dc4c246b7903a))))) (q (q (q (q (w 0x1aee05b8b688d73 0x255a35fc0b71899 0x6c440446c5816e 0x2bc4442479d836a) (w 0x20ae46b881911a2 0x4ee15f813b0c61 0x23ba01ec0b70079 0x193c57748419bb2)) (q (w 0xd6242dc0b7090a 0x1ffa1acc15b06e2 0x180e05b854f0c06 0x223e0ac84130a6d) (w 0x112a223c155088d 0x15ac032492796e2 0x9dc57d4065883e 0x9de05b8da105be))) (q (q (w 0xeb224cc49911e1 0x18d417a43ad816e 0x129631a84a485eb 0x1682495c0b71255) (w 0x2dc33d45a1816e 0x19f605b867c8cf7 0x19e233bc0b70ced 0x124c4784679816e)) (q (w 0x125e24b88f08927 0x128a24fc635093d 0x18d425344a38c6a 0x127624e88f0894f) (w 0x1a7a311c0b70c45 0x2dc352469f816e 0x1a8605b86a08d4b 0x1a522d1c0b70b45)))) (q (q (q (w 0x18d433546958c6a 0x198633088f08cd7 0xea2178c2f111e1 0x2dc50943a9816e) (w 0x246e05b891a92af 0x29fa4c2c0b71475 0x2dc553498d8c6a 0x26b605b8ab2931f)) (q (w 0x2b1a4d9c0b71571 0x2dc56c49d1816e 0x1ed605b87b49427 0x1f7a51dc635171d) (w 0x2dc2f147df816e 0x24e605b89388bc7 0x200238bc0b70e2d 0x2dc5624801816e))) (q (q (w 0x1ad605b86b494ff 0x2b224fbc0b713ed 0x2dc5654aa7816e 0x2ae631a8bc49567) (w 0x3632562cc1711e1 0x2dc4024ac78c6a 0x4ae31a812a900b 0x2a1a564c0b718ed)) (q (w 0x18d417b4a878c6a 0x24fe05b893e85ef 0x2f5a530c63514c1 0x18d429d4acb8c6a) (w 0x2b6605b8aee8a77 0x351a577c0b719f1 0x2dc3d74af18c6a 0x1ffe05b87fe8f5f)))))) (q (q (q (q (w 0x393a572c0b715c9 0x2dc67d4afb816e 0x243e05b890e961b 0x2cc213dc0b704f5) (w 0x2dc5104b31816e 0x270605b89c09443 0x2cda5a7c0b716ed 0x2dc51f4b37816e)) (q (w 0x1e3e05b878e947f 0x2d424bec0b712f9 0x18d410b4b51816e 0x2d7e05b8b60842f) (w 0x319a390c0b70e41 0x18d445e4b61816e 0x27ce05b89f2917b 0x23c23d6c6350f59))) (q (q (w 0x2dc07348839106 0x2da605b8b8a81cf 0x12b239fc6350e7d 0x18d437b44ad8c6a) (w 0x1f7631a87dc8def 0x37a4c9c0b71325 0x2dc51940df816e 0x29e05388f09467)) (q (w 0x29d2293c0b70a4d 0x2dc1ff4a75816e 0x158e31a856287ff 0x23fa547c635151d) (w 0x2dc5b548ff8c6a 0x2c7605b8b1c96d7 0x32da5b6c0b71855 0x18d407c4b718c6a)))) (q (q (q (w 0x19be31a866e81f3 0x70201bc0b7006d 0x2dc6d041c1816e 0x2df605b8dbe96ef) (w 0xf3a5c5c0b71acd 0x2dc09843cf816e 0x12a605b84a88263 0x2fe25c7c0b71c49)) (q (w 0x2dc5ca4b99816e 0x2eae05b8df6972b 0x331a5d8c6351861 0x2dc4884bb3816e) (w 0x12f631a84bc9223 0x2f0a173c2e711e1 0x2dc39c4bc3816e 0x161e05b85868e73))) (w 0x11d25e2c0b7187d 0x2dc7314475816e 0x2f7e05b8dec97af 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17531416866987303042629638),(14,1121523315909451977),(15,1581239),(16,132506654736553),(18,72846045642423973819949147),(20,96767157788718),(23,8523328107792261324935),(24,1085462629361762350),(27,175926223003677),(30,2292135140716798537845607898546193),(31,86446239720610822038487062),(38,544759510679549847462585991314),(47,113813211979915),(48,1585329197751664657),(50,8080619774019407945867),(51,316950433158321367939996409888),(52,132506654875817),(53,8892321548159524642955),(56,136903090692231),(58,544755279439118145865691332752),(59,963884132261617799),(62,14352854951277199802385),(65,34155954825249060334985233),(83,995415378846400626),(84,117659959230615),(85,8301967162414535393416),(86,1035928528602734689),(87,100616522227758),(88,1085468127255666827),(89,8523413676186657964167),(91,129),(97,968389382498607239),(104,916177787583101432530488442964),(105,8117414157133615882380),(109,118761685672083),(111,1117019163707097185),(115,9150666050926625734753),(116,4543799551110257259754182165364768),(124,296761785104262134830914751935056557793395),(138,25993897478173524536410118),(141,100615582834826),(142,118207768879242),(148,12618090910408166268998),(149,9187460451637516640371),(151,8265123232005697019962),(152,50029926785038),(153,139103321718941),(157,1085473625619161248),(158,1085468127255675049),(162,113811735674913),(167,136905372827849),(174,1824007880823758854),(175,123158188490785),(176,8523413693780991590577),(180,34759827421229969580310534),(185,102266662412460),(186,4462605538603907146411177665495180),(189,114852565094406978030247963),(190,132506721984687),(191,11142914320168420425742),(192,14631010331),(193,1099002567986659442),(197,9298140911124588765262),(200,869290946961055897),(205,562985691509030944),(206,157232310468630),(207,157232310468622),(208,157232310435854),(209,157231907782670),(221,9150598456798027382800),(222,105563586494497),(224,2398342468350481932302),(225,11544101013),(226,563003285641371677),(227,4722803380417313579025),(228,981890282352754721),(237,1085491219147202705),(241,9187564044323611082927),(242,554655172533130406168439644296),(244,222104838832168),(251,31131758528153741401669642),(255,111829918476942290041921591),(257,10847144907794660253719),(261,1121523315976364201),(262,824254950284402785),(265,56523960581052954961854497),(266,8523413684433464967302),(267,74962256293718162583183475),(271,563009333223759931),(273,1121528813870080169),(275,105563586428961),(278,1040455770481967273),(281,128103306305670),(283,123709487816849),(284,869288196302815278),(293,8486434621845811880075),(298,7464233779847732961745848897241160),(300,136353803935833),(306,136905372786861),(310,8892172917275381571719),(315,34758794277445106273533967),(317,26391433527334),(327,103372345069028722682322966),(333,1040453024588947663),(335,1139516820207960209),(343,33851841631294956146851856),(345,97318390079534),(356,1013423727491358865),(358,136905372278929),(360,139103322103968),(363,160950038792278780000107315206),(365,11585073224685896048666),(366,58337054090517623562469515),(371,8523364149785433104498),(376,100617327632498),(377,1139537714419048655),(378,819754100241612915),(379,6863013045421294633075),(383,563016481593196636),(385,100949475365906288218857486),(390,136902151119023),(402,43433863675930),(405,63145347823026137458639241922992365619),(406,1008919579114192929),(407,8043356940669060571186),(418,75264192533143952200892568),(423,6491138615640113003696900110884896),(424,292766415063351318),(428,11585118278275161350194),(441,34759975013195857113907229),(449,37478951172067865624117276),(453,8855301948774091194416),(456,846820508149126327687409426454),(457,123709487841433),(459,8486470650642897944723),(461,139100905865373),(462,9335151509361906786461),(466,10470228001),(467,7708107969703015840642138135601212),(468,175926223011872),(469,1441187618913386528),(470,175926222913568),(471,75263934098569739556233356),(472,9150666047630171045977),(473,981868287690989591),(476,36271058496239748084465688),(482,225331384385924658206408327174),(483,8276050093369543095791263295307786),(487,465559452868724166879266406796480377004057),(488,30830707804499984368852998),(489,827042477460455760500823244872),(490,837765747488931879),(493,15101263905),(495,6490688005465813075732292387954694),(497,118209782186017),(498,4612095881731566206998),(499,1040455773166362759),(501,10552375365460568571926),(511,65894058065304357844549654),(512,123708950970510),(514,9187491979034602627275),(516,5050894457754516731096352951566487),(517,1080969473349263407),(518,3408064),(520,27506272503543844001349638),(522,2878034390303264292870),(528,9335174030109896728768),(535,15200626076826045120544),(536,9150593984536695742522),(541,1080969475833340048),(543,13892771975),(547,104584702257691367991533587),(548,1504246261309063238),(549,1504246261309063182),(550,1504246261309030414),(551,1504245711217672206),(567,106390084357094681826557981),(570,4362567712),(572,121509928083591),(575,225331384349031170059056332806),(580,1859771),(581,4464630033127280336925),(583,1035933474257379361),(585,118211795902578),(587,117112149532786),(588,120410953375858),(590,118211661160562),(591,981902380739747955),(593,963886882650996851),(594,981901281160478835),(595,981902380672106611),(596,436899195593687069),(598,7785363769252576936051),(600,932347389729431687),(602,28110329535413350150782982),(606,1103501769634365555),(608,9187559539076595622088),(609,1135026965348057115),(610,66498041368780108440174737),(611,8855274878243026100282),(612,465519862336850895076083253388),(613,9150593986187239162008),(618,12618036865563303231567),(619,1540279456911474710),(620,846825948315481241548315213846),(621,1540278906820018198),(624,126458401448087),(643,1121528812594921645),(644,1558357077675171922),(646,118211795427475),(651,119311441690777),(654,123709622419609),(656,932350687727288353),(659,463901001343385614),(661,1080969468047646752),(664,1558296054712647754),(665,1544785255830536218),(666,1558296054712582170),(667,1558295504352788506),(669,121510196109427),(670,8486488680436113793171),(682,1837521980522823709),(684,14315218390085811142728),(686,869290946961080477),(689,623997044287575774020696080499),(693,121510733349021),(694,1697298636805591089158),(695,9335174021313803460781),(696,123709890822301),(697,927847086824210465),(700,139103053611165),(701,9297667955645594591264),(702,1008926176184057889),(703,1135030266232520860),(704,123709823656093),(705,9187514500331408580808),(706,563013731606028348),(707,65894057930196371574030368),(708,10469515297),(709,856757874586225719177231654945),(710,856689267197407851383156326406),(711,93700606493217123155705906),(712,10551929466763308433433),(713,4462672394016633341968360865579150),(714,136905372278830),(717,136905372827865),(718,2596403474235315427534650514522118),(719,9664208929),(720,1585320401323098144),(721,1585320401323032608),(722,7600743167640612773912),(723,11843219566322291957792),(725,1080983769819512859),(732,27381350499),(734,111834013960417611940257874),(735,1532018),(739,1612416770911297606),(740,108203104070562660382826534),(741,121510666297542),(744,309519770017737200168606105614),(747,70126220951342823417364654),(748,1441290432110084144),(752,1116976278525190177),(753,413),(755,309521584070576447957808676896),(763,8523413693780991533227),(765,7505115550092362133623752429551632),(766,74962293196215708481609896),(767,103367400792108542871592982),(769,563013732679770189),(770,37783396483989687744757812),(772,4575283473772280610860),(783,27506161805062804009533455),(784,4908897787115657044928363512463382),(785,1657386792527724592),(786,111228776039627134098743344),(788,9150666051479267565703),(793,138554640146601),(796,1117024664487215270),(801,1121519463860207649),(802,10589007594799673638941),(803,12885696545),(804,1134986279256711183),(805,1121502422705201312),(813,554663030920027894568438202400),(814,927847086555775009),(815,9335174030110903435433),(816,136905641074802),(817,8486322025807343861928),(821,1135043461982355571),(822,981886983817371675),(823,1135041810433212531),(824,138555110105300),(827,1693419988130267224),(828,206716307144808),(829,206716307144792),(830,206716307046488),(831,8264929570074625835041),(836,12322934004626561294353),(839,1794162),(840,79724190720046),(842,138553096355955),(844,13893156879),(847,1711436585663037532),(848,1711436585663037500),(849,113813010899083),(850,1711436585126035516),(852,7969808679346279465096),(855,1121528813870022824),(857,7600743172038122463310),(858,424),(859,1035933477075992609),(860,1441214007528095791),(861,7600896313664087523350),(862,508960090113040416),(863,43433863675926),(864,12987052816778656350240),(865,8892393559568301957152),(866,428),(867,4169432579004432769056),(868,4464621025927824416800),(869,213856219643910),(870,105562780868657),(871,216055242899462),(872,118761685901447),(873,218254266155014),(874,213308745809960),(875,34456525915544702910005266),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,4169432579004432777248),(881,96722330575308749361905696),(882,3547451),(883,11677589519),(884,8486470663288824971407),(885,13651725588179337232434),(887,139103322218524),(888,15033958433),(891,8043748803866770071667),(893,3449113),(894,3514649),(895,3547417),(896,19646963250823611354791942),(897,136904298733725),(898,869290946088640665),(899,3383583),(902,123155504037921),(903,4611951758295341178894),(904,119859250954267),(905,4132561606655254822952),(906,56826413423925238221193362),(907,432),(908,1747449987975569480),(909,459421591307386920),(910,123709487841437),(911,3186983),(912,8121024600),(913,3186987),(916,3383599),(917,1288072926284922897),(919,3547439),(920,9335174029561080512725),(921,3186995),(922,945838393240854617),(923,34456525915544701768908806),(924,8486484176278274039822),(925,3383607),(927,981902925864427635),(928,3394610782210772647958),(930,3547447),(931,3383611),(932,8892344074404670046384),(935,14020088509751603503133),(936,8892371094903123992752),(937,8892339555959286399009),(941,1094501717876883671),(943,3547457),(944,3187015),(945,3099395317538511470598),(946,218258695880776),(947,1094492920844050579),(948,220457719136328),(949,222656742391880),(950,224306009833544),(951,3318091),(952,8929061901823173116039),(954,3318099),(955,1932092624492707862),(956,1288077325875019802),(957,1288112512663248928),(958,16175136989),(959,3481935),(960,3514703),(963,819740904289173527),(964,68010231737543660301041803),(965,3383639),(966,9187573049875075080398),(967,284755528881373903497283764246),(968,3514711),(970,9187514496482983665868),(971,3383643),(972,3394610782210772647950),(973,3514715),(974,83572547919905),(976,37480131907821365445066780),(978,7896138818633998917771),(980,106113409425553),(982,846820507706404471567714803734),(983,53332488618016),(984,563003285842886688),(986,48384350666807),(989,4888632711090554974888707707117711),(990,3449191),(991,11585073225236054728730),(992,33853797224871843798065196),(994,136904298946720),(995,563003285842821152),(997,1824024375511933004),(999,1288055334098878481),(1000,13893189703),(1001,3383667),(1002,3416435),(1003,3449203),(1005,37481017459623294560436276),(1006,569518312461471699435135221875),(1007,3357699279667998572614),(1009,8892366589103399370886),(1010,132504104444049),(1011,9298276038363789746376),(1013,75264524642109967430238414),(1014,9298276038363789754568),(1015,968374537145081902),(1017,927827295346475041),(1018,8486326530506415587471),(1021,846825949201222249091968204888),(1022,9150670554527394300072),(1023,68727262249052),(1024,420),(1025,1013431426086076558),(1026,4243215057748501389391),(1027,8597218666330316988586),(1030,12322888959833724805134),(1031,927841588460568591),(1037,1085491218207735953),(1041,8597025012095827361942),(1045,76171182054764001603829825),(1049,136904298438801),(1055,10551893424772149936153),(1056,136355549855849),(1068,85772108693537),(1069,4612231017210795745367),(1070,1135012669683630113),(1071,12322934001327489499206),(1073,9187564043226314096814),(1074,9298244507668504617179),(1075,118211393167499),(1079,117659959230487),(1082,856730677555863171585989828686),(1089,75264487744117670493724786),(1095,1558295504352829451),(1105,123705863839768),(1114,10200997911),(1117,1040451924875927757),(1118,8302016736099458162803),(1119,827030392408698227366784401425),(1121,10551947470167238508569),(1122,74961702832842558533795992),(1129,174245343383684304297806255406904695209990),(1135,123315156404074242401107993),(1140,1396199455086567479),(1147,708177872841491408119566884896),(1150,132506252083360),(1151,76171514199764863649734771),(1153,1360149213027319825),(1154,2629919),(1155,15032918049),(1156,113648177709826071799431264),(1157,13892935819),(1158,12618117929805699014681),(1159,35738154827808),(1160,2398346971400554889233),(1161,8855419053355559501905),(1162,1288079525166710806),(1163,708176663915671775896394014742),(1164,123709823656089),(1165,292760366205812750),(1166,3449209),(1167,3088705),(1168,2398346971950310670350),(1169,1008908577555570715),(1170,5111781296717240300404234865836184),(1171,6774550139004043850762386988482574),(1172,1117012566838542363),(1173,1585320401054597152),(1174,1585320401054597185),(1175,1040432131384664214),(1176,1035947773545725979),(1177,2892063),(1178,139104395731117),(1179,106114617417881),(1180,8121122904),(1181,708169410360348741612343779360),(1182,12765849511132521971771),(1183,53332220182560),(1184,1013431426891325585),(1185,3481959),(1186,9150666051479267770566),(1187,113812742267015),(1188,111610229284998),(1189,29319734988387194905903110),(1190,954876934080757899),(1191,3547423),(1192,11142297321521979711530),(1193,1441214007527989280),(1194,6936745975222539288715),(1195,2147663886),(1196,10552519497145680920598),(1197,8855301932278463569979),(1198,13892698183),(1199,11806898097458479595610),(1200,1288079525166710798),(1201,123158188458017),(1202,123154966519841),(1203,21270102361641543429781811768439668768),(1204,8043712770668483002454),(1205,1085463728604979342),(1206,118761685377159),(1207,1288082823433101326),(1208,2629947),(1209,9150404784419448447030),(1210,725165861937872960),(1211,247718872374001686),(1212,1044962122311065775),(1213,1918668573440794230794),(1214,292766964282212369),(1215,8523238035801190350995),(1216,106114751783065),(1217,842267148361449518),(1218,1693419988063027285),(1219,3514721),(1220,2892097),(1221,12885295136),(1222,9298280537014675341427),(1223,53332488683552),(1224,102814874558598),(1225,29319845736440270149992480),(1226,8892262988718240293006),(1227,123709555220625),(1228,4612208486017445404701),(1229,64470154253512016769039354541503676433),(1230,127008023109834),(1231,139103321718937),(1232,139103322218696),(1233,12953419929),(1234,869291496649851040),(1235,869298093920854161),(1236,3099404326940615180298),(1237,3481903),(1238,3691397142),(1239,37783396492985339442855968),(1240,2629943),(1241,47832447205401),(1242,3449175),(1243,3210102802481504583694),(1244,3247018808627060539418),(1245,37783396492986990186405910),(1246,2547999),(1247,9298086840439994327101),(1248,463901001410535438),(1249,12886179873),(1250,12765849529276074516567),(1251,1139516820342284448),(1252,1040432131183337622),(1253,9150593984536427307062),(1254,3416445),(1255,3514655),(1256,3579064711049474424854),(1257,106115557187752),(1258,29319845722916825407553568),(1259,86447346507247450219020379),(1260,1013416031178588305),(1261,842273747645841542),(1262,34155733468823776454246414),(1263,3416411),(1264,103915594293263),(1265,127008023109774),(1266,123708749914265),(1267,1117015865776078881),(1268,1085473624679514269),(1269,1139543209829310624),(1270,1441257442465153056),(1271,1837521980254421017),(1272,1013423729370775712),(1273,35737282281489),(1274,1040432130981970062),(1275,4464634531228745654297),(1276,1135012671697158205),(1277,8486340029205837258813),(1278,864793938631483456),(1279,138548934615101),(1280,123155772473377),(1281,13208413754460270542886),(1282,76473745654651475627057297),(1283,1008926173768187931),(1284,842269899086766219),(1285,1121523314097250473),(1286,12323505958480165519374),(1287,972895731307700371),(1288,9150670554528602513606),(1289,29319845736440270149648410),(1290,1139547061341700301),(1291,1139543209829310621),(1292,1135030266030686301),(1293,8892371093803075444872),(1294,1013430327178428573),(1295,136351657074840),(1296,1441187618040840209),(1297,76171477306276163790143656),(1298,8486484158686758821927),(1299,3039543),(1300,1135011022429847708),(1301,8043712773423704948871),(1302,4612231017761222754364),(1303,9187514500331140137160),(1304,1288072928499548177),(1305,4685689757393953241241532473016346),(1306,4612095881731566206990),(1307,74960522106096258303393944),(1308,1288072925815160849),(1309,8043753311868605218931),(1310,1693419988130209817),(1311,32989308600346),(1312,13651153631026661179442),(1313,837765749099577482),(1314,8855473083357954695207),(1315,5608458752491461664792),(1316,968387732693991562),(1317,103915594293390),(1318,837748700830187535),(1319,96768432914478),(1320,562985691509047338),(1321,16175136817),(1322,927844335696650318),(1323,1842002485707882502),(1324,106114751733806),(1325,12765709902292852490266),(1326,1080943079768596527),(1327,1139547610023682263),(1328,569508639874179046496250486899),(1329,8486470663288824971398),(1330,1013428127551529110),(1331,1117015860943790113),(1332,1116998271174115361),(1333,118211594215559),(1334,9150598488137263218840),(1335,9187343340451931586704),(1336,127008090284239),(1337,1117025214578606280),(1338,50583642456090),(1339,123709622509772),(1340,1139534415279685789),(1341,136904298930380),(1342,121510196502728),(1343,416),(1344,123709890977992),(1345,13872514559911175839769),(1346,1504246261309030447),(1347,569508639874179046496250413171),(1348,8486326530506415587462),(1349,106115020226720),(1350,1794106),(1351,9298276019114752237646),(1352,123155772538913),(1353,932353984919879819),(1354,136905573990569),(1355,4464634536726975152160),(1356,7932924208295196278922),(1357,7896044216647773003834),(1358,1288077324331466777),(1359,247725469443735566),(1360,16174678121),(1361,123709823656081),(1362,68727597850712),(1363,32438948806682),(1364,1288061931168702486),(1365,563003285842837578),(1366,27506161805062804009533446),(1367,1292566082363932698),(1368,1121520016703504534),(1369,2147696662),(1370,1441220604597633053),(1371,138554371711148),(1372,8523377665534265466995),(1373,123708011454488),(1374,86447051521488347440873486),(1375,136905372786864),(1376,113650834045416353091297312),(1377,138554640236765),(1378,972895729294139506),(1379,9187519000082476769395),(1380,1441187618846318624),(1381,9298280537015010918515),(1382,1504253408134668358),(1383,1040449725517127830),(1384,123709555384477),(1385,8486466127797655748697),(1386,113813010735243),(1387,13892804747),(1388,63779392733266),(1389,391843407506702362),(1390,13577312604388730871887),(1391,1085494518957400233),(1392,12987052816778052313120),(1393,846849518089030855946956030024),(1394,32989308665882),(1395,4612122915974116933661),(1396,563003285641101341),(1397,27506272499037494252404765),(1398,1837521980254511180),(1399,13577312602188029493265),(1400,9297807598024261525520),(1401,10552519497145680920590),(1402,118761685926023),(1403,13893189767),(1404,9335169526511208865992),(1405,175926223011865),(1406,8486475169637500305608),(1407,1035945575932575944),(1408,74962256293718162583183510),(1409,563016481593065532),(1410,136904298954967),(1411,1040451375120113868),(1412,130307229155533),(1413,777520040665260331767813251119),(1414,409871001766641678),(1415,113812742217867),(1416,1121530463808970968),(1417,1558296054712582203),(1418,981868291314892833),(1419,66524815949856),(1420,170430141227058),(1421,9187564043773855203488),(1422,238048629882912),(1423,1288072926284955665),(1424,544988887132012576),(1425,544988887400448032),(1426,9335174030109896605774),(1427,119860660633798),(1428,4612194960923368480800),(1429,224855966539786),(1430,15090724729618744590346),(1431,1842040971433844776),(1432,3579082731498989117472),(1433,26297235985448724523532298),(1434,869287097596584081),(1435,436899196801646618),(1436,459421589025406982),(1437,123709823361169),(1438,123708816728209),(1439,113811131826347),(1440,4243016879569929191446),(1441,1117005966950203407),(1442,8892393559566422908960),(1443,4612095881731566329888),(1444,247725469443760142),(1445,972895730905047175),(1446,508942496047685664),(1447,940872213068901044927098134600),(1448,517946946456313882),(1449,10552519497144875737120),(1450,66528037625944),(1451,1441214007528095776),(1452,708171223601909577270332014624),(1453,1288077326143430681),(1454,16711688364),(1455,7140032177226632345236223594078240),(1456,14020088505352482938909),(1457,8486466158039527440518),(1458,1581110),(1459,76473745654661373983580336),(1460,50031738748950),(1461,12986944727088460570656),(1462,517964540790104090),(1463,86446239810705904330080278),(1464,569518312498392242719450267763),(1465,289712425718690018831466881034),(1466,4132561611054912176172),(1467,517946396431958042),(1468,8523413693231168536715),(1469,123709756276893),(1470,409860005374984217),(1471,56220806644819972243849238),(1472,30830486416546749686562822),(1473,75264524642109967228846280),(1474,309519165554836406650746077233),(1475,1558314196654506013),(1476,544757697290793403921059741836),(1477,463919145969901590),(1478,14462706768234112671750),(1479,12987052816778924843040),(1480,2072666),(1481,1666456668710273139),(1482,48384350666774),(1483,132506721984657),(1484,1745010702),(1485,138554640228553),(1486,130305953980587),(1487,9187514500331408662735),(1488,8855486620552029077654),(1489,27112816739),(1490,1288061931168702478),(1491,1139547610023469201),(1492,132504104607790),(1493,4612122917624860860448),(1494,4464634536726975143968),(1495,127008761258150),(1496,981904029939548275),(1497,63779392602162),(1498,6510092348),(1499,968358042658750598),(1500,6899906537418346700947),(1501,23575750664013640577925126),(1502,225331384385924658206475477010),(1503,117657945956491),(1504,15100805213),(1505,3579064711049474424846),(1506,175926222913565),(1507,118761684885527),(1508,13651113095329265180691),(1509,8560329705972183711912),(1510,1540294300318351379),(1511,74961296707196870690463759),(1512,136903762043084),(1513,1121523315976560841),(1514,1040450275608289415),(1515,62126769307665),(1516,9298280541962477576307),(1517,12684984488),(1518,1441220604597854240),(1519,50031738748942),(1520,3320756248072293531654),(1521,28110587807869520008265734),(1522,842273746773524627),(1523,1612416766616059942),(1524,16711606444),(1525,1013428676837245085),(1526,1121520016703463627),(1527,8523382168583599734931),(1528,1085497268139040913),(1529,1540297598853333017),(1530,1044962122311327951),(1531,1035947225669820618),(1533,25390246441294180282368039),(1534,932325396946477190),(1535,113809252556943),(1536,1044962119693811886),(1537,238050106335270),(1538,1013430876128936089),(1539,157785757507622),(1540,932341341542989970),(1541,14020088512500852293692),(1542,932347939015188526),(1543,1842034374364004401),(1544,1288077325875019790),(1545,121510599155912),(1546,127006881923177),(1548,1013415479811899425),(1549,1135044011469996236),(1550,12765664863547799822362),(1551,10551947485560669921312),(1552,1288077326546059289),(1553,138554640236747),(1554,864774701003046945),(1555,1040455772025577647),(1556,9187564043226314367183),(1558,1040455772629557383),(1562,1040449725315375251),(1563,1932092074401251350),(1564,1288055334098911249),(1565,100067437764751),(1566,130306021105862),(1568,12618090910408166268950),(1569,968382784086392978),(1570,4243142982560062373914),(1571,119861331747017),(1572,139104932864160),(1573,15827824379233628250182),(1575,1085495068377948360),(1576,139104932995265),(1577,1121523865262686420),(1578,139103322202328),(1579,12765664862997775466522),(1580,1044962122311065646),(1581,111611974123661),(1583,1085466478055350440),(1584,132503030800430),(1585,1013428126947156118),(1586,1292583126337929242),(1588,118211392684167),(1589,103916399558813),(1590,224854087524358),(1591,11806479223652350337056),(1592,1747432393037717551),(1593,222657211752454),(1594,123709555277981),(1596,1819489987075645487),(1598,932356186829086859),(1599,981904030141407378),(1600,8486322025257252274310),(1601,2878034390303264333830),(1602,842268247806033966),(1603,512567325562958454493633200154),(1604,106115557032093),(1605,869293696008650897),(1606,123705595469969),(1608,28723388481),(1609,1049465169229701254),(1610,981897980947316763),(1612,544755278406032920444406988938),(1613,1288079523354746894),(1614,1040448076048335047),(1615,12765583798204147130397),(1616,10403111055),(1618,118211392708743),(1619,1288082823701569558),(1620,10551929466764516515865),(1621,113811198722191),(1622,972895730300936330),(1623,132503232192558),(1624,139104395591853),(1625,98416425255046),(1626,130304208887976),(1628,1135009371148263485),(1629,124808999886995),(1630,120408201593003),(1631,1040455773166624934),(1632,69823804979453883109982342),(1633,12987016787981905813536),(1634,3357676757270472687630),(1636,1396179110363324454),(1637,977399330801049742),(1638,1612415117415727142),(1639,128107534688406),(1640,118207567044679),(1641,127008760782983),(1642,1751950284638208006),(1644,1288072927291588630),(1645,15101239507),(1646,96718677547955175890878481),(1647,113812943519879),(1648,1135039611141693582),(1649,1121528813870399654),(1650,104580127014836859749089308),(1652,1288079524898250777),(1654,121510666264714),(1655,1859699),(1656,1049465171377447046),(1657,1035947225669755014),(1658,113259361722383),(1659,15100780697),(1662,1540279456911474743),(1663,123158188392481),(1664,12987070831177367224352),(1665,1080966175620202523),(1666,1089987120515678387),(1667,12987016787981905428497),(1668,927847080649941007),(1669,164378196393990),(1670,139103321661585),(1671,76171477306276164662591656),(1672,85770296336475),(1673,12987016787981637378080),(1674,136352328212647),(1675,8523413693231168536710),(1676,11745444009),(1677,995415378779332754),(1678,139104395583661),(1679,16711516313),(1680,1080987069696835665),(1681,1040445325121503367),(1682,102815948431406),(1683,136901479989416),(1684,12215058455),(1685,9150566928848098377817),(1687,127558852501670),(1689,8264979100320718872634),(1690,123708816752797),(1691,11142914363599129722894),(1692,15201202550773226414112),(1693,9187519004480523329683),(1694,9187577554024525258919),(1695,1837530776011939919),(1696,869298094256513184),(1697,981870486713802769),(1698,123709823836364),(1700,98967926169768),(1701,12081045675),(1702,56826413423925238221193367),(1704,842269348727054478),(1705,58337570675922776699854991),(1706,103916399616169),(1708,563003285104230429),(1709,9298172442926029996188),(1710,123705796304985),(1711,7969961829223346929810),(1713,1040455770549117063),(1714,72844680538322124993282214),(1717,837766299459616934),(1718,12483682473),(1720,1121528813870096557),(1721,139103322177736),(1722,138548934844507),(1723,9150666052578712027296),(1724,16108036313),(1725,1121523315976298665),(1726,65894353330339971014918343),(1727,103371201177185291808202822),(1729,69521389070624137571532934),(1730,9150422813659485626426),(1731,118761685573767),(1732,6863013053119621095596),(1736,7932924208295196156042),(1737,972895731106373770),(1738,8597218685024632193230),(1739,123159664853081),(1740,96768768655499),(1741,132504104575136),(1742,1751941487941246982),(1745,128104447197230),(1746,981898531911614602),(1747,981898531710288010),(1748,136905372336297),(1749,8855364996965891448886),(1750,123709488201888),(1751,96218407903247),(1752,128106460790951),(1753,1085494515534741673),(1754,4722911471756710117408),(1755,1067455378080784550),(1756,139101912785034),(1757,4362469408),(1758,8486470661086043488339),(1760,93469629595694),(1761,569518312424582741825109966982),(1762,139103321694361),(1763,9150666051479267508390),(1764,123709756735691),(1765,1504245711217672239),(1766,14020088509750865256508),(1768,97315369525280),(1769,1121520015696437393),(1770,119854485659731),(1771,3506368),(1774,66498004475290311619412001),(1775,9298122849998177460310),(1776,6937153602761000305435512970862614),(1777,1035951072483262497),(1778,981870491076845706),(1779,7600851288121161212048),(1780,1085469776590266534),(1781,7637744776267170939016),(1783,123153423212631),(1784,9298167937122211668057),(1785,74962256293718160435437736),(1786,842273747646120104),(1790,127005875298350),(1791,100616656707630),(1792,113810661818503),(1793,1841985993033531402),(1794,1085463728873414798),(1795,6899906541816393212058),(1796,8301967184405774606478),(1797,1013423728565035150),(1798,279803768429039432424491483185),(1799,103367622207080622914215958),(1800,106113677860960),(1801,1135039612819464334),(1802,1040437628540108969),(1803,8080516174183870578843),(1804,1396179110363324438),(1807,8486430115490425069607),(1808,10470162465),(1811,76473745654671269990727856),(1812,102262299353139),(1813,8486186851289478258711),(1814,15032655901),(1815,16443080872),(1817,8523413693780991590574),(1818,85768417288283),(1819,1013430876934512797),(1820,132504909906093),(1822,15975853263563576836110),(1823,963872585039691799),(1824,869290946961080462),(1825,981884784526180375),(1826,11678121999),(1827,66497856833785376934101137),(1828,170430141227046),(1829,12482994203),(1830,576522879072854048),(1832,1008919572671488015),(1833,126456051392551),(1834,11142869348493644128270),(1835,1441290432109043760),(1836,539804123671144487382124445728),(1837,1035911484024561697),(1838,869298093920878737),(1839,113259563843727),(1840,106394770266998493036683296),(1842,1067448230181216398),(1843,93469830922286),(1844,138546586230899),(1845,1288047087291842567),(1846,98967926202513),(1847,1837537373954220104),(1848,74962256293718159898493070),(1849,65894058092349051057471520),(1850,8043428983966091583535),(1851,932341891634380939),(1852,8523413693231168536719),(1854,120410415939723),(1855,120410415964299),(1856,213858971246598),(1857,1080977167783157775),(1858,792729753094307879),(1859,10201341985),(1860,213858702778378),(1861,64987511238522682488291475),(1862,12013895848),(1863,932353984181616687),(1864,1008912431550955553),(1865,8855365002463449587776),(1866,1819479541178261514),(1867,162181455118376),(1868,136905372541104),(1869,136905372328105),(1870,1010265462251925877840346210336),(1871,132505983983792),(1872,1396146124410445865),(1873,2176950012070290743302),(1875,136904298913952),(1876,2176963526717933445159),(1877,7121217923957241544737),(1880,136904298463389),(1881,1000367381845531651190460612648),(1882,222654258888719),(1883,2029376059480614297610),(1884,1842015682263474191),(1885,2072634),(1886,102265051111451),(1887,127008761110697),(1888,7600923335263932358715),(1889,123709756252305),(1890,10551947481162623344672),(1891,124528251295933721028591641),(1892,123709823328401),(1894,136904298438689),(1895,9298276025712023183453),(1896,1288129554824822810),(1897,1932144301538803726),(1898,3099417838839008919579),(1899,14630215707),(1900,932341891634348167),(1901,96768164479022),(1902,12214525975),(1903,792727003308638254),(1904,981890281547448353),(1905,96768433111086),(1906,66497856824778177679360139),(1907,981886985562406939),(1908,13824811023),(1909,27203745788116975902408719),(1910,1121528812594897041),(1911,932341341542989959),(1912,2140020494574620327942),(1914,708163969235181989925675720736),(1915,1441257438237392928),(1916,106114953125934),(1917,86444911419900391755874318),(1918,1080949679992610849),(1920,230281330858954635311359008774),(1921,83568722632727),(1922,1040432130646196270),(1923,1932087675817869326),(1924,1080969473349779489),(1925,1499200),(1927,1080943082922696719),(1928,3431445719713805582342),(1929,299610809242086470554723893254),(1930,12765664862997775466555),(1931,1288079523153321998),(1932,12766061192959392145467),(1933,1080983767806246939),(1934,1288147151373213722),(1935,138542827675707),(1936,9298194926832661831741),(1937,9150634525732052992160),(1940,2072690),(1944,19647221518752543628550150),(1945,14361747479),(1946,981902378725490711),(1948,10469728283),(1949,1139547611097522381),(1953,37782510950181813489213480),(1954,15100805209),(1956,66498483964537087903039633),(1960,131945757810735),(1961,13872496536165609562177),(1963,131955220553809),(1965,111829881506892948957519927),(1967,138553095626845),(1973,106111194562672),(1976,9664471073),(1979,869298093987930257),(1981,86447494243346117275418638),(1982,927843781712404495),(1988,10469777441),(1990,869297544030847121),(2009,10201260055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39625fcc0b71d39 0x2dc32d4c17816e 0x1d9e3b388f08cb7 0x1912312c0b70c49) (w 0x2dc4f64645816e 0x1d6e3ad88f093db 0x3932615c0b71ba1 0x2dc0334c2f816e)) (q (w 0xcbe05b832e80cf 0x1fea46fc0b711bd 0x18d43b847fb8c6a 0xe9e05b83a68ee3) (w 0x234a1efc0b707bd 0x18d468248d3816e 0x71e05b81c69863 0x18823c6c78d11e1))) (q (q (w 0x259a310c0b70c6a 0x2dc4cd4635816e 0x259e05b8db491e3 0x2dfa2cec0b70b39) (w 0x250476440b7816e 0x256e4ad888c9283 0x19e24cdccdb0949 0x1647724b7f8c9e)) (q (w 0x232c27a88d49867 0x36646498630987f 0x3136002801f057e 0x24e25b8cb7115f9) (w 0x236c2d48c5d89da 0x23d432782ff0a92 0x319e34988cf0d1a 0x694325851912c5)))) (q (q (q (w 0x236c5b884ed0f62 0x180463388f3145e 0x233c47a8ab706c2 0x18541df83bb0d26) (w 0x23ca325c25f0d1a 0x365c46d84f51a3e 0x230440284ed1612 0x1a4c30a88cf0c96)) (q (w 0x2394458825f0d1a 0x32d4194886e8c97 0x17fc3538a951a3e 0x230412f88cf0d2a) (w 0x15041df84a28d4f 0x97c3458ab70c2a 0x1f7a251c0590012 0x13e42788109177a))) (q (q (w 0x17fc27686a711e6 0x128c4678805090a 0x97c12488c10796 0xf8a353c6c50f22) (w 0x2ddc0d28877031a 0x1aac07d815b16d2 0x233c34a87dd0d5a 0x164004800507c7)) (q (w 0x222c12f8249009e 0x22c4472864b0d4e 0x1a82355cb9d046a 0x3134327889f06e2) (w 0x1aac345861311ea 0x97c12282490c02 0x192c44585e30fe2 0x258c0468e6a8d43))))) (q (q (q (q (w 0xf1c19a86db1076 0xb7c171855310ee 0x227c46d8a51043e 0xeec2128c4d145e) (w 0x1a2c30a861311ea 0x92401d82450a52 0x1b143c089cf04be 0x239432586a71116)) (q (w 0x2e7430082351162 0x1a9c1f186a111e6 0x140048059009e 0x239432582491116) (w 0x2e7412f82351162 0x222c11a8b76809f 0xca46f9421f8d1a 0x3afc1498cb50c4e))) (q (q (w 0x154677820f12f2 0x21da02ac25f048a 0x13c0ad8055043e 0x87e467868d1116) (w 0x33bc4318c6711e5 0xc2c6ee86be878f 0x345c19180fb023e 0xf8e00f88b119de)) (q (w 0x244140872f0e2d 0x2b7c65a83e303e6 0xd8c1218861078e 0x1a5455b861306c2) (w 0x18040028059043e 0x13c677825f046a 0x2a8c012421f9162 0xf8e078818e878f)))) (q (q (q (w 0xf1c44f8a2d13fe 0xa4c327800b014a 0x189c4798cb51ac6 0x175467185dd0bde) (w 0xd944678cef0c02 0x23d43098ab706c2 0x9243468615087a 0x13c10f825f048e)) (q (w 0x1fdc48e8678878f 0x193c1f18d750d3e 0x18c465a88f30bba 0x824108800b157e) (w 0x23d421e83c70506 0xd8455b86150c26 0x924123868d06ca 0x97c30088cf043e))) (q (q (w 0x1d14664421f809e 0x7cc4798a410fb2 0x23d415f8d99157e 0x146447f43c785be) (w 0x290457d88f31076 0x1d2c3a387d70eaa 0xf1c44f837106ae 0x15423e887705be)) (q (w 0x23d402c84a30a82 0x9144458ab70c26 0x87c349868b0492 0x13c5ce825f046a) (w 0x338c1418abe809f 0x16a40a185ae80ab 0x1d7c4e183a8843f 0x32e46ba86a50ff2)))))) (q (q (q (q (q (w 0x2adc1858c33113e 0x3ca46b68cb50612 0x16fc12f8249048a 0x21521abc601009e) (w 0x24f43cb87f116c2 0x36642e6818308fa 0x313415f817d1aea 0x184c300888b06ae)) (q (w 0xc1430a83bf0ce2 0x3ca455b830b1866 0x35b465a83090492 0x13c2df825f048a) (w 0x233c0278f2911ea 0xd6a1abc04f0d1e 0xafc44f837102b6 0x97c3098245046a))) (q (q (w 0x3ca447a85bf1116 0x17643aa8747009e 0xd5c55f8b5d052e 0x16fc794825f0c26) (w 0xa5c2ec435b809e 0x86438b8db70ebe 0x924002835b189a 0x91474d8cb50652)) (q (w 0x3ca430983570b7e 0x1a3c467804f04be 0x2734352404f809e 0x326c44f870906fe) (w 0x286447a8855004a 0x2c1465a83e30426 0x10f455b86011d36 0xd94005809d00f2)))) (q (q (q (w 0x2bdc1f688cf06c2 0x91c22b82850776 0x114c48582490d26 0x13c12f8615086a) (w 0x91411885fc848b 0xa1431882490d26 0x242c123843508ae 0x8c612f804f0c2a)) (q (w 0x213407d89c91df5 0x21ca122cc9b0342 0x13b427a89c90b52 0x136c09489b701f6) (w 0x154434f4357890a 0xd5c42688c91bbe 0x1c2438589cd136a 0x3cd2122c5bf048a))) (q (q (w 0x28621abc0fb1392 0x26d434f84d9043e 0x684384870b139a 0x235c4b4864f06ae) (w 0x32d41f18213048a 0x17dc02a802111e6 0xd8c67782310b82 0xd9434985bf06c2)) (q (w 0x1e404e82850016 0x2bdc12482470786 0x10f4485845308ae 0x180455b8615086a) (w 0x922010c04f04be 0x84109c68d1216 0x184a010c04f04be 0x97c02780210426))))) (q (q (q (q (w 0x34c0bb818c8043 0x5de0ee88b481a7 0x1b143c88cfd10ed 0x13b47948b91090a) (w 0x40c41c42139182 0x20141e7883a843f 0x3ca424284d7043e 0x7c19a88ef113e)) (q (w 0x273c3c8875f0426 0x230427686c50e2e 0x33bc6bc85d51722 0x11c470642139e52) (w 0x8c6308839c843f 0x2184122cc2f11dd 0xda42a186b11b6e 0x36ec23a898f052e))) (q (q (w 0x1a3434184ed11b6 0x146428883a112c6 0x8c40f842478426 0x152c1e088550493) (w 0xcfc19c865b131e 0x1a345c8868b003e 0x21ac1188be884bf 0x12a45be83c11092)) (q (w 0x13b412f882f1136 0x91c341850b0a2a 0x2e4410985190a22 0xce41248d328463) (w 0x21fc1e0898f067e 0x14542768231110e 0x144412386830a16 0x8c63468b910426)))) (q (q (q (w 0x258c386829f16b9 0x144428c8231034a 0x4bc4c742138426 0x1af4440412f910e) (w 0x26b2118c88d110e 0x2340d1424785be 0x6fe0df8ae88493 0x218a12fc3bb0995)) (q (w 0x200214fcabf057e 0x315a1adcc41136a 0x5640cf83c7808a 0x263c1f887190d96) (w 0xd6c084810f1642 0xf3e362879b139e 0x30120c2c1850b65 0x128e01a857100de))) (q (q (w 0x1bc28e8185028d 0x6160ea85b0828f 0x36b2265c1491565 0x154e0eb85810aea) (w 0x23022bac569014d 0x128c05d45819dba 0xd1a055c2c90156 0x27ac0f5831103de)) (q (w 0x6946244347834a 0xd1c628815e8b9b 0x28142fa8bf08bb3 0x17644b285ef8c1a) (w 0xd1c628889f068e 0x262a1a3c3470b9a 0xd1c50b8cb1052e 0x173603f89c0868f))))))) (q (q (q (q (q (q (w 0x39da2ecc2b510c1 0xdbc5a842418482 0x215444f888b02a2 0x24d41a3868b119e) (w 0x198a0a8cf290d1a 0xea211fc1eb047e 0xc4a1a3c679123e 0x33fa101c3150406)) (q (w 0x9dc5cc45f79d22 0x18461d18b0a84ef 0x14ce24285331881 0x120624084b315b1) (w 0x17161fb83c90b89 0x1c643b0848515c5 0x12e625c849e8c27 0x7c230ac64f13ed))) (q (q (w 0x7fc43941918322 0x12ec24f41ff9196 0x189e6778d7a893f 0x3d6c089810b1671) (w 0xad47178b108217 0x197c1a242bb8576 0x197e61788dc8c97 0x227a338cecf11c1)) (q (w 0x1fac5ec4683962e 0x154460e46a19706 0xea44c48b8e8d4f 0x1ab60f98e488d57) (w 0x1b223a5c9890759 0x48c3b8476189ea 0x87e10f87ae8fb3 0x188a3efc1230ded)))) (q (q (q (w 0x1732311c477055a 0xe241da42a5854a 0x1fae0ea8a1c8b9b 0x1fde11389e510b1) (w 0x129a3fccbfd19fd 0x114a426c5bf0d26 0x116a47fc867129a 0x33fa48fc0dd17fe)) (q (w 0x3ec4ab81a50b62 0x1e448f84df003e 0x24d603f8956923f 0x319248fc91f08b5) (w 0x204401f893d82b6 0x24d440f494d9032 0x25963ce8c24926b 0x3ec08f801f126a))) (q (q (w 0x24f649e8914926b 0xc7e02e831f0529 0x37426f8b4b0016 0x24d648f893510c2) (w 0x24d206fc0df11b5 0x137c5a580dd1292 0x2d2c005491f923e 0x21fa49ac0dd09be)) (q (w 0x247a49ec899127a 0x2aca48fc935161e 0x10fc09349358e22 0x46e08d891f01ba) (w 0x5145bd87f908b5 0x694002801f083e 0x18c5498188824f 0x69400287f919fe))))) (q (q (q (q (w 0x62221fc01f1386 0x10fa3fcc05100b6 0x128425f81a50b5a 0x49e0938c7f1a36) (w 0x15e08d8057063d 0x1c244ef8537119d 0x24f218fc9590e22 0x7341b4894d12fa)) (q (w 0x218418f87f9031e 0x103c028805b00ae 0x49c00f847d01f6 0x128425f8d1b177e) (w 0x37448f811b109a 0xc7e79488f480af 0x31f4430889f19ba 0xfc40f87070eaa))) (q (q (w 0xfe63e8861003e 0x73403184cb0311 0x18c01f888a80c7 0x12fc4268057126a) (w 0x3ec68d84a1094e 0x247c08d8bbf024e 0x1e422d403f81ba 0x107c09380fb12ae)) (q (w 0x247c06e811b007e 0x15e61b86c4807f 0x18e46083c308fa 0x18a08dcebf1be5) (w 0xfe01f84e301f6 0x116a031c1b91141 0x4b4011802b0a7e 0x207a093c03f01ba)))) (q (q (q (w 0x37c448041898f9e 0x207c0db88da887f 0x8c0158a2a836f 0x12841df803f025a) (w 0x114a011c0dd024e 0xfe29f802309c6 0x138c51d83bf164d 0xfe01f802309be)) (q (w 0x2a093c09f08b1 0x255a250c4e3128e 0x124c47f44cb8d32 0x128401184e3007e) (w 0x2182011c0dd0046 0x27a44d1403f9902 0x8c27240dd839e 0x98c56a81868047))) (q (q (w 0x73c1da81391346 0x60e2dd81828927 0x124c1cac3951345 0x124e00f8005024a) (w 0xf0407a8395030d 0x16c20d805110ce 0x4b409281cf0926 0x2182028c01f000a)) (q (w 0xb744d1405b8516 0x7c0028125039e 0x7c00281250272 0x2914138890281eb) (w 0x33d45cc412d903e 0x3ec5cc413990c2 0xa420c3c0f50292 0x33d40c342719302)))))) (q (q (q (q (q (w 0x164028827110c2 0x1409280f500a6 0x49419e8b35003e 0x10fa028c01f000a) (w 0x16633c867d0c9e 0x288a07ac2c51c71 0x16c20c3c62f0c1e 0x41418b427183ae)) (q (w 0x5ce54581728523 0x44401b89051551 0x3c0409b42c58356 0x113216ec42b026a) (w 0x15740b94395924e 0x124e5e88a7082e7 0x16a2250c51114e1 0x36bc0d044df85e6))) (q (q (w 0x13963af894f075a 0x67a26ec4dd1af9 0x380a29fc08702b2 0x40455945bb81fa) (w 0x24141d4460f906e 0x30844544699833a 0x28c440e47cf9062 0x6d46dd47f9915e)) (q (w 0x24141d6484d855a 0x194c3e04867833e 0xb4a3e0c67d0cf6 0x26f4608426184c2) (w 0x240e557819c9153 0x2182482cbe309ad 0x1d2c683491f9ad6 0xe8c10f41cb8396)))) (q (q (q (w 0xaac1c1854b043f 0x15143ed43a3854e 0x1ed4460474b8a8e 0x2fba3edc3c307c2) (w 0x1d5477b49278242 0x30bc45949358bc6 0x23c04486ca927b 0xc940238e888113)) (q (w 0xbec63880890502 0xc5c1898b170192 0x30bc43c8a4511f2 0x26ac40086df127a) (w 0x2261d089350d6a 0x3ad41408047033d 0xbec6388c791d12 0x273c2c783170192))) (q (q (w 0x24d458b86df1356 0x291440086b50d8a 0xe8447c887904de 0x26c65d800a811f) (w 0x2b3c58089e3012e 0x255c60880fb1182 0x163e36289cf10f2 0xc4c74482fb0da9)) (q (w 0x163c13a8085062e 0x1b7c14c8a5d053a 0x21e44008935162e 0x23e04783a111f2) (w 0x1040aa80171701 0x255c559805709e6 0x19f22c7c48506b6 0x3ca47af49358bbe))))) (q (q (q (q (w 0x252615a8506928f 0x14dc0208acd0ec5 0x13c45568b0d0a62 0x24aa27cc48509f2) (w 0xddc2f3494d89ee 0x3a2438c43778ab6 0x273c230853f0bcf 0x25a6362893f131e)) (q (w 0x113c36784611719 0x255c3c0810d0896 0x26f40ce46cf8d8a 0x146410b4981862a) (w 0xaf445049bd94e2 0x27de4e4886093d3 0x28fc4e782731749 0x215c44686c50716))) (q (q (w 0x9ce4508efd12b6 0x17a21c5c933171d 0x111449f48578f86 0x128c0a34933972a) (w 0x1b143c08394828f 0x3ce0798c988947 0x1d2a50bc3c313e1 0x19ec2d08d0105fa)) (q (w 0x1c1c1f8891d0f4e 0x26e44e88adb0e16 0x6e450ec1110ef2 0x28ae47c88791142) (w 0x340417e83f70e95 0x1e9c33d867d0b42 0x26043858707123a 0x11ea3a5c19d13a2)))) (q (q (q (w 0x3a243c2853f00f6 0x11ee2a287190eca 0x21823b2c11909cd 0x1274005809f011e) (w 0x19b224ec9e3159e 0x24028466d82f2 0x1e1600f8b2480a3 0x642516c01f146d)) (q (w 0x2a440744191867a 0x6b60d684a881d3 0xffa254c01f1249 0x2ec456743ff869a) (w 0xd4c13e492594e2 0x1cbc0cf83538756 0x375c38b89cf0ebe 0xd5426886409463))) (q (q (w 0x7cc46d827911e2 0x1ee417b8cf70b6e 0x40c5968e811076 0x215448888c1021e) (w 0x25f407d82a10382 0x1f4c394870706e2 0x227c0da8cdd0eaa 0x124447f41c1803e)) (q (w 0x3ec0e083e1159e 0xdc422b807912fa 0xec00488f5113e 0x1a8c43085c1003e) (w 0x207c445841f0d1e 0x89a0e0c6931cfe 0x1ca667f82799832 0x1ca40d080fb14c1)))))))) (q (q (q (q (q (q (q (w 0x1e404f86c5139e 0x39fc347801f0012 0x7063498e7d0382 0x34da351c41f0d45) (w 0x7023e9c079012e 0x2d4443b41c18d16 0x21fc5a8886a91e3 0x2a2c0b9839e91ff)) (q (w 0x18c2488c2bd1cba 0x15a4becd991b62 0x1d7c4f64a378222 0x227c5ee888a947f) (w 0x29463af8a4591ea 0x1c3a530caf11049 0x222c42a82df1c8a 0x6da387c8f510ee))) (q (q (w 0x2dea549ce7d012e 0x2ade5498aaf834a 0x246648c856513c9 0x2a4c55b822710b2) (w 0x1fda113ce7d012e 0x33322b2c5690aca 0x1fde40087bd1ca6 0x4b604b812d0fa5)) (q (w 0x18c41e185dd0fed 0x395414b812d08a6 0x33bc66087170e5e 0x1a8c43081c1000a) (w 0x107c3478e7d00f2 0x4b43f184528fa7 0x1c5c3978e55052e 0x1a8c430841f000a)))) (q (q (q (w 0x7043e98e7d00f2 0x107e76986c4825b 0x21dc032847d136d 0x8541ec83c30e1e) (w 0x1a4c3478cef025a 0x1e435180050d16 0x23041138e7d012e 0x2aca032c1c10fa6)) (q (w 0xc62096c8c11dba 0x37bc4dc41c185c2 0x13cc27787a0842b 0x1dfc3d7892d159a) (w 0x89e2f187a70d6a 0xc544c282e10ec5 0x2d546688a0285c3 0x1b1431b87768d47))) (q (q (w 0x1c3e0828939135a 0x5c1f8842b17c5 0x1de44a6898f0082 0x178c3d381b312de) (w 0x1e4408284d7139e 0x18dc18a47778d8a 0x2744b547d38cf6 0xb046f447e3841e)) (q (w 0x1a2440947f7841e 0x23524a6c89d1142 0x290c430498596d2 0x27965a388ce9373) (w 0x280e4408ca91059 0x202204cc09912d5 0x38fc2ff496b8206 0x2a4e44288811112))))) (q (q (q (q (w 0x17fc1e58bcd1dd5 0x9ce6818272956f 0x6c446e8c8d1079 0x228477e8f090372) (w 0x26c64d883ac95ab 0xfe400785470969 0x4dc09a85a11256 0x1043a186fd130e)) (q (w 0x6cc5a483151302 0x56416e43f98202 0x25bc2d0892b001e 0x273c4c38137033a) (w 0x3e08081b30dfa 0x5642a386371425 0x1ccc365876905d2 0x12dc07586f30dea))) (q (q (w 0x4d41fe8011018a 0x31617e81b3026e 0x151c1fb82e10e6d 0x16844958159002a) (w 0x1c1c3d9819d12de 0xbf406286f90dfe 0x1d0c51e867d062e 0x4041fc800f0fd2)) (q (w 0x27a2007c5050366 0x12e407240158582 0x6ce0dc887e818b 0x2db2170c5490f1d) (w 0x3c1c36242e98a86 0x177439042fd8796 0x33bc18b81f30baa 0x1f84734867a87fb)))) (q (q (q (w 0x40434583fd0e76 0x12d6080898087fb 0x219a25bc7070339 0x35244fa863780f2) (w 0x12d237ac22b052e 0x25c41d444b585be 0x2b842f346fd8f7e 0x1bfe4e789870a7e)) (q (w 0x109c02284831e25 0x2c4c64f85a10b46 0x273c3cd8987033e 0x7cc18944838a96) (w 0x1d341ae8235051a 0x237a146c2df0e86 0x10a43d7435d8db6 0x1b143c0845d0896))) (q (q (w 0x2acc0468cd48e6f 0x273c29f85bb12ae 0x23400145bb8d8a 0x273c29f895716d2) (w 0x2342c640038d8a 0x56c43f458d833e 0x11ec2c647439132 0x1c6223dcab3033e)) (q (w 0x112c00b83f30d96 0x14fc0aa852d0892 0x245404681148893 0x25a2225c53f12c2) (w 0x273c29f8e890ab2 0x119423d45598d8a 0x1e6c4e7845d08c2 0x874157447b8d8a)))))) (q (q (q (q (q (w 0x2c5c189836b06da 0x40435f458d8752 0xaf432189a48e9b 0x224a321c70d034a) (w 0x3c8a3b4c891154a 0x313c60982cb133a 0x16bc47e850f0a22 0x3444581450f8b62)) (q (w 0x7ac13383ae8fd3 0xc2415e839f0952 0xe920f5c2371cba 0x15746b5439f846e) (w 0x322415b82250712 0x21640d2871c844b 0xe7e74388db073e 0xe7a028c0510015))) (q (q (w 0xe7a1d2c1a50726 0xe94716439f8f52 0xebc1cf8854875f 0xe061c08b02873f) (w 0x1a8c1d7c0fb062d 0x46402844a983fa 0xe941cf81b680a3 0x6ce0d98886836f)) (q (w 0xa521cfc1b70de1 0x15021d2c2931a96 0x16b22a0c49b02ca 0x13b4538471d8a26) (w 0x26960db889e92e3 0x167c0db82371385 0x18e03188dc836f 0x24bc1078e6d1b31)))) (q (q (q (w 0x284e15586d493d3 0x8a0c1c6610305 0x2182011ca6507ae 0x17844524661813a) (w 0xf040708f488bc3 0x464076850d09ce 0x466327867681db 0x2182286ce6d10c1)) (q (w 0xe9c33c4a658582 0x26940db839e874f 0xe7e1b88474836f 0x191a4d2c4f50e41) (w 0xb0c7bb46478f52 0x191c74342c383e2 0x29d2323cf891ee2 0x21823d4cab3178e))) (q (q (w 0x2bd40284025804a 0x3a8411d405189ce 0x3a2436c86d50e4e 0x2d4416d804306ea) (w 0x52c086810716ee 0x8ee16f8ca7174a 0x218475084a90e35 0x9344f589c711de)) (q (w 0x19040f888f50ca6 0xcf419b8a411766 0x21540e7805108fa 0x191c44582df0476) (w 0x1d144a7801f10ee 0xd0447987170dca 0x20043de8a7f0faa 0x12466189a88477))))) (q (q (q (q (w 0x13f4216825716ea 0x1a7c55587a90a02 0x193c3d887c70b0a 0x233c34688f51ebe) (w 0x191c028847d0d26 0x1fc43d3834111e6 0x19e2028c23b0bc6 0x140427e8b4f0c0a)) (q (w 0x2ba46ac874f0ab6 0x1fc43f086470c9e 0x23d42ad83810bc6 0x8ec02888550d1a) (w 0x233a028c34111e6 0x434083868b0906 0xddc1468b4111ea 0xafc06e88550296))) (q (q (w 0x23cc00f88770c8e 0x8ee02884ed0682 0x55c367810d17c1 0x24435f896902a6) (w 0x218471988b1064a 0x7c43b86470476 0x10942768cef099e 0x8ee2e080510a2e)) (q (w 0x23bc4de86bd1161 0x263a126ccef0c8e 0x222c34686931ebe 0x13b4323824d0476) (w 0x3d44d1423b80a2 0x23ba126c0510a2e 0x8ec472824d16aa 0x144276834111e6)))) (q (q (q (w 0x263c3478f5e80a3 0x14479480510c8e 0x9360288f288477 0x1ea212bc0510b7d) (w 0x1a3c4678f5f02b6 0x13b412682571116 0x14602886470476 0x1e9c5b48b6b0ab1)) (q (w 0x1564559423b8bc6 0x273c3c085470892 0x119436285011646 0x23bc32388b10d7a) (w 0x16fc5b4888a849b 0x14446081110c8e 0x95e467801f10ee 0x1e3c27a834111e5))) (q (q (w 0x444323868d1ebe 0x233c12b801f10ee 0x2b6a146c0511182 0xa3444582df02b6) (w 0x230432388cf04ae 0x95e00f887700a2 0x21dc08882471115 0x1a4c02888c1003e)) (q (w 0x14612b868f04ae 0x146c3896d1485 0x2acc75c876c84af 0xf04458842512ae) (w 0x4940058ccf00ca 0x222c6af849118a6 0x20ec43b81010d26 0x1e41ea8318851b))))))) (q (q (q (q (q (q (w 0xb6e38b89570e8a 0x191c080828d0012 0x222c16f850309fe 0x95c00f88770d1e) (w 0x20ec28288f30d26 0x13b42cb80511b2e 0x5f41fe8c9284af 0x7c15f868f1b32)) (q (w 0x1af4477417d800a 0x20ec43b864702fa 0x194458825700a2 0x31320bec01f11e6) (w 0x33bc35e88ef053e 0x95c00f86470d1e 0x5f60be80651162 0x222c16f864705b5))) (q (q (w 0x2304082817d0d26 0x7c43b80511076 0x11dc49f41058d1e 0xafc15e88ef103e) (w 0x74c0b9417d8c8e 0x215440f82bd051b 0x191c49f8ae908ee 0x1a2c47a869311de)) (q (w 0x84317429f84ae 0x7c614866306eb 0x1a3c19f82bf19de 0x207c146885486ef) (w 0xddc45881c715d2 0x1a4c47a829f057e 0x14441d86470d16 0x1c82082c10504ae)))) (q (q (q (w 0x1e44b741c79542 0x2d540e388ee851b 0x41447988e502fa 0x95c34783fd04ae) (w 0x14441d810511e6 0x1ed2082c01f10ee 0x71c7b5417d8eee 0x23bc46786470f62)) (q (w 0x207c23b88ef057e 0x152c42a8399134e 0x1ec44c7893f11ea 0x95e08288cf0c8e) (w 0x20ec00f828d10ed 0x32d4331428d80a2 0x78c55f83390c56 0x23cc00f82bf1b52))) (q (q (w 0x1ebc2dd871883c7 0x191c458846511be 0x78c4778503119e 0x95c028883b0a0a) (w 0xcfc10c4105820a 0xa4a0f1c01f1b0e 0x273c14681e3061a 0x23cc0828a710d8a)) (q (w 0x95c2768d970a0a 0x416028883b0b2e 0x1e9c2d088bb128d 0x33bc08081a10e0e) (w 0x13b422c8e3300f2 0x191c53883e10926 0x14441d801f10ee 0x2df444541e3820a))))) (q (q (q (q (w 0x14441d86470d1a 0x95e00f88cf10ee 0x11f453a8ed51555 0x13fc28183af09ce) (w 0x3d7c3d887c709da 0x1c5c3a2825711ea 0x14441d8647119e 0x78c47281fd0882)) (q (w 0x7c43b810510c2 0x13a424d8a4884af 0xeba146c06509ce 0xa3614687170e8a) (w 0x150c57b85410015 0x10640df898f10aa 0x191c14684ed17a2 0x23940fe80511076))) (q (q (w 0x21dc082886103c6 0x6fe12b8065003e 0x6fc0f1c68b11e9 0x5f443b41bf84ae) (w 0x365c00f88c11076 0x5f62cb8051037e 0x7c43b86470e99 0x5f445880511076)) (q (w 0x1d2a0bec10510c2 0x3c1fc815b05be 0x7c43b86470202 0x20ec0be88f30a0a) (w 0x1a6c3d041bf80a2 0x168425983f70856 0x24743d38a3d0cfa 0x3aa438587071206)))) (q (q (q (w 0x27444c08977033a 0x24e212bc1010a0a 0x20ec0be88f30a0a 0x178c37c428d80a2) (w 0x3a0437980eb026a 0x41443086470116 0x4040be88f30a0a 0x14441d801f10ee)) (q (w 0x4416e40eb82a6 0x4dc18b86c10b42 0x1c1c37d86df0f4e 0x3aa008c5050e16) (w 0x23d414686590cae 0x95c0ab80110342 0x23cc0828861037e 0x7c43b810102fa))) (q (q (w 0x1a2c32380511076 0x233c54681bf119e 0x152c4c74011837e 0x23cc2828647119e) (w 0x14441d801102fa 0x3ac57481e281d7 0x5f447985050c8e 0x46028883b0022)) (q (w 0x3322028cdb710c1 0x233c445854717f6 0x193c47a868b0d1a 0x140438b87450ca6) (w 0x170c2db40eb89fa 0x151c1c180d11992 0x1dd43b587b90aaa 0x18fa068c1e90dba)))))) (q (q (q (q (q (w 0x34416c8315178e 0x3ac33c82211e86 0x29fc3ea85e30fc2 0x140427687170e8a) (w 0x2304008889f09fa 0x23ba068c25309ea 0x19e42ee861d0c62 0x332475d40eb852e)) (q (w 0x193c47a87170e8a 0x7f453888e4820b 0x11b422e82af1162 0x87c082821d0c6a) (w 0x1ebc07586750ca6 0x230423a825301a2 0x13d427e889f13da 0x178c3f087550022))) (q (q (w 0x55455940d189da 0x416088831881d7 0x232a09ac2df0631 0x213c44c88d715ce) (w 0x6fe1368860826f 0x78e27d81031309 0x226212bca0b10c1 0x2352136c74316da)) (q (w 0x24cc4ab428d9882 0xb761b889ae853f 0x2182186c2970759 0x26245ab43778c52) (w 0xebe48e867c8703 0x1c2a1eac15b0e95 0x17121d7c5dd075e 0xfde20886db0b72)))) (q (q (q (w 0x1b7c4da87d309ad 0xf3c62543f9923a 0x10ac48243cf9922 0x1e441f880170082) (w 0x2e545598957131e 0xd6c31088cb0d8a 0x10462d088da87fb 0x1e4409483f10c25)) (q (w 0xfc6362898f127e 0x236a236c35b1bc1 0x12417e417d82fa 0x13540b48087033e) (w 0x26d43bf8acd08c2 0x263c49f810f129e 0x2e2c38b88010d6a 0x7cc5bc44778796))) (q (q (w 0x248c465448385b6 0x315c641819e8927 0x1b143cd89cf166e 0x5760ae8ba28953) (w 0x1d02259c72b1021 0xfe414644d7829a 0x33bc08d428d936a 0x4d6088813487f3)) (q (w 0x2bb227fc10f0db5 0xfc42c78b371656 0x8fe15a823e8a0b 0x150645786bd11cd) (w 0x151e46783cf113d 0x24fa0b4c42f02d1 0x11a401e442f88e2 0x21842058a3e807b))))) (q (q (q (q (w 0x307c449440b8e2e 0x16ca2aac8d710fa 0x15c276819305d2 0x1b143c881a50252) (w 0x13b41ad42e9890a 0x14141e38bde8ab7 0x1e6c43988691dce 0x163c24943c78d8a)) (q (w 0x273c1e381110ef2 0x12da1e3c8c10d8a 0x2d5c519875501f6 0x12de42888dd06de) (w 0x21f2033cf5f00cd 0xe2c60f4505943a 0x177c4d2438b8a92 0x163e52887168b0b))) (q (q (w 0x22da20fc41f1181 0x80a2d9ccc3171e 0x301c60842039d2e 0x16ee2fa85708b73) (w 0xe922e2c4ed0e41 0x14d2302c20f125e 0x11d2309c7af0886 0x38d4309462193f2)) (q (w 0x273c3af819f0dc6 0x1034362871713be 0xea2314c71102be 0x2264427875f06de) (w 0x57c3148717110a 0x18ae19288608c53 0x67c07d80790c09 0x18d636289cf1566)))) (q (q (q (w 0x1fdc40c46579c96 0x2b343d0469b88ce 0x1a6c5908b2309fa 0x1a5c6778c270786) (w 0x1b144c38ae10f02 0x1b065ee88d68d37 0x195c44288d50d36 0x1d7c78586350926)) (q (w 0x2343b146578e2e 0x15640e3895709fa 0x22446dd8ae1052e 0x56c0aa8ee716d6) (w 0x14fc4c384930e86 0x156234dc6c5139e 0x2dac448886915c2 0x21da367c6c5130e))) (q (q (w 0x2dac4798ae10ab2 0x156655986c5130e 0x21cc36ec2df0b19 0x156444d888711c2) (w 0x273c30b869b163e 0x1c5c3a2875f0d8a 0x18a40bc865704de 0x152437f887c8ab3)) (q (w 0x67c55986130ce2 0x22fa309c6c5139e 0x3cd4233869b89da 0x94c123858d0f82) (w 0x36ec57082df0752 0x221444c88d510e2 0x170432b85591196 0x273c31481790c2e))))))))) (q (q (q (q (q (q (q (q (w 0x1d7c36289870f02 0x178c3f087170e8a 0x222a2acc6f104de 0x24436289cf12c2) (w 0x1bc42ac862990c2 0x19441b583468caf 0x1f0c3b68c710bd2 0xa7400c86db0d96)) (q (w 0x105c00d8dca868f 0xd54759876f0db2 0xa7414c83470502 0x2dbc1a9815702a6) (w 0x23545708737064a 0x232c2be88851132 0x156443080910cae 0x1e044c3875f0e5e))) (q (q (w 0x1b1438b87d5139e 0x110430b85c1081a 0x54e36788868037 0x23cc570823b10ed) (w 0x3ca211dc6c5130e 0x2f74471401b8036 0x18d430981531136 0x10344ef8e4b1566)) (q (w 0x18a400d87170ebe 0x230200dc8cf0de2 0x343445a4347846e 0x156643d8b43082f) (w 0x20430b86dd10ed 0x218407d80790c0a 0x21ac20b8e728bd3 0x218430285590bd2)))) (q (q (q (w 0x1d5407d80790e8a 0x2da45ef8717064a 0x56c00d84410bc6 0x33dc45a45599116) (w 0x17a65b4862110ee 0x22d44fc897511f9 0x21ac73988ff002a 0x1e443086050bd2)) (q (w 0x2da45ef832501f6 0x185c445815b0ab2 0x5600d85970882 0x1e442a184ed0b15) (w 0x1b142d785b113be 0x6940db88c1081a 0x28ca00ac01b002a 0x3ca4522455981f6))) (q (q (w 0x5600a87170ebe 0x16bc2bb8b9b0ae1 0x6c00a81a51386 0x6c467b8834802b) (w 0x233a00dc8990392 0x397c17b4015802a 0x18a625687348bd3 0x1bf2101c21d0405)) (q (w 0x15641f2465186e2 0x15f22acc15b06e2 0x1e44f146578036 0x4247888c568d9f) (w 0x22c4f188c116da 0x2f7c3cd8079010a 0x1b760ad86c516d2 0x10c2371c0151161))))) (q (q (q (q (w 0x4a42bc84ed0b52 0x18d43c8871102b6 0x32fc1e188c10d8a 0x1bce1078c27175e) (w 0x2c3c03780b501a5 0x2c1c3a8829b08b2 0x10c41e7406f87c2 0x20441cd806f1182)) (q (w 0x221c24589f3108e 0x218456f887f1122 0x1be67786e30de6 0x34e62b840f08ad) (w 0x277c03c89e31182 0x1bc0ad840d17be 0x178c69c406f8dc6 0x278a14dc87f1122))) (q (q (w 0x1e4069448b8f76 0x23042068bdf13be 0x13b414d815b0916 0x1bc17982d10b52) (w 0x1be67786e30de6 0xf1c069c1610ea1 0x176a14dccef0b82 0x1164305862f1876)) (q (w 0x13b443b87db164e 0x33bc458829b09be 0x2302037c01500de 0x1bc34a429b92e2) (w 0x22045ee88b880df 0x1b3c5ef42f3912a 0x137e64384588917 0x2d1c367c55910c1)))) (q (q (q (w 0x222c44f88f50de7 0x1bee0378f288df3 0xf0c479821510ed 0x221c2188d00842b) (w 0x12c4093800a8dff 0x1be637d86f8824f 0x177422984350c59 0xeb433e8517052e)) (q (w 0x3c3af891d105a 0x34040e287b30f56 0x10d45a2400f89da 0x3c4438d4508a6) (w 0x21fc448889310d2 0x474567400f89da 0x103c03c8cc508fa 0x267422c825f0836))) (q (q (w 0x4761f08a71160e 0x1d4403c829710cd 0x230a0e2c15b13c6 0x114c41d8c23075e) (w 0x21ac452811d0a26 0x1d6c276800f038a 0x1bec0378a7107c2 0x1b5a007c6f90dc6)) (q (w 0xeb458c8f530442 0x1d7c3a2891d06fa 0x1eac35581550cb2 0x152450e8bad0f66) (w 0x230444384310dfe 0x13b45a2411d9122 0x114c59385a9086a 0x27e434c41c58b96)))))) (q (q (q (q (q (w 0x1e2c48642218e22 0x88467b882d1d8e 0x44408e81c50786 0x21fc448889310d2) (w 0x230437186fb00de 0x1414471411d8df2 0x2c4c3388a35087e 0x103c4b0870913be)) (q (w 0x56c22c845300f2 0x226a0e2c15b042a 0x21ac45388a50716 0x33dc42141c5838a) (w 0x1c1c0888ec70442 0x856480855510fa 0x85443b811107c9 0x230437d81c5113e))) (q (q (w 0x1b8c007811d0df2 0x49a007c8cf00de 0x15ca037c3e105ce 0x47632e832d19ee) (w 0x49e0d98cf71059 0x47437881db1189 0x6940db8729002a 0x112431a400f801e)) (q (w 0x1ebc4e7878110c2 0x119435e86c5185e 0x22144408887111a 0x6ce31a8860802b) (w 0x7160ad83f90c55 0xfe410acc2f10c1 0xc920e2c1c51166 0x88643088b102b6)))) (q (q (q (w 0x18a212fc3250365 0x2184460811f041e 0x1af461789671a56 0x235446888cb08ca) (w 0x3c00a81c51156 0x1f1c16c83a2802b 0x2c5c0a98475135a 0x221c44684fd08ca)) (q (w 0x8c4440889110d2 0x10c1558eb6838b 0x2f7c5b4836d06d6 0xb7c5728aa71b76) (w 0xb9e0ad887b11f2 0x3b425284bf0099 0x1360e684e71572 0x2ab2076c00f11dd))) (q (q (w 0x182456e86751792 0x139c1e1847d10be 0x3ec46082a709d2 0x1e043e687d5011a) (w 0x13b428084fd1b76 0x2f7c5b487af12ce 0x1af436285e3081a 0xb9c34b80ed08ca)) (q (w 0x1e6c309438b801e 0xe2e0ad838b0d8a 0x219c0e5807b0bcd 0x15e40268815055a) (w 0x13b428080fb1572 0xda476088c11172 0x194436489811062 0xb7c25a86fd0ec2))))) (q (q (q (q (w 0xe2c45988b710da 0x3c00a81c502b6 0xe2e15582d68397 0x4345ef8b17010e) (w 0xb7c37e898106da 0x22b443988e111ba 0x3c0e2815b0396 0xda402641c5802a)) (q (w 0x20642a180fb0397 0x26b423a895f1182 0xab43d784ed1a56 0x1af416f87610ebe) (w 0x21c438b8b1708ca 0x221446a88d11196 0x3c00a81c51156 0x4ce0ea8132802b))) (q (q (w 0x2234388884d1022 0x18f42da811a838b 0xc4435f800310c2 0x2722001c25f02aa) (w 0x30bc430811b1726 0x193c637800301f6 0x1f5412f81c51126 0x223438b840d0ebe)) (q (w 0x5400788811122 0x7160ad825e8007 0x33d468682370f9d 0x2d5c760863510c2) (w 0x1c5c5ef89cf0ebe 0x1bcc45c815b0d8a 0x3c00181c51166 0xd1c1f54003802a)))) (q (q (q (w 0x343441688b51c1e 0xbfc2968ab2868f 0x18643e58e8907a6 0x1b543b985e50c3a) (w 0x2cbc301867903d2 0x224c3b4864f06f6 0x1f84408853f068e 0x1e043c882a70556)) (q (w 0x178c23a884d139e 0x21a444686c5162e 0xe2a1d7c8811122 0x203c23a8b1706da) (w 0xfae6868d2887a7 0xdc443e838b162d 0xf4c1f588f106da 0x2f7c5b48087011a))) (q (q (w 0xebc0ad82e701da 0x170400780150006 0x15dc0e8871c8717 0x3b0441888b91182) (w 0x1bf425a865115b6 0x56c1c5886d05be 0x3c2e08003075e 0x2e4446b4003802a)) (q (w 0x23444428b5706e2 0x3c00187170ebe 0x13b453884308007 0x22344268810802b) (w 0x1c1c3bd86048717 0xeb4433875500f2 0x1b7443043af82b6 0xc0ad84410c6a))))))) (q (q (q (q (q (q (w 0x221a1f5c8cf1116 0x13b424588910d92 0x11042e083c714e2 0xfe607683eb0006) (w 0x232c3b0829b0d91 0x3c1fc88d511a2 0x22d44c0429b8006 0x29c443b851305be)) (q (w 0x2304622887687f3 0xc445815b07f2 0xe467829b07d6 0xf34094429b8de2) (w 0x16dc3db87cb0db2 0x216c3018447111e 0x253c3c8879b0c9e 0x343438b86c51126))) (q (q (w 0x22044488811105a 0x12042b043eb890a 0x1e7c3dc85b710b6 0x17821fcc6cb0db6) (w 0x367220dca69191a 0x15c0d1879f002e 0x190407d856105c6 0x16d42de885b0902)) (q (w 0x10a438b894f0236 0x1214362879b0a6e 0xf42171c15b16da 0x68c1f9801709e2) (w 0x253c66c805706b6 0x1e6c29b84290e2e 0x5e5b684850d8a 0x42413e804b07f1)))) (q (q (q (w 0xa8c00b8197021e 0x207c20d82e310c2 0x1e6c3ea85370852 0x1b142068b6d0e5e) (w 0x6ac0dc800f0e2e 0xa6c1f5815b090a 0x23040da81b101da 0x5e2e08003036e)) (q (w 0x68e7708c8d1069 0x6c400b82e38392 0xfaa00bc29b0006 0x4440d881b5048e) (w 0x22121e8c1b71182 0x21dc08883d1048e 0x1704076829b002e 0x5e00181b71182))) (q (q (w 0xf0c05f80351289 0x45c17485b5028e 0x25c449800b10b6 0x2ac0178d0d0592) (w 0x6944488811105a 0xbe0a281b71182 0x14dc20787d105d1 0x230424286c50f36)) (q (w 0xa6c017815b036e 0xc0da81b1002e 0x3234416402f801e 0x289c2fd40359022) (w 0x6944b2899f1c32 0x21dc16f81b71182 0x13b41ec8bea8157 0x2ac04e84df08b2))))) (q (q (q (q (w 0xd40ad827710c2 0xbc43b811110aa 0x6d446081a5090a 0xc0db81b10356) (w 0xa6c171829b002e 0xe44f80030362 0x1ebc4a787810891 0x97c38b86c50d7a)) (q (w 0x5e0e2888708ca 0x5c64a86350429 0x20644f4800a802f 0x21845ea8ac5023e) (w 0x13b46958bd71182 0x22ac35e8967185e 0x5c465891311aa 0x13f417d83a2802f))) (q (q (w 0x54c58b8475135a 0x1f1c43488910d7a 0x21da017c88708ca 0x284a01ac8f3049a) (w 0x36ec744836d06d6 0x21c01a887308ea 0x5c0178bdf16d2 0x22c4007800301da)) (q (w 0x1e841e18acc805f 0x3ec1b8836f09d2 0x13b428084fd1182 0x1ebc1a884750f02) (w 0x221436286bd0ec2 0x235446588711226 0x3c00b802f1156 0x97a00bc0ed0006)))) (q (q (q (w 0x4cc67a402f9c96 0x18d476088b910c2 0x32545ab8bdf0de6 0x1c5c3af802f1102) (w 0x2062017c01701da 0xbc46740358266 0x21dc20b8a44805f 0x2da404688f307a6)) (q (w 0x1d7c29f888b17be 0x235a055c717129e 0x2f74426895f006a 0x3b438b875f110a) (w 0x343440a4035802e 0x2ac60b82f3109a 0xbc38b875f006a 0xc7a00bc0ed002e))) (q (q (w 0x233c001888b0de6 0xd604e89e2805f 0x116407d80a10939 0x29c41f084ed07aa) (w 0x218443c88dd11f2 0xec4515408f811e 0x3c46e808f1182 0x56c01780170006)) (q (w 0x1b2446d40039116 0x236a007ca7109da 0x3c460808f8ec2 0xe00b800311e6) (w 0x219c43080350d99 0x56c4f18079185e 0x4cc36683ac801f 0x1c1c42a88f50eaa)))))) (q (q (q (q (q (w 0x44460f82c507ca 0x3b400788c110ee 0xbc00b888b0006 0x20ea001c89f119e) (w 0x270c007c59f191a 0x227c00186f10362 0x83c2f486048007 0x11742ab85a2802f)) (q (w 0xd64f78bf8805f 0x24fc4a787810d35 0xa02055c7170d8a 0x2bb205fc205008e) (w 0x2343d38c6d005e 0x255c14f85e31566 0x21c04682d681db 0x36ec4ab82a70556))) (q (q (w 0x51e0d285ae823f 0x23e20a9cc2710c1 0xa0e2cb8f0b66 0x138c25642058d16) (w 0x27d402e8a42849b 0x9de5768bf880bb 0x2912055c4670155 0x178c3aa80030d16)) (q (w 0xa7e617888c8537 0x21dc162c111048d 0xb8e378829a8593 0x2b843b684fd17f1) (w 0x249c00542f3805e 0xda17dcc2d00ca 0x68201bc5e30eaa 0x3ae455943b1821a)))) (q (q (q (w 0x43452b43d192ae 0xd5418c43d187a2 0x1a2c5ee890086ab 0xf4e2f187551122) (w 0xc17185690c41 0x16a42768ac087ab 0xf662f187e10eaa 0xf621f2c4ed0b51)) (q (w 0xb8c1e9820507aa 0x30bc47c43d38006 0x1aec11b8cf487ab 0xf6636289cf0342) (w 0x68435d87eb19e9 0xd4a1f5c6c5139e 0x22e21fcc19f1e62 0x105e74180911652))) (q (q (w 0x105c0cf8f5106a5 0x46c430829f040a 0x1d544e7872f07a6 0x33bc2f186c50e2e) (w 0xd4e001868f113e 0x5fa1e9c865028d 0x5fe38b872f1dd2 0x5fc0f98ebf1b8d)) (q (w 0x227c677811b10c2 0xb8c001868b07a6 0x5fe001868f06a6 0x222c47982dd11e9) (w 0x2e6c54085a909da 0x227c1718003040a 0x3b0c2bd838a85bb 0xb8c1028b4d13f2))))) (q (q (q (q (w 0x46c430800311de 0x46e44f82dd19de 0x46c0d28b7b0289 0x1a3c0bf800305c6) (w 0x2aa4424411b8006 0x1d543f083a682ff 0x1cec3278371139a 0x222c70c88f50e7a)) (q (w 0x230408888ef11e6 0xf4c08d8877036e 0xc171829b0d16 0xe001868f113e) (w 0x233c46d81ad10a9 0x3ec3b888608237 0x23cc5b480ad1d8a 0x273c46788db1162))) (q (q (w 0x151c47941ad8d8a 0xc0d6420584b2 0x21cc11d886c835b 0x1a2c44581ad10e2) (w 0xc4411d88ce835b 0x24ec58f858c8477 0x22c411d849311c2 0x178c3aa888b05be)) (q (w 0x200436f86c5139e 0x6b630b81ad0d16 0x1466f8af91b49 0x258473a8a308477) (w 0x273c11d80790136 0x2b425888611bae 0x222c0d6800311e6 0xa2a04dc8db10ee)))) (q (q (q (w 0x3440e341ad846a 0x26c4798b17052e 0x39a04dc68b11b6 0x21ec43080fb0ee2) (w 0x1b144e783d5122e 0x8ee61785aa838f 0x8ee11d83251279 0x259c27a83cf1225)) (q (w 0x1f6405642599182 0x8ec430825910ee 0x71e001809b038e 0x6b211dc2e711a9) (w 0x3a8c0cf8b7700f2 0xdb40f98019043a 0xc4c14b835106d6 0x218411d8b170752))) (q (q (w 0x71c18882df0112 0x273c2f187550136 0xc40086df0d8a 0x12b40f986a28113) (w 0x13e20d6c7d914c6 0x42424284d50796 0x93c1a7897a838f 0x24245bb8b170ca6)) (q (w 0x71c46081ad10e6 0x14fc430808d01f6 0x24ec46e8bdf16d2 0x124c47088d9115a) (w 0x1d5404d80891196 0x1e044e785e30fc2 0x1b7c362879b0f22 0x22600188010f7a)))))))) (q (q (q (q (q (q (w 0x330c57084fd04a9 0x222a0d6c4650d7a 0x81446040898112 0xc04d80e70fbe) (w 0x1b22044c8770112 0x23cc477808901a2 0x22634588db0136 0x1e5c4e6832b06b1)) (q (w 0xdc43aa87570e8e 0x1d545ee88f48137 0x222c073c5e301a3 0x33dc41c40898112) (w 0x1ec0cf41c790a6 0x3fc07e83df0db2 0x7a436a82af00fa 0x2043458af280f7))) (q (q (w 0x2db4460407d99ee 0x172c427871107ae 0x16a462a85431342 0x1f44258a150a3a) (w 0x1f667b8d0d1016 0x1ff2102cd0d1015 0x7b42bb8749077a 0x21dc6c4862f0c16)) (q (w 0x200436f88e910aa 0x1f468e8dbb052e 0x207a03ec6c5139e 0xa8442a85771676) (w 0xdbc6dd807d10c2 0x11d444580030112 0x2134102407d91ea 0xaa403d41ed92b6)))) (q (q (q (w 0x20f40998a5d1042 0x816099881c80f7 0x213410283e516a9 0x1d5442a857700f6) (w 0xdbc36289cf0bc6 0x1ee6dd836d06d6 0xdbc03d8dc503d9 0x23cc044888b08ea)) (q (w 0x1ee47a800300fa 0x1ec03ec39f1115 0x2f7c44c407b913e 0x16841fa8b4e8113) (w 0x112466141ed8b46 0x236210ec465040b 0x4441a841c7838e 0x95679488928477))) (q (q (w 0x21c15582a705ad 0x1ec79442599b76 0x12c4430407b91ea 0x67a14dc00b0517) (w 0x1f9c22b42a7939e 0x13b43d442a999c2 0x163a157c5490f62 0x36ea03dc07b0d2e)) (q (w 0x1d546378eb518f2 0x1245f042d78bc6 0x126406844f084e 0x67a16ec2c10c5d) (w 0x43c27c42e38c8a 0x20141e584470bfe 0x1e6c3c88781139e 0x241c03d42e78d8a))))) (q (q (q (q (w 0x23ac2ff88d48657 0x22dc1e582e8869f 0x6dc46088eb11aa 0x1c440d8812686a7) (w 0xe2c0ad801a8717 0x396a1c5c07b0656 0x150c0a343a7991a 0x6c0db88c116da)) (q (w 0x6e195807b0716 0x1ada0a3c1db0e51 0x1ec4e18003074e 0x14bc26d438b8656) (w 0x49a17ec3cb05fa 0x1ec4e181b102b6 0x43c1fb880c824f 0x1e045c58413032e))) (q (q (w 0x121c40087bd0d8a 0x4721d3c1b71182 0x14d420783a717ee 0x16c42a184ed14ea) (w 0x270c0d287291676 0x49c0db86c50f36 0x1ec00d832b0716 0x270c0d881a30006)) (q (w 0x1782001c32b00f6 0x6ac42a81b50376 0x6ac55788548037 0x227c001807b0656) (w 0xc6158abe8007 0xca410783a480f7 0x23bc3668dba824f 0x124c30741a380f6)))) (q (q (q (w 0xcae43b893f0377 0x364a1c5ccef12f1 0x49c04ac24d012a 0xe9e1078cef184e) (w 0x244c2d5847b1165 0x20c42a181ca87a7 0x2d440e5c0fb1096 0x2da401b8b7d0f52)) (q (w 0xf4c2328881192a 0x1ec7ab43d59226 0x36dc340839c87af 0x17c410784b70dea) (w 0xf962f981f1110e 0x39441fbc2a310cd 0xca41f2841390c2 0x96220bc8dd0926))) (q (q (w 0x47c20dcbdf0026 0x237420b842790e6 0xf5c44388ad1196 0xe921ebc07b0006) (w 0x105e1078cef1cf2 0x2cc4762859907e1 0xa7e36289cf053e 0xf4a20bc329082d)) (q (w 0x105c1e38dab08ca 0x1704489829f10c2 0x83c109429f9182 0x124c1fb88dc8853) (w 0x2df42d243f79ca2 0x8c40dd891307a6 0x1c642d041bb90ee 0x245407e894b0d96)))))) (q (q (q (q (w 0x2140458707130e 0x20c443387550eba 0xa8c4a98881192a 0x23bc07ec46508e2) (w 0xcd448983a710c2 0xe2c20943a78006 0x1ec1d3849311ba 0x2ae41e084250346)) (q (w 0xc1eb86870cca 0xf561ea8daa874f 0x22b4465842711b9 0xe9c1ea8413910e) (w 0x3f21d3c1a300f6 0xfdc48988ef08d6 0x146403d842910c2 0x14640dd8003074e))) (q (q (w 0x1ec00183a709da 0xa7c19a883681fb 0xe2c4308b6f0206 0x6ee46086c5139e) (w 0xa7c32681ff110d 0x230440087d70d0e 0x4441fe41ff8376 0x6ec0ff84ed10ee)) (q (w 0xc1eb80fd1182 0x2542ed40fd80f6 0x2561078cef074a 0x2af20ddc6c711dd) (w 0x1e0c3af894f12a6 0x24b20ffc091150a 0x1c1c4c38b6f1296 0x1d543ae80850116)))) (q (q (q (w 0x20c4151895310ce 0x10940ff88b3192a 0x199451d83c10786 0x2ae40dd85dd0d0e) (w 0x25443088db066a 0x3a0c5e140958652 0x1ecc3af89530b56 0x218446d84ed125a)) (q (w 0x12a204ac0950852 0x134c54288ab192a 0x4240878781127e 0x230436289cf16de) (w 0x105c43041bb8cbe 0x25604a81bb03ff 0x3ec080804d1059 0x34cc224819d0736))) (w 0x1ebc4e787810a86 0x221443482310d8a 0x377 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644571322),(7,1013396232183488536),(8,1581153),(10,74961924220789191112073274),(11,571990564692568890774989701235),(13,9150598476037265825825),(14,1121523315909451977),(15,1581239),(16,1941675),(17,1013428677844263113),(18,72846045642423970464227374),(20,96767157788718),(23,12987070831176561827872),(24,1085462629361762350),(26,1010265462141119302712112185369),(27,4362559517),(30,279801652919526560217677692945),(31,8486322022506594091054),(36,55497358135064917938633509464619204614),(38,2576035555139021816679612796717091170876006515),(39,15906488491),(40,1067455378080710702),(42,9187564043226314039467),(43,47834259308566),(44,931007081019835672894481784936),(45,792727004046802990),(46,69822956298608908667502734),(47,113813211979915),(48,1585329197751664657),(49,1080987068757049377),(50,14698537099),(51,623987670869195634355137372192),(52,132506654875817),(53,8892321548159524642955),(55,69823399115043919675908210),(56,136903090692231),(58,544755279439118145865691332752),(59,963884132261617799),(61,8892371080607525511200),(62,102262970523680),(65,34155954825249060334985233),(68,8043645142454151413774),(71,8264686342705036927008),(74,189339823388930684542612744819230429052902462527643680),(76,1085463728604979335),(77,794795288396265130347641446459),(83,995415378846400626),(84,117659959230615),(85,968327251500466193),(86,1035928528602734689),(87,100616522227758),(88,1085468127255666827),(89,8523413676186657964167),(91,6862891436129814577174),(95,50184320121860138040179832348880232454),(97,968389382498607239),(98,4422102624257213091369524367876211),(104,1855621589304303648),(105,72846304045476838572155062),(109,118761685672083),(110,132504104444057),(111,1117019166458962054),(115,138542827659296),(116,554663031141388825653586690108),(117,50029926727699),(118,37782510923164063612796950),(121,4462657536921223530864991035064458),(122,132504910045357),(124,296761785104262134830914751935056557793395),(126,344404141326167569812631898524320342220832),(130,1396163716932059174),(133,7504776310391119793763775733227530),(138,25993897478173524536410118),(140,13872514559911175979096),(141,123159933321275),(142,113262583201825),(143,34155069282443335357956118),(147,1121523313090617486),(148,12618090910408166268998),(149,9187460451637516640371),(150,117659958247450),(151,67707889516590669651984416),(152,50029926785038),(153,139103321694353),(154,11437499287489785290790),(155,623989487689375270816709279792),(156,927837190413828118),(157,1085473625619161248),(158,1085468127255675049),(162,113811735674913),(163,8892344067256501870625),(167,136905372827849),(168,139104395567159),(169,1040455772025577518),(174,3763581697431596916742),(175,123158188490785),(176,8523413693780991590577),(180,560804450630298467830773527373399300587526),(185,7121280978751346442397),(186,4462605538603907146411177665495180),(187,1013416029835419671),(189,114852565094406978030247963),(190,16711942337),(191,86445280354767020660883478),(192,14631010331),(193,9187514493733734596722),(194,123709554925713),(195,76171477306276165736333480),(196,1288108661419540502),(197,9298140911124588765262),(200,869293695874343065),(205,562985691509030944),(206,157232310468630),(207,157232310468622),(208,157232310435854),(209,8523260555446513573920),(214,7464798281412636652808848835993632),(217,1040432122323795994),(219,1761313),(221,852707055223535542014774960304136922353961452025962267539603343228960),(222,105563586494497),(223,8892172917275247042606),(224,11437499269896189689875),(225,11544101013),(226,871584749913088770774127009824),(227,1035883995830911000),(228,981890282352754721),(229,172874637018982342002299822790536439757101947483783191),(237,1085491219147202705),(241,74961443997391345747755033),(242,554655172533130406168439644296),(244,222104838832168),(245,5111724358124783453222930654363793),(246,7708187196958503680852237551829024),(251,31131758528153741401669642),(255,75264155630656302175117358),(257,6287799533524680755291466756358183),(258,479173073694554327207190252340262643957787),(261,1121523315976364201),(262,824254950284402785),(265,1139547611030298790),(266,95665095450656),(267,74962256293718162583183475),(270,58492806847479776270408966350062223387),(271,279803768724200844554167287857),(272,927837186857328672),(273,1121528813870080169),(274,869298643676692637),(275,20605001551253254401820074635472142364),(278,1040455770481967273),(281,128103306305670),(283,123709487816849),(284,869288196302815278),(285,391848905669009440),(287,8892366574258851537069),(288,932341891634405515),(290,131945757794336),(291,63225878470678),(292,1288072925882269703),(293,8486434621845811880075),(294,64987548226604016281632883),(298,102262903816250),(299,1121523314097201198),(300,279798327561775803252376461318),(303,1040432124538388506),(304,8855301950424768381072),(306,136905372786861),(310,65893541556454353273544768),(312,123709555220637),(313,8855301948774091194415),(315,1010265462141119307110360383520),(316,123707944206369),(317,26391433527334),(325,932347389729103918),(326,1042420474522404676952757035030),(327,103372345069028722682322966),(328,1396163716931960857),(333,7637789816661558247470),(338,508963386433069073),(339,235847391854606),(340,9298276038363789779086),(343,7932662954980949622810),(345,97318390079534),(349,9187564043225642967215),(353,7121289988149154619537),(354,63227757551671),(356,100063276359739),(358,136905372278929),(360,139103322103968),(363,37783396267782815871025167),(365,56221507594033043469500438),(366,132506990272657),(368,309519770017737215563647942678),(369,2398342459554388983822),(371,4464630036425815547983),(372,8301552797160063942689),(376,100617327632498),(377,123323420671536547729367072),(378,819754100241612915),(379,6863013045421294633075),(381,8523413695980551921847),(382,846782120068754462747490697230),(383,563016481593196636),(385,100949475365906288218857486),(390,175933739245600),(399,1015922),(402,43433863675930),(405,554663030920027894565753716768),(406,1008919579114192929),(407,981848498159411250),(418,75264192533143952200892568),(419,3813816754017893480221118671354580569850044448),(423,6937198172229634782358807857717270),(424,292766415063351318),(425,614087781022193188673327882273),(426,93693927983656080322551830),(427,69823509827029160740732951),(428,11585118278275161350194),(429,517963990832963606),(430,240187873598489698723443064838),(441,34759975013195857113907229),(442,16174678187),(443,9150666051479267237934),(448,1589832795231322144),(449,37478951172067865624117276),(453,1044962119425319027),(456,846820508149126327687409426454),(457,123709487841433),(458,826971452515142071626267508750),(459,8486470650642897944723),(461,139100905865373),(462,9335151509361906786461),(463,68723839295520),(465,20605326087139282451872693515876466737),(466,98967791911054),(468,175926223011872),(469,1441187618913386528),(470,175926222913568),(471,571983612962863345390659698720),(472,1288059732145324039),(473,981868287690989591),(476,36271058496239748084465688),(482,225331384385924658206408327174),(483,37222805977165799085346668970703962144),(487,299616249703454173364455219232),(488,15089792469104259760138),(489,39881261948928587730710979267466289184),(492,68010010381118367158501398),(493,15101263905),(495,792301272364126094733240131590),(497,66497856869814173953056908),(498,189339823388933407964744253577853058537847910276792346),(499,1040455773166362759),(501,557139214336966308275421446166),(504,284757040223115862520848039968),(508,53175245827218287413376583166511398918),(510,554663031952743786334015193110),(511,8043708236829399711766),(512,123708950970510),(514,9187491979034602627275),(516,5050894457754516731096352951566487),(517,1080969475363307552),(518,3408064),(520,1585390220311461920),(521,4868332967908058817435746165071904),(522,2878034390303264292870),(523,75264155630656302175608947),(525,279801954855770505002099146775),(527,117659958247438),(528,9335174030109896728768),(531,4543710395547970642230675151216672),(535,508960090112991264),(541,1080969475833340048),(543,9298276029016866521177),(547,104584702257691367991533587),(549,5800994477726347653479185850236946),(550,1504246261309030414),(566,846820508149536170096974290966),(567,106390084357094681826557981),(570,4362567712),(571,34760417780097321146114080),(572,121509928083591),(573,284755528844435374403641147418),(575,225331384349031170059056332806),(577,314458462066773806812717937445901841989654),(580,1859771),(583,1035933474257379361),(585,1008926175781453851),(587,117112149532786),(588,120410953375858),(591,995415378779332723),(592,1121523315909517519),(593,27506272508047993652527118),(594,981901281160478835),(595,981902380672106611),(601,86445058939803186887917590),(604,981904030141407347),(606,1103501769634365555),(608,9187559539076595622088),(609,1135026965348057115),(610,66498041368780108440174737),(611,8855274878243026100282),(612,465519862336850895076083253388),(613,113812741292054),(619,3394610782210772672534),(620,846825948315481241548315213846),(621,1540278906820018198),(622,65894464010804413272228039),(624,126458401448087),(626,15975668589031088979990),(639,1842020077893992458),(643,1121528812594921645),(644,1558357077675171922),(646,98967925956654),(647,8892344071655555342496),(654,123709622419609),(656,932350687727288353),(659,463901001343385614),(661,1080969468047646752),(664,1558296054712647754),(665,34760011924706101771321366),(666,1558296054712582170),(667,1558295504352788506),(669,121510196109427),(670,8486488680436113793171),(671,1288079526508888075),(672,72544035606949261717733408),(681,123709488111773),(682,708177872841491424612241301536),(684,571983612963016482072044199968),(685,977344347165614102),(686,869290946961080477),(689,623997044287575774020696080499),(690,1013431426891251745),(693,121510733349021),(694,1697298636805591089158),(695,9335174021313803460781),(696,123709890822301),(698,8302030246898272804978),(700,139103053611165),(702,1008926176184057889),(703,1135030266232520860),(704,14362787863),(705,9187514500331408580808),(706,544997684231807063),(707,65894057930196371574030368),(708,10469515297),(709,856757874586225719177231654945),(712,10551929466763308433433),(713,4462672394016633341968360865579150),(714,136905372278830),(717,136905372827865),(718,255044967901613269402349912070),(721,1585320401323032608),(723,11843219566322291957792),(725,1080983769819512859),(732,391843406701395982),(733,9187564044325758935197),(735,1532018),(738,14563614824),(739,1612416770911297606),(740,108203104070562660382826534),(741,121510666297542),(742,869297544232173725),(744,309519770017737200168606105614),(747,70126220951342823417364654),(748,132503030833198),(753,413),(759,9335174030107010637969),(763,123157450194977),(765,7505115550092362133623752429551632),(766,74962293196215708481609896),(767,103367400792108542871592982),(769,563013732679770189),(770,1040432130981806222),(776,6369444173129997105282663248683041),(778,37783396492984790827851801),(783,27506161805062804009533455),(785,13577312604388260847633),(786,13577731441902855397424),(787,1121523312553697395),(793,138554640146601),(795,644050484063371290),(796,1117024664487215270),(801,75263897281646634898489377),(803,794657),(804,1134986279256711183),(805,5132066196709777698117437411999896),(811,119859653066785),(813,67707889516604967598424096),(816,113809185431598),(817,8486322025807343861928),(821,1135043461982355571),(822,119859249913883),(823,1135041810433212531),(824,9298276029017134923869),(827,1693419988130267224),(828,206716307144808),(829,206716307144792),(831,8264929570074625835041),(833,105561236832288),(836,12322934004626561294353),(839,1794162),(840,79724190720046),(842,138553096355955),(847,1711436585663037532),(848,623997044324473768516387455091),(850,1711436585126035516),(851,104576695600647841765367834),(852,7969808679346279465096),(854,170435510198327),(855,1121528813870022824),(857,7600743172038122463310),(858,424),(860,1441214007528095791),(861,7600896313664087523350),(862,508960090113040416),(863,43433863675926),(864,96723363710017684743086112),(865,8892393559568301957152),(866,428),(867,4169432579004432769056),(868,4464621025927824416800),(870,105562780868657),(871,571983611118188938019704520736),(872,118761685901447),(873,218254266155014),(874,213308745809960),(876,222652312666118),(877,224851335921670),(879,3449143),(880,4169432579004432777248),(882,3547451),(883,11677589519),(884,8486470663288824971407),(885,13651725588179337232434),(887,139103322218524),(888,15033958433),(890,571983613147718156169251127322),(891,8043748803866770071667),(896,19646963250823611354791942),(897,136904298733725),(898,869290946088640665),(899,3383583),(902,123155504037921),(903,4464630028179209642009),(904,119859250954267),(905,4132561606655254822952),(906,56826413423925238221193362),(907,432),(911,3186983),(912,8121024600),(913,3186987),(916,12886081569),(917,1288072926284922897),(919,3547439),(920,9335174029561080512725),(921,3186995),(923,436892599731879950),(924,8486484176278274039822),(925,3383607),(927,981902925864427635),(929,981890284365807643),(930,3547447),(932,8892344074404670046384),(937,8892339555959286399009),(943,3547457),(945,3099395317538511470598),(946,972895731106128019),(947,968387731620257906),(948,9298276008119501520954),(950,224306009833544),(952,6863013050369096867955),(954,3318099),(956,1288077325875019802),(958,16175136989),(959,3481935),(960,3514703),(962,9335174030109896532046),(963,819740904289173527),(964,68010231737543660301041803),(965,3383639),(966,9187514494833447780466),(968,3514711),(970,9187514496482983665868),(971,3383643),(972,3394610782210772647950),(973,3514715),(974,83572547919905),(978,7896138818633998917771),(980,7969961764346053001242),(982,846820507706404471567714803734),(983,53332488618016),(984,563003285842886688),(986,48384350666807),(990,3449191),(991,11585073225236054728730),(994,136904298946720),(995,563003285842821152),(1003,3449203),(1004,7932937721842857205875),(1005,1040445326731444279),(1006,569518312461471699435135221875),(1007,8043748803868984664179),(1009,8892371088853662294161),(1010,132504104444049),(1012,5755947167478973161532),(1013,1013430327178403985),(1014,9298276038363789754568),(1015,968374537145081902),(1017,927827295346475041),(1018,8486326530506415587471),(1020,86446682532540587306393626),(1021,846825948315760485068392259672),(1023,68727262249052),(1024,420),(1025,1013431426086076558),(1027,8597218666330316988586),(1031,927841588460568591),(1037,1085491218207735953),(1041,8597025012095827361942),(1045,76171182054764001603829825),(1049,136904298438801),(1055,10551893424772149936153),(1056,136355549855849),(1062,7583834129),(1067,15053047625036465766440),(1068,85772108693537),(1070,1135012669683630113),(1073,9187564043226314096814),(1075,292760366205845518),(1079,117659959230487),(1082,856730677555863171585989828686),(1089,75264487744117670493724786),(1095,1558295504352829451),(1105,123705863839768),(1108,1400667316559282190),(1114,10200997911),(1117,1040451924875927757),(1118,8302016736099458162803),(1119,827030392408698227366784401425),(1122,74961702832842558533795992),(1129,20771520163811004558456401839370944518),(1140,1396199455086567479),(1144,819718358127042586),(1147,708177872841491408119566884896),(1150,132506252083360),(1157,13892935819),(1159,35738154827808),(1160,76169447916699839395790993),(1161,8855419053355559501905),(1164,123709756547225),(1165,292760366205812750),(1166,3449209),(1167,837766299258241070),(1168,2398346971950310670350),(1170,69823509831548701609443443),(1172,1117012566838542363),(1173,1585320401054597152),(1176,1035947773545725979),(1178,1693419987928932440),(1179,106114617417881),(1180,8121122904),(1183,53332220182560),(1184,123709756219537),(1185,3481959),(1186,9150666051479267770566),(1188,1121528812594913453),(1189,29319734988387194905903110),(1190,827016490278177945588622549056),(1191,3547423),(1192,11142297321521979711530),(1193,1441214007527989280),(1194,6936745975222539288715),(1195,2147663886),(1196,10552519497145680920598),(1198,13892698183),(1200,1288079525166710798),(1201,123158188458017),(1202,105563317993505),(1203,544988887064903712),(1205,684626314036174864),(1207,1288082823433101326),(1209,9150404784419448447030),(1212,1044962122311065775),(1214,8892226959921221329035),(1215,8523238035801190350995),(1217,842267148361449518),(1219,3514721),(1221,12885295136),(1222,9298280537014675341427),(1223,53332488683552),(1224,102814874558598),(1225,29319845736440270149992480),(1226,8892262988718240293006),(1227,123709555220625),(1228,4612208486017445404701),(1229,1013429777086955635),(1232,139103322218696),(1233,12953419929),(1236,3099404326940615180298),(1237,3481903),(1238,3691397142),(1240,170978420588576),(1241,47832447205401),(1243,3210102802481504583694),(1244,837760799686606894),(1245,37783396492986990186405910),(1246,72544072590571531473723507),(1247,9298086840439994327101),(1248,463901001410535438),(1249,12886179873),(1250,12765849529276074516567),(1253,9150593984536427307062),(1254,3416445),(1255,3514655),(1257,106115557187752),(1258,29319845722916825407553568),(1259,86447346507247450219020379),(1260,1013416031178588305),(1261,842273747645841542),(1262,34155733468823776454246414),(1263,3416411),(1264,103915594293263),(1265,127008023109774),(1266,8043343401828873527328),(1267,1117015865776078881),(1270,175934745739296),(1272,1013423729370775712),(1273,35737282281489),(1274,1040432130981970062),(1275,1040432131183132718),(1276,1135012671697158205),(1277,8486340029205837258813),(1278,864793938631483456),(1279,138548934615101),(1280,123155772473377),(1281,708163969013821061041228300335),(1282,76473745654651475627057297),(1283,1008926173768187931),(1284,842269899086766219),(1286,12323505958480165519374),(1287,972895731307700371),(1288,9150670554528602513606),(1291,1013423729370464327),(1292,1135030266030686301),(1293,8892371093803075444872),(1295,136351657074840),(1296,1441187618040840209),(1297,76171477306276163790143656),(1298,8486484158686758821927),(1300,1135011022429847708),(1302,9150454358654194024600),(1303,9187514500331140137160),(1304,58030837683970552075911182),(1306,4612095881731566206990),(1307,47834259308599),(1308,1288072925815160849),(1309,8043753311868605218931),(1312,13651153631026661179442),(1313,837765749099577482),(1314,1441290432110084128),(1315,5608458752491461664792),(1316,968387732693991562),(1317,103915594293390),(1318,837748700830187535),(1319,96768432914478),(1321,16175136817),(1322,927844335696650318),(1324,106114751733806),(1325,12765709902292852490266),(1327,1139547610023682263),(1328,9298275985029891776528),(1330,132503030603822),(1331,1117015860943790113),(1333,118211594215559),(1334,9150598488137263218840),(1335,9187343340451931586704),(1336,127008090284239),(1337,1117025214578606280),(1338,50583642456090),(1339,123709622509772),(1340,1139534415279685789),(1341,136904298930380),(1342,121510196502728),(1344,123709890977992),(1345,13872514559911175839769),(1346,1504246261309030447),(1347,569508639874179046496250413171),(1348,8486326530506415587462),(1349,106115020226720),(1351,9298276019114752237646),(1352,123155772538913),(1353,56829162313820535711506753681273577530),(1354,136905573990569),(1355,4464634536726975152160),(1356,7932924208295196278922),(1357,7896044216647773003834),(1358,1288077324331466777),(1359,247725469443735566),(1361,123709823656081),(1362,68727597850712),(1365,563003285842837578),(1368,1121520016703504534),(1369,2147696662),(1370,1441220604597633053),(1371,56826829551951518652948248394123624463),(1372,8523377665534265466995),(1373,123708011454488),(1375,136905372786864),(1377,138554640236765),(1379,9187519000082476769395),(1380,1441187618846318624),(1381,9298280537015010918515),(1382,1504253408134668358),(1383,1040449725517127830),(1384,123709555384477),(1385,8486466127797655748697),(1386,131954281152545),(1387,13892804747),(1391,1085494518957400233),(1397,27506272499037494252404765),(1398,1837521980254511180),(1399,13577312602188029493265),(1401,10552519497145680920590),(1406,8486475169637500305608),(1407,1035945575932575944),(1410,136904298954967),(1412,130307229155533),(1417,1558296054712582203),(1418,981868291314892833),(1419,66524815949856),(1420,170430141227058),(1421,9187564043773855203488),(1422,238048629882912),(1423,1288072926284955665),(1427,119860660633798),(1431,1842040971433844776),(1432,3579082731498989117472),(1433,26297235985448724523532298),(1435,436899196801646618),(1437,123709823361169),(1438,123708816728209),(1439,113811131826347),(1448,517946946456313882),(1449,10552519497144875737120),(1450,66528037625944),(1451,1441214007528095776),(1452,708171223601909577270332014624),(1453,1288077326143430681),(1454,16711688364),(1455,7140032177226632345236223594078240),(1457,8486466158039527440518),(1458,1581110),(1459,76473745654661373983580336),(1460,50031738748950),(1461,12986944727088460570656),(1462,517964540790104090),(1463,86446239810705904330080278),(1465,289712425718690018831466881034),(1467,517946396431958042),(1470,409860005374984217),(1471,1693422187489157224),(1472,30830486416546749686562822),(1474,309519165554836406650746077233),(1475,1558314196654506013),(1476,544757697290793403921059741836),(1477,463919145969901590),(1480,2072666),(1482,48384350666774),(1483,132506721984657),(1484,1745010702),(1487,9187514500331408662735),(1488,8855486620552029077654),(1490,1288061931168702478),(1491,1139547610023469201),(1492,132504104607790),(1493,4612122917624860860448),(1495,127008761258150),(1496,981904029939548275),(1497,63779392602162),(1498,6510092348),(1499,968358042658750598),(1500,6899906537418346700947),(1501,23575750664013640577925126),(1503,117657945956491),(1504,15100805213),(1506,175926222913565),(1509,8560329705972183711912),(1510,1540294300318351379),(1511,74961296707196870690463759),(1512,136903762043084),(1513,1121523315976560841),(1515,62126769307665),(1516,9298280541962477576307),(1517,12684984488),(1518,1441220604597854240),(1519,50031738748942),(1522,842273746773524627),(1523,1612416766616059942),(1524,16711606444),(1526,1121520016703463627),(1527,8523382168583599734931),(1529,1540297598853333017),(1530,1044962122311327951),(1531,1035947225669820618),(1536,1044962119693811886),(1537,238050106335270),(1540,932341341542989970),(1541,14020088512500852293692),(1542,932347939015188526),(1543,1842034374364004401),(1544,1288077325875019790),(1546,127006881923177),(1547,65894058065325254806978592),(1549,1135044011469996236),(1550,12765664863547799822362),(1553,138554640236747),(1555,1040455772025577647),(1557,11878801440),(1559,62126769430560),(1560,950359589014364275),(1562,1040449725315375251),(1564,1288055334098911249),(1565,100067437764751),(1566,130306021105862),(1567,9150593986729276547159),(1568,12618090910408166268950),(1569,968382784086392978),(1571,119861331747017),(1572,139104932864160),(1579,12765664862997775466522),(1580,1044962122311065646),(1581,111611974123661),(1582,14563614836),(1583,1085466478055350440),(1584,132503030800430),(1585,1013428126947156118),(1588,118211392684167),(1589,103916399558813),(1590,224854087524358),(1591,11806479223652350337056),(1592,1747432393037717551),(1593,222657211752454),(1594,123709555277981),(1596,1819489987075645487),(1602,842268247806033966),(1605,869293696008650897),(1606,123705595469969),(1610,981897980947316763),(1614,1040448076048335047),(1616,10403111055),(1618,118211392708743),(1621,113811198722191),(1622,972895730300936330),(1623,132503232192558),(1625,98416425255046),(1626,130304208887976),(1630,120408201593003),(1631,1040455773166624934),(1632,69823804979453883109982342),(1633,12987016787981905813536),(1636,1396179110363324454),(1637,977399330801049742),(1638,1612415117415727142),(1641,127008760782983),(1644,1288072927291588630),(1648,1135039611141693582),(1649,1121528813870399654),(1650,104580127014836859749089308),(1652,1288079524898250777),(1654,121510666264714),(1655,1859699),(1656,1049465171377447046),(1657,1035947225669755014),(1658,113259361722383),(1659,15100780697),(1663,123158188392481),(1664,12987070831177367224352),(1665,1080966175620202523),(1667,12987016787981905428497),(1668,927847080649941007),(1669,164378196393990),(1670,139103321661585),(1671,76171477306276164662591656),(1673,12987016787981637378080),(1674,136352328212647),(1675,8523413693231168536710),(1676,11745444009),(1679,16711516313),(1680,1080987069696835665),(1681,1040445325121503367),(1682,102815948431406),(1683,136901479989416),(1687,127558852501670),(1690,123708816752797),(1693,9187519004480523329683),(1694,9187577554024525258919),(1695,1837530776011939919),(1696,869298094256513184),(1697,981870486713802769),(1702,56826413423925238221193367),(1704,842269348727054478),(1705,58337570675922776699854991),(1706,103916399616169),(1709,9298172442926029996188),(1710,123705796304985),(1714,72844680538322124993282214),(1720,1121528813870096557),(1721,139103322177736),(1722,138548934844507),(1723,9150666052578712027296),(1724,16108036313),(1725,1121523315976298665),(1727,103371201177185291808202822),(1729,69521389070624137571532934),(1730,9150422813659485626426),(1732,6863013053119621095596),(1736,7932924208295196156042),(1738,8597218685024632193230),(1739,123159664853081),(1741,132504104575136),(1745,128104447197230),(1747,981898531710288010),(1749,8855364996965891448886),(1753,1085494515534741673),(1756,139101912785034),(1757,4362469408),(1758,8486470661086043488339),(1760,93469629595694),(1761,569518312424582741825109966982),(1763,9150666051479267508390),(1764,123709756735691),(1766,14020088509750865256508),(1769,1121520015696437393),(1770,119854485659731),(1771,3506368),(1777,1035951072483262497),(1778,981870491076845706),(1779,7600851288121161212048),(1780,1085469776590266534),(1781,7637744776267170939016),(1786,842273747646120104),(1790,127005875298350),(1791,100616656707630),(1792,113810661818503),(1794,1085463728873414798),(1795,6899906541816393212058),(1796,8301967184405774606478),(1797,1013423728565035150),(1799,103367622207080622914215958),(1800,106113677860960),(1801,1135039612819464334),(1802,1040437628540108969),(1803,8080516174183870578843),(1804,1396179110363324438),(1807,8486430115490425069607),(1808,10470162465),(1811,76473745654671269990727856),(1812,102262299353139),(1813,8486186851289478258711),(1817,8523413693780991590574),(1819,1013430876934512797),(1822,15975853263563576836110),(1823,963872585039691799),(1824,869290946961080462),(1825,981884784526180375),(1827,66497856833785376934101137),(1828,170430141227046),(1832,1008919572671488015),(1835,1441290432109043760),(1838,869298093920878737),(1839,113259563843727),(1840,106394770266998493036683296),(1842,1067448230181216398),(1843,93469830922286),(1847,1837537373954220104),(1848,74962256293718159898493070),(1849,65894058092349051057471520),(1856,213858971246598),(1858,792729753094307879),(1860,213858702778378),(1861,64987511238522682488291475),(1862,12013895848),(1863,932353984181616687),(1865,8855365002463449587776),(1866,1819479541178261514),(1868,136905372541104),(1869,136905372328105),(1871,132505983983792),(1875,136904298913952),(1877,7121217923957241544737),(1880,136904298463389),(1886,102265051111451),(1889,123709756252305),(1890,10551947481162623344672),(1891,124528251295933721028591641),(1892,123709823328401),(1894,136904298438689),(1896,1288129554824822810),(1899,14630215707),(1900,932341891634348167),(1901,96768164479022),(1902,12214525975),(1903,792727003308638254),(1905,96768433111086),(1907,981886985562406939),(1908,13824811023),(1910,1121528812594897041),(1911,932341341542989959),(1912,2140020494574620327942),(1914,708163969235181989925675720736),(1916,106114953125934),(1921,83568722632727),(1922,1040432130646196270),(1925,1499200),(1927,1080943082922696719),(1930,12765664862997775466555),(1931,1288079523153321998),(1932,12766061192959392145467),(1933,1080983767806246939),(1934,1288147151373213722),(1935,138542827675707),(1936,9298194926832661831741),(1940,2072690),(1945,14361747479),(1946,981902378725490711),(1948,10469728283),(1949,1139547611097522381),(1953,37782510950181813489213480),(1954,15100805209),(1963,131955220553809),(1965,111829881506892948957519927),(1967,138553095626845),(1979,869298093987930257),(1981,86447494243346117275418638),(1982,927843781712404495),(1990,869297544030847121),(2009,10201260055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6643d187370abd 0x1ebc08f83d1095e 0x3b9c0ab815b127e 0x96443b41578cda) (w 0x390a118cbdf011a 0xda42a180fb009a 0x2d443d7811f109e 0x55c1188871006e)) (q (w 0x25434b85f30376 0x25431381ba809b 0x139c06084bc823f 0x252c26780fb022a) (w 0x67c043808d04b2 0x1b1449f8ab3139e 0xf04212811f02ae 0x1a5c02686870cca))) (q (q (w 0x3f404a88ef1572 0x13603d80030346 0x2d443d781cb1565 0x3254436803716fa) (w 0x25402688ab1102 0xc03d81a301fa 0x22b421388ca809b 0x13410a4115910e)) (q (w 0x3f404a88ef022a 0x136001807b0346 0x13427685190655 0x1ec0d180fd012a) (w 0x8743bc404d8006 0x456442888d10d2 0x111c78a861f17bd 0x1e6c3c889cf10e2)))) (q (q (q (w 0x55c2d5411f8d8a 0x1e9c08a811f0ef2 0x1b143c089cf0bc6 0x45649f84f309de) (w 0x104a08fc3c71155 0x134460811f022a 0xc34b80fd012a 0x1360d1807b0b82)) (q (w 0xdc42ac86e70ba1 0x25623288fb111a 0x62c1b8809b16ad 0x26e45988811172) (w 0x218204ac913012a 0xdc42ac8b570b4e 0x22b446588e311ba 0xaac1d640fd910e))) (q (q (w 0x26e04d88aa822b 0x2d5c3e383711109 0x97c3aa84c30b56 0x3f404a809b0bc6) (w 0x22e416f8358812b 0x1c5c23286e51102 0x26e6d5891307a6 0x223443c837116a1)) (q (w 0x224a07ec5ab11f6 0x2aca08fc8850f8e 0x235c43e84c30836 0x68e0ad88f082af) (w 0x55e08f839f02ad 0x22ac45c83710345 0x26c07e811f02ae 0x1ec02680950826))))) (q (q (q (q (w 0x2562638880809b 0x22c4232839f11f5 0x2341d84095812a 0x2543e388f48137) (w 0x13446780959e52 0x2302026c8db00f6 0x3c5429b87711b7a 0x1e6c07d844310c2)) (q (w 0x1b145b48bdf064a 0x1834713407b82b6 0x11d40f88369056a 0x21842a183290666) (w 0x22c403d83250f5e 0x1a54001888b02b6 0x3a6c4a481f080f7 0x28d208fc32901fb))) (q (q (w 0x22c408f88610122 0xc7c5d588c10f1a 0xc026807b1116 0xd74225407b919e) (w 0x4c04387dd0182 0x2da45ef89cf01f6 0x222c18884cf0d8a 0x222c11087d91162)) (q (w 0xf24094411f809a 0x1b6c3b68aed0a82 0x151402280130212 0x3c545b48bdf166e) (w 0x1e6c445815b1662 0x47c46086c50f22 0x136467807b009a 0x233c026807b0129)))) (q (q (q (w 0xdb474a404d91b6 0x2ddc3df81070db2 0x22c443b8ec50a7e 0x56c5b48bdf0026) (w 0x1c5c37286c5139e 0x1ee02688cf1116 0x3ca404ac2af11e9 0x155208fc88b02b6)) (q (w 0x2eac36289cf1e52 0x47e445811f1182 0x178c3aa8f290d81 0x13403d811f110a) (w 0x7c40a888e280f7 0x23741a1833b17ba 0x2f7c3aa810d04b2 0x21cc32d85e316d2))) (q (q (w 0x1ec44388ad1196 0x1aba026c003009a 0x1ee677820b0652 0x1a2c026411f8006) (w 0x330c4fc83808253 0x1e0a0abc5430ad6 0x277422684ed1c7a 0x1742c941a388ca)) (q (w 0x55c0d1807913ea 0x309c1e1824d11de 0xc2f88cef041e 0x55e12685da80bb) (w 0x1b1a0d1c11f11dd 0x17443081a308ca 0x4a408f804d0bba 0xf0c27685d680bb)))))) (q (q (q (q (q (w 0x1e0c3d98a851a26 0x23bc23282a3163a 0x174677897910c2 0x1afc430405d823e) (w 0x1af411384d3082e 0x14a434b88ef08ca 0x31b413b41a39182 0x23ec076802f021e)) (q (w 0x3b478f8b5681db 0x178c3d387550346 0x174460825f0296 0x47c445804d0006) (w 0x176026868f1162 0x2bf2076caed131d 0x14e44c784ed17b2 0x142c57e411f8a86))) (q (q (w 0x14545ec41a38922 0x10740358d268377 0x3ec17b800b040e 0x792035c7d912ae) (w 0x2c401c881f0582 0x2ac03580790016 0x14f43ec8335023e 0x1a2c0dd81a30782)) (q (w 0x1ae001804d00ba 0xa64543800d07bd 0x28c43aa80fb053a 0x2442f183250d7e) (w 0x222c29e806b10c2 0x23b2035c04d00ba 0xf2c024411f84ee 0x4240878c6d023e)))) (q (q (q (w 0x14a439b8957033e 0x1e044e785e30f4e 0x2f3436d411f8d8a 0x1ebc22e844501da) (w 0x21c04686c50f22 0x72e1cf88ec81db 0x1b6c0f2caed08ed 0x72c1e58acd179a)) (q (w 0x47c046808701da 0x230436287910f02 0x134445868b00d6 0x2f7447d405d80ba) (w 0x178c3d387551986 0x140c5c2819a80d7 0xcd441d88f51592 0x178c3aa88ef0d7a))) (q (q (w 0x174445812900d6 0x13434788b10006 0x144c474404d91b6 0x1ae40086df00bb) (w 0x16b471b817712b1 0x3b655c89a1010f 0x221451c83471021 0x1ac41d88b51122)) (q (w 0x1e444e780ed0a26 0x5dc2d8411f8d8a 0x4a413889588253 0x13b403587688397) (w 0x81e36289cf0396 0x3b408f806b1101 0x1ae36289cf040e 0x2214408855b0309))))) (q (q (q (q (w 0x256464a872b048e 0x1ac46081110ef2 0x7c43b86c5139e 0x3b611b83fe80d7) (w 0x15744088f291221 0x256443081d701da 0x305c45a883f1472 0x273c04385131076)) (q (w 0x1ac053801f0d8a 0x24441ff8810810f 0x1cac430855d1e52 0x1c4464a8b6f03ae) (w 0x4443628ab3139e 0x21dc03580871182 0xf74540406b803e 0x5dc45a8c630b5a))) (q (q (w 0x1b7c70c808781f6 0x1ac02e80ed9002 0x7aa02ec8010dbe 0x1a2c40881df1282) (w 0xf644ab88610102 0x1ac043811f9102 0x22d408f41eb80ba 0x1ac02e81eb0a26)) (q (w 0x20b46c2870e80bb 0x255c04088111282 0xb1444088910222 0x21dc035805d1182) (w 0x176035868f003e 0x2562035c5110395 0x1ac46081110e06 0x2d9402e86c5139e)))) (q (q (q (w 0x47a0e5c68f00d7 0x174288808701da 0x374a043c1cb00d6 0xfac35d8cf50a3e) (w 0xb7c241813481db 0x230408888010dbe 0x3904488411f99de 0x2204395881103be)) (q (w 0x3b4430868b023e 0x23040888c1100f2 0x17436289cf010e 0x7c43b81cb00d6) (w 0x24ac680891280bb 0x21e00888da80d7 0x10c2b6405d80ba 0x2ddc5a8819f04a2))) (q (q (w 0x63a076c10d020e 0x3744de411f886e 0x2f7c3208e430b6a 0x2b3c23e801f05be) (w 0x1f5c07d89e300f2 0x11cc3b140dd9002 0x221440881590a8a 0x434083809d01ba)) (q (w 0x124c49f898f0856 0x273c0cf8af30aa6 0x13b44f180790d8a 0x17408888c114e2) (w 0xe643278f7a81bb 0x28c2da84c50c76 0x263c2a180dd1c66 0x2bcc49485530926))))))) (q (q (q (q (q (q (w 0x35c4e787d7033e 0x1b144008009186a 0x13b400f89250dee 0x1e45388acf08fa) (w 0x3ec08888c113c6 0x33bc66940a380ba 0x1945f7800b01af 0x44446089e30146)) (q (w 0x20b2051c05d01f6 0x16c4276870f1c32 0x200436f81d719ee 0xff206ec9290e22) (w 0x2304559849309ea 0x24a44f188c101ba 0x1744ab8ab300f2 0xf8426540dd8146))) (q (q (w 0x10020e5c05d026b 0x7cc148882d03ba 0x236c16d8a4305be 0x20044ab86df00f2) (w 0x132a0f5c8c100ca 0xb7c00a82078fb6 0x7ac2cb806505b6 0x28c06e81cb00ba)) (q (w 0x16c40ee8bce802b 0x116206ec4ed132e 0x236c06e81eb8fb6 0x72c02e895700f2) (w 0x4400a88610146 0x390c4b0882c802b 0x29c44f1851900f2 0x28e08881011182)))) (q (q (q (w 0x1c0c1e38e191109 0x255c4ac807913c6 0x11042e0801f0146 0x1b7c36289cf00ba) (w 0x2f42051c0151002 0x4444608a711176 0x376051801500ba 0x2dc4308e2905b5)) (q (w 0x1943818a811546 0x3740518cef17a6 0x540be805d002a 0x28e347801596ca) (w 0x44402e84f5040d 0x1c8206ecb65016f 0xa443ed81f3182a 0x1c4467b883509f6))) (q (q (w 0x232c4008ab30dbe 0x1745b488d501ba 0x2d9446081110146 0x2d9405b88c081bb) (w 0xa4205bc0dd1122 0x36144d9893916e6 0x10475e8cf7105a 0x20044ab8ab30dbe)) (q (w 0x224444280b7110e 0x54460811101ba 0x232a05bc0a316ca 0x20ec03c851317be) (w 0x4d4538810113c6 0x28c05b8b650022 0x1ec412a401180ba 0x5405b8a7109da))))) (q (q (q (q (w 0x44051888500ba 0x154c03c8af2802b 0x273c00a888713c6 0x28c05b80110d8a) (w 0xd0441a401180ba 0x56c1a08a9a802b 0x124c10384f7002a 0x44455987110e06)) (q (w 0x445b2805d1182 0x14440be40158146 0x17400a801114e2 0x5635988b68023) (w 0x33dc02ec1d71189 0x4a428988b48147 0x3760eb8172816f 0x44094c64711b5))) (q (q (w 0x5ce6ea8056826b 0x190a0e5cf4506b5 0x3822103c3410cfe 0x1c0c6a1420b813a) (w 0xd0442c420f9032 0x230400f82c8842b 0x211a10ec011036e 0x6bc0d4882d0e0a)) (q (w 0x3b0c4234221834a 0x20b40d781a71022 0x6940e541af9232 0x221400f88770222) (w 0x230410e8135035e 0x2c9a0d7c011036e 0x7aa0e5c62f187a 0x3b5c5cc80791e8a)))) (q (q (q (w 0x230443b8111034a 0x6bc008868f036e 0x1a3a0f5c135003e 0x3364458421d835e) (w 0x1b144e781111dae 0x1fca113c1b71182 0x89a118c71119b2 0x21dc43081eb043a)) (q (w 0x8920f5c01f0022 0x2444710421d834a 0x1c445cc80791c82 0x1a3c08881a50e0a) (w 0x6dc46081af1e52 0x89600f801110ee 0x290c14a830b12a9 0x392403c81f303e2))) (q (q (w 0x87458a815b1732 0x3742ae82b7057a 0x6bc3478111034a 0x230409a88010dbe) (w 0x7c0088877036e 0x39744f0891081bb 0x37438888591732 0x7ac3478f29044a)) (q (w 0x7c43b8111034a 0x6bc00881b71182 0x341c04940119116 0x1b6c3768e6f1986) (w 0xe8410340938da6 0x233415788ec81bb 0x6be280842e826b 0x7ae0fe83550a4d)))))) (q (q (q (q (q (w 0xa4c103c1f3062d 0x230210ec8010dbe 0x2652112c1b70b0a 0x93c778409d813a) (w 0x66429389c1008e 0x2302126c107021a 0x22d40bb824f8726 0x96604382558222)) (q (w 0x24a441a81e316a9 0x2acc5b485ab1262 0x22dc00a893483c7 0x220212fc8b3115e) (w 0x9c644488850bfe 0x2c4a110c2211021 0x150c1248a7508fe 0x16bc0ad844707de))) (q (q (w 0x69458a825f14da 0x273c0db88c10222 0x1f84362879b0f22 0x20c40842498bc6) (w 0x1a3a041c8891102 0x7c43b8259048e 0x101c56142779116 0x1f1434585af14da)) (q (w 0xa4e48c850f0b62 0x22244468b551121 0x33dc2a9805c852b 0x9dc043805d8e06) (w 0x21dc12c8ab2853f 0xa7c13b8711003e 0x14740d3883484b3 0x103c219853519ca)))) (q (q (q (w 0x150c3da83c308aa 0x6942d88aa309da 0x9dc3888b9900f2 0x1e6c46088770222) (w 0x21c00f81b70d8a 0x96614f82591c42 0x21bc27681e30529 0x323475881851182)) (q (w 0x7c0eb8277046e 0x93a0f1c011010e 0x21dc127c8b50222 0xa5604381d7003e) (w 0x6741ff84b31929 0x96413b81e3052a 0x23920f1c6c5139e 0x61412f84ed1716))) (q (q (w 0x75c12c8c8d1d62 0x44400885e30fc2 0x21dc0f181b71182 0x21820c2c087003e) (w 0x4444682210106 0x24c2041c1b71182 0x218409c8cf503d6 0x92209cc7170e8a)) (q (w 0x4e42ae893716ba 0x230408881850106 0x21dc0eb81e3036e 0x4413b8087003e) (w 0x93c559408384b2 0x20c38880870273 0x61600f887704ee 0x21dc04381771565))))) (q (q (q (q (w 0x1c4400f818503c7 0x3a120c2c2770106 0xaf4514831704ba 0x89c7be41eb9cba) (w 0x1d140d281eb10c2 0x4445cc80790e2e 0x21dc0db87111182 0x8bc05e41eb803e)) (q (w 0x397415e83090692 0x2e9c686823110c2 0x273c0d2825903d6 0x4445cc80790d8a) (w 0x9dc04187111182 0x7c0c28877036e 0x20c0c28e21010e 0x18cc18483488107))) (q (q (w 0xb3c59d83b50aee 0x75c7588cf7003e 0x255c1ff8a4c830b 0xbf464a41eb982e) (w 0x6dc46081951262 0x218415f821c832b 0x2e6403c821d99ea 0x1e440f58b15032a)) (q (w 0x22d40c2805d0d8a 0x7c008887719ee 0x6160418277010e 0x172c401845117ed) (w 0x65628785b10b5e 0x9dc0c287110271 0x4e600f8877010e 0xed4117826717b5)))) (q (q (q (w 0x87416780bd0176 0x21dc0888b9900f2 0x65409c81b71182 0x20c043801f0022) (w 0x4613b81850e22 0x614388801f03c5 0x4600881a504ee 0x23ea041c15d1eb5)) (q (w 0x19c427a806b0d7a 0x2c6a035c1c50316 0x1d9205dc33f0bd6 0x11943e340bd8936) (w 0x57627d870e8273 0x6520c2c2bd10c1 0x17d4561418b8526 0x6565cf85830b52))) (q (q (w 0x2182050c0a110c1 0x90c43041c58422 0x7ae144886083c7 0x2182108c28710c1) (w 0xa14430409f813e 0x8261048860843b 0x2182110c2b910c1 0xac443042278506)) (q (w 0x8c63d28860845f 0x2a22121ca4b10c1 0x9bc660424984de 0x9666a88860849f) (w 0x218212ecd1910c1 0x3554430425f9aa6 0x9de655886084cf 0x2182141ce0510c1)))))))) (q (q (q (q (q (q (q (w 0x9bc5e542859bd6 0xa266c88860850f 0x2182149ce1710c1 0x9bc1cb42959dde) (w 0x4f609e8860853f 0x218a058c0b110c1 0x37a443042b184de 0xade6bd8860856b)) (q (w 0x218215cc3e710c1 0x201c43042bd9532 0xb061378b3e857f 0x1fd2162c26f1979) (w 0x2cc43042c984de 0xb6e33188608167 0x218217bc26f1801 0x348c43042fd9b66))) (q (q (w 0xcae6c48860863f 0x21821a3cd6510c1 0x302443043559412 0x8b6116886086b3) (w 0x2182125c24b10c1 0x25fc430435d9db2 0x83610688608703 0x21820c8c19110c1)) (q (w 0x39c4430435786ae 0xaee15d8860872f 0x218211fc23f10c1 0x15443042418482) (w 0x4ee09d886080ab 0x21821ccc4e510c1 0x25f443043a78a42 0xf1e3f188608763)))) (q (q (q (w 0x2182137c26f0815 0x1bd443043a5874a 0xf4670a88608793 0x218204cc09910c1) (w 0x274430438b8716 0x5e00b8860813b 0x2182093c12710c1 0x181443043d39bce)) (q (w 0x37606e886087ab 0x2182037c06f10c1 0x82c43043d78fb2 0xb7616e88608417) (w 0x218207ec0fd10c1 0xebc43043dd87ca 0xf7e0db88c0875f 0xf960d28a791385))) (q (q (w 0x4ac5e887310781 0x8f40648d0a87cf 0xc5c021801304a2 0x27044a88cc90626) (w 0x4e15186b903fa 0x6f21f5c469117d 0x148c53d8965167a 0x3a0407643ef87ca)) (q (w 0x94c1b5810d0daa 0x253c5da8dbb06a2 0xfac40940ed8e2e 0x22621a8c511046e) (w 0xfae4538e930f8e 0xc0c088808d0b39 0x1e041ef889b1142 0x3b344e143038d8a))))) (q (q (q (q (w 0x101e080839887ef 0x272205c40f08b5 0x16ec1a2409d94ca 0x68c1e0441383c2) (w 0xfc20d1cbd117b2 0x229444d889909ea 0xdb41b5820287e3 0x1d1423a8dbb1992)) (q (w 0x20ba101c2df0e2e 0xc621b6c84919ee 0x26da089c11303f6 0xfac44d4417890a) (w 0x106e008889e87d7 0xa1d3cecd074d 0x454076441d8022 0x23bc46d85e30eaa))) (q (q (w 0x106a212c88b0836 0x1bc421240e781ce 0x6b447244258022 0x236c47788f31162) (w 0x1a5c2f187cd0f4e 0x8ec58288c0835b 0x8ee21280110006 0x106c11d80370ddd)) (q (w 0x222c07384251116 0x441f78002806f 0xe1d380028477 0xfdc20e43ef8022) (w 0xde0088037084a 0x109620e801107ed 0x1d54477801311c9 0x1c5c3a2872f0bc6)))) (q (q (q (w 0x2912009c41b006e 0x109e2f187550022 0x91c62b804b0215 0xf7c362879b16ee) (w 0x20ea025c8010fae 0x14ac20d410b99ee 0x12a123c0370022 0x20043eb88cf0106)) (q (w 0xb7c089868b07be 0x222c1ef87170e8a 0x91c01b80130b82 0x1d540088e568027) (w 0x184444580130bc6 0x1b94123841b1116 0x3ca401b87170e8a 0xde26085ac8027))) (q (q (w 0x222c1cf801311e9 0x109409480138836 0xa5c48f40138026 0x1d54186404b83e6) (w 0x7e407688da8107 0x1c5c3a28cc90406 0x36ea076c41b1116 0x1d140a88cc90096)) (q (w 0x3ca2025c0130e2e 0x9d41fc40ed81da 0x11d46dd81fb06d6 0x1cbc2f187551992) (w 0x227c38b8745129e 0x3ca4008888b01da 0x222c025841a81db 0x207409989fa8097)))))) (q (q (q (q (q (w 0x227c51081fd08ea 0x3b40088cc90096 0x1c5c3a285e30eaa 0x192a025cf291116) (w 0x17ac79d8a7b1a3e 0xc4400880ed0096 0x4e20e801302a2 0x109c009823b0252)) (q (w 0x141a025c1290027 0xdd416d40ed8bb2 0x2f9c61141138b2a 0x4ce22c84570786) (w 0x4a0a8c0ed03e1 0x23f2009c04b084a 0x2cbc42b404b94ca 0x7ee20c845683f3))) (q (q (w 0x2afc6118c3b08ad 0xaec55f42038bd6 0x8ee67786a10a22 0x2302123c01310ed) (w 0x22643a182af1756 0xabe008887f114e 0x1e43308bdf1055 0x79c159828485bf)) (q (w 0xefc2bc80731712 0xf9c19a803910aa 0x1a2c03880110256 0x2f7c03c81f10486) (w 0x11d41b783330652 0x106c20e82471722 0x3c6422b40399116 0x2f7c03c80391182)))) (q (q (q (w 0x1b143cd8b911116 0x23bc03388f48073 0xe601c842680cf 0x66e47a86cd0335) (w 0xa1600882af1135 0x236a120c2410655 0x1a3c445828500ce 0x215201cc0391e52)) (q (w 0x152c0f88051073a 0x56c3cc83dd0792 0x37f434083331e16 0x49c03c888b0716) (w 0x2e4446084850652 0x10746778bd3197e 0x14601c82471bfa 0xf544dc8335177d))) (q (q (w 0x37f46778cbf00cf 0x20ec0818920824f 0x23bc47a83710d9a 0x1e4330888b066a) (w 0x33bc65f88c1024e 0x91c6fe8f0b00a2 0x14620e80390022 0x91c6fe806f00cd)) (q (w 0x1be20e80510072 0x3ec0d0870701a1 0x1e413b82f113ee 0x3ca4785888b00de) (w 0x4a401c824700a2 0x1461b784748073 0x1e400882df0111 0x36e42b7824080df))))) (q (q (q (q (w 0x2fb41f6408994f6 0x116422b80890776 0xa2c01c832903e2 0x115c2028dc88113) (w 0xe419980890d2a 0x15dc5828e3e8113 0x4c44ab884703a2 0x4ac6b940d19892)) (q (w 0x2f7c068415b8a22 0x22403c80391722 0x106a068c247083a 0x344477888b0336) (w 0x4420e80890cc2 0x242c3c44089848e 0x8c00585a90782 0xa2c28887671106))) (q (q (w 0xe420e82470112 0x3466e184588047 0x90414b8dbb0835 0xca4145802301a2) (w 0x91c044841d0d1e 0x7463b3800a8047 0x38fa142c09f0516 0x253c4ab8af319ee)) (q (w 0x1e4142806f0e2e 0x224794868f0046 0x440018039048e 0x25841d940038072) (w 0x7842d840238342 0x198419a868518ea 0x44677812718b2 0xe420e801d048e)))) (q (q (q (w 0x37f4033401d8006 0x209c15683ae80cf 0x1be78588fb11ae 0xbc415683571241) (w 0xdc4468800b1032 0x27c785806f0d9e 0x222c03380790cc2 0x128400e868f1e52)) (q (w 0xa2c0018039083a 0xfbc01c4003848e 0x283c1e040038006 0x349a00ec1bb17a2) (w 0x3b469340398062 0x1084345879480cf 0x1be20e80030022 0x1084037860b0b35))) (q (q (w 0x1be20e80030022 0x2c670801d16c5 0x1074037869500ca 0x7ec123828b0006) (w 0x3ca044c06f0d2a 0x3ce1de81650ad6 0x1bc34a80650535 0x2e944144127848e)) (q (w 0x21540a582e282cb 0x3cc4458011113e 0x4460d833503ce 0xefc03340f380ca) (w 0x1e4330812701e6 0x1bc34a83330112 0x6541238003083a 0xc20e806f0d2a))))))) (q (q (q (q (q (q (w 0x7c42ec824080cf 0x342037c0030162 0x125c0c1408983a2 0x9dc19482f101fa) (w 0x1a3c194806f0112 0xc033841d00e2 0x9945f44067848e 0x91c033841d00df)) (q (w 0xe9c37840038006 0xe001841d0022 0x3272033c41b048a 0x1bc202fc45900be) (w 0x3b3403380898022 0x19c20e8247028a 0x7c433386b080cf 0x1e54502839b0c16))) (q (q (w 0xb343458c47025e 0x263c4f985431022 0x13b4001887f110e 0x107403380110842) (w 0xb342f78d268163 0x2c41238b530236 0x1b144e780670d16 0x1ec2138003083a)) (q (w 0x2c620e824700ce 0x222c0588f2901cd 0x160c3c28bd88163 0x1ec073c441173e) (w 0x116405a8e8e81e7 0xb440ad8b6719e6 0x279420d40fd8842 0x3cc07e88f50237)))) (q (q (q (w 0x91c03880670162 0x222c0018011083a 0x19c20e824700f6 0x222c08d800280f7) (w 0x1074794819511ea 0x1bc03d80670162 0xe033841d048e 0x4400183f70112)) (q (w 0x32cc1444003883a 0x37f41eb815709ce 0x44026889e80cf 0x22c2026c2470006) (w 0x543d6406f8006 0x2b4c1c840159156 0x136400a83cb069e 0x124452f898c802b))) (q (q (w 0x1ee2888ab11742 0x21fc44a835102fd 0x1ad43bf80030022 0x2152044c717129e) (w 0x2c611b805180a2 0x2c4079c72b103d 0x253c044888b00de 0xccc03d80fb0e2e)) (q (w 0x1ee20e804d048e 0x227c445857700a1 0x1f7424a898d160a 0xccc0088ab11742) (w 0x107412383d70a22 0x22603d804d0006 0x2b444cd8d951319 0xc026851112b2))))) (q (q (q (q (w 0x2c142bb89588163 0x22407d81210162 0x10741238717129e 0x1faa03dc07b009a) (w 0x2d6c5c5884909da 0x25344a0882f0206 0xc008887f112a 0x1a2c4fc83a88113)) (q (w 0x2acc4ab8ab702f2 0xf440889411c7e 0x230400180111102 0x1b143c887170ebe) (w 0x20cc028403d8a52 0x22c4344881e80a3 0x22401e80510163 0x253c35a877f1182))) (q (q (w 0x1074001807b0e2e 0x25045ac403d809a 0x2f5c40e40519066 0x4401e889d00a2) (w 0x1ec38b894f009a 0xcd471f403d883a 0x1b143c888c104e2 0x3b2441740898006)) (q (w 0x1d0c1368a9d0a86 0x343441440fd8022 0x40c23a89f906de 0x134008883312b2) (w 0x3f408dc717129e 0x1c5c4a788c1009a 0x3f601e841d00f6 0x1ad43bf80030161)))) (q (q (q (w 0x2304123808901fa 0x22601e841d00f6 0x2224498811b0ff1 0x253c01e8089113a) (w 0x4403d88c10e2e 0xf6477841d0006 0x29c582407b8d1e 0x1ec01e804d0006)) (q (w 0x222c03d811a8113 0x107404488c10836 0x1ec0cd888a80f7 0xf4008841b1e52) (w 0x44137803d91de 0x1ee20e804d1066 0x21fc6848ba51091 0x9cc61780030022))) (q (q (w 0x4436289cf00f6 0x1a441d2403d807a 0x33bc19481ff00ce 0x20cc4fc8f290426) (w 0x1346fe80030022 0x30ac1e94067807a 0x3c2c6fe8003002e 0x3dea00bc03d048e)) (q (w 0x222c1b888b90c92 0x19c00b8f290d1e 0x178c4e7875516ae 0x91c78580030d8a) (w 0x20cc00b4067883a 0x6cc2d58d030d1e 0x1074123804d007a 0x30bc20d401780ce)))))) (q (q (q (q (q (w 0x59200bc8ef002e 0x5a01ec5910122 0x6f2033c0110de2 0x440338eb1066a) (w 0x5c43b841d034a 0x83404c40138026 0x29c2d44017815a 0x107419a824680cf)) (q (w 0x39cc2b48b0480f7 0x107400880031066 0x299474c8a2e8113 0x21240a58b1f1026) (w 0x21fc02680130112 0xc38b894f112a 0x204a044c41d0022 0x2d6c39588491066))) (q (q (w 0x253c04488c10206 0x21fc026841d0e2e 0xc03d882f112a 0x17d456540898022) (w 0x28bc2ba85770133 0x14440098003160a 0x2994584862e814f 0x1f1434581e10346)) (q (w 0x144400980030022 0x299462f40b1883a 0xdbc40582830652 0x2bcc23a8b1f00f2) (w 0x253c44580b10e22 0x29c00983330e2e 0x91c044807b00de 0x19a058c41d009a)))) (q (q (q (w 0x144400180b10d1e 0x1caa033c04d083a 0x1c5c4a7881f1f66 0x171c15a40b19182) (w 0x299402886310796 0x1bc35a89430162 0x4c4608717129e 0x23040018a9280a3)) (q (w 0x3f64b583fe8163 0xa0c532804f0c5d 0x8c03c808101fa 0xc03780510162) (w 0x1c5c4a786c50f22 0x23da011c0131182 0x8c794868f00fa 0x1ec20e8717129e))) (q (q (w 0x19c4608089009a 0x28bc2b380988047 0x144400980030b52 0x2440538af2809f) (w 0x446eb89cf00de 0x14620e804d0046 0x2ac4028804f0931 0x8c20e83d901f6)) (q (w 0x3bd2027c04d0006 0x291a028c0030022 0xf42c88a311066 0x1bc6eb89cf0122) (w 0x375c4e780511406 0x13420e80030022 0x1ec02788c10046 0x9945f482468007))))) (q (q (q (q (w 0xe0098003083a 0x6944e18eb10de1 0x107400180110027 0x207c23389668007) (w 0x4646088f31162 0x8e362879108d9 0xa01ec34d0005 0x1a4c001404d8d1a)) (q (w 0x23d44208b7e809f 0x1462f187e111e6 0x243c683869d0c45 0x1f343d386cd103e) (w 0xa033c89f0bc6 0xbb4001406f85d6 0x1f61c2800280f7 0xa044c38d0005))) (q (q (w 0x5b4001409982de 0x2c60b58002814f 0xa07ec1670005 0xe24001410386ca) (w 0x49e0b180028237 0x8f2097c3670005 0xf4172414b807a 0x56e2df800282af)) (q (w 0xa0b1c3610005 0x78c00141659a4a 0x5ae1c3800282cf 0xa0b6c3630005) (w 0xd7c001416f85de 0x5fe1c7800282f3 0xa0c1cc0d0005 0x274c001419593fa)))) (q (q (q (w 0x68e5f280028337 0xa0d9c2590005 0x353400141d19886 0x7ee38a800283c7) (w 0xa0ffcd2f0005 0x99c001420d84be 0x8f66fa80028427 0xa120ce070005)) (q (w 0xf41c142478526 0x97e642800284b3 0xa132c9910005 0x3e34001426798d6) (w 0x9be14f800284db 0xa111c2230005 0xbdc00142719772 0x9de1a3800284e7))) (q (q (w 0xa141ca550005 0x94001428586aa 0xa264118002804b 0xa125c24b0005) (w 0x6fc001407780ee 0xa2e1c08002837f 0xa149c9830005 0x1734001423f847e)) (q (w 0x4ee09d80028537 0xa14fc9db0005 0xf41d140038912 0xf601e824c855b) (w 0x227a126ce6703e1 0x28463442af8756 0x67a168c077056b 0xb7e38b894f00f2))))))))) (q (q (q (q (q (q (q (q (w 0x16c171c29713d9 0x16e2f1875505be 0x33fa16fcba91445 0xb4406f42e581ba) (w 0x284700835c85d7 0x32b45d88a6a85db 0x1c39f8edb005a 0xbbe0268050805b)) (q (w 0x73e0e781d316bd 0x56a0e9c2ad11ad 0x1f1c43e42ad85de 0x1aa2178cdab10e2) (w 0x315c79a42f789da 0x23043628ab30f36 0x12140b488d08657 0xbb41e1829700ae))) (q (q (w 0x13cc0688459001a 0x30441fe80790082 0x1c5c4a785e30222 0x2bb4030404190ee) (w 0x21e45dd86db166e 0x11479a8109021e 0xcac0ce8779033e 0x1e9c38b894f1182)) (q (w 0x81435e40458bc6 0x1e9c38b894f08ca 0x18636287810bc6 0x139c23e84151555) (w 0x1f1c3d8846b09da 0x255c07d810d11ea 0x5a60ac81550882 0x80455585c90631)))) (q (q (q (w 0x11c422b8093081e 0x11641e188f50f8e 0x1d140b480790332 0x250c2f187a70e2e) (w 0x233c0ac81550d6a 0x25447788e510ee 0x1040224093919e 0x92c22080931182)) (q (w 0x1060ad804d009e 0x23d44678f570f8d 0x106027804d0082 0xac28682f70f69) (w 0x116417680330786 0xcb4125866101a2 0x15f44b18cff0606 0x21dc06e81b91bc6))) (q (q (w 0x1040d281b707be 0xce46d82ad009e 0x193c180813104b1 0x368c10d867900f2) (w 0x1063188a230bba 0x23d432780210d85 0xafc318404591e6 0x1a7c30086c28127)) (q (w 0xa5c1d68757139a 0x152444f80450126 0x233c47a80250c9e 0x13c026803311e6) (w 0x49c097402582b6 0x2241f18a48808b 0x53424288551182 0x296c29884330292))))) (q (q (q (q (w 0x115c207842318b6 0x15240f8821d08b2 0x1e401f4095919e 0x23041dc896f0da2) (w 0x5a627688770ce6 0x133c242850915fd 0x1804216814f02d2 0x56c6e686a50caa)) (q (w 0x1120a7c3f50a92 0x116368800b01b6 0x2c640a482d5025d 0x215402288c10ef2) (w 0x2540a7836906fe 0x1e5c4e689870b46 0x1d5c3ae87070e76 0xa5c63083ad0eaa))) (q (q (w 0x56c04e824b0226 0x8fc5ae889f10ee 0x13b446788f50a92 0x1d7c1868112808b) (w 0x227c0228d010f66 0x945ae88cf11ea 0x13c0268033047e 0x4ec67f402591b6)) (q (w 0xcc04e8025034a 0xa5c1298040804b 0x1d7c11f8b170752 0x23cc2f187e10e2e) (w 0xcc043889f119e 0x1060ad804f009a 0x19541be86070ffd 0x1b6c3e4876d0752)))) (q (q (q (w 0x118423d815518e6 0x26c47a85490f8e 0x227c458853f16d6 0x1c5c4a7875f0c2e) (w 0x2d740ad85e30f4e 0x13443b88cf047e 0xcc027804111b6 0xbac012c129004a)) (q (w 0x1e9c0d68e608067 0x10609488ef0bc6 0x8f2022c4f5079d 0x143f7802d18c2) (w 0x5c0088005837e 0x23cc00b8cff015a 0x9400f804f0082 0x460ad88db0066))) (q (q (w 0x19c330825f1a4d 0x134477833311ea 0xc240974017803e 0x8f40b38ad7005b) (w 0x198412f81f101a2 0x97a019c0710666 0xcc67f40418cc2 0x293a033c01f036e)) (q (w 0x299433082dd0042 0xca45078150812b 0xefc07640ad8666 0xccc194801d03e2) (w 0xccc01c401d809a 0x740058293013e 0xcec6cb401d80e2 0x103c018899303e2)))))) (q (q (q (q (q (w 0xccc068845702ce 0x3d7c033801700e2 0x233c4608485009a 0xe602780250022) (w 0x3b619981651a4d 0x3b4138824103e1 0x2c0a4814d10aa 0xe403c809f0f32)) (q (w 0x3d7c00e88c1090a 0x1340388333119e 0x940088067002e 0x398200bc8db009e) (w 0x23bc02685e30f4e 0x2a00ec017009e 0x29942768285015a 0x1347af881f131e))) (q (q (w 0xe600288b10156 0x17fc22384ff03c9 0x2dac29f88e51182 0x1e6c01c88cf1162) (w 0x1b144a787a70f22 0x13c00e87170bc6 0x236c00b80250022 0x390a008c15b0252)) (q (w 0x1b144e781a10262 0x16a453e8456802f 0x1e4098401d9996 0xe619b8ef8804b) (w 0xbbc154821d06e9 0x2946d14067809a 0x2ea416f81df0c62 0x8a476d40ab8276)))) (q (q (q (w 0x2c22056c6311446 0x23cc31787ed0b8a 0x18c451185dd0bf2 0xbbc05582e30022) (w 0x1d54026816702ca 0x19e00880670bc6 0x1e1a055c30505e9 0x1b144e781a1002e)) (q (w 0x75c0568079002f 0x53e09d8ba903ba 0x9c0d081d10b01 0xa5c056802900f2) (w 0x1c028814f1316 0x13436289cf00ce 0x9e008804f02ca 0x2a014c25d05b5))) (q (q (w 0x380414a4067841a 0x296410c8dc0815b 0xcdc437414f949e 0x29644cd86e903e2) (w 0x3ec014820d045e 0x273c0a780790342 0x2ea404940298d8a 0x24c14b8682829f)) (q (w 0x9c47982ef029e 0x2b401f402782b6 0x24e4cd84e6807f 0x874056c95d09b5) (w 0x233c1da8111090a 0x53e362879102c6 0x5460d4817b104d 0x33dc2d8855b1629))))) (q (q (q (q (w 0x4445cc815110aa 0x694105804d07be 0xfc03c85e30fe2 0xf7c0d2814f11e6) (w 0x44013804f10ee 0x23f410e8400829f 0x9c02681a500a2 0x198413c41518022)) (q (w 0x9c0a78151007e 0x33dc462414f8022 0x56a0a8c1b7034a 0x3d14011414f829e) (w 0x6940088111009e 0x53c013887707be 0x6940258728804f 0x2c605889c28097))) (q (q (w 0x2162013c02702b5 0x5945ae40398072 0x5dc79c8ab2829f 0x5de0a7802682d3) (w 0xfc16d80a100cd 0x5ac0fd403f8496 0xfc014800703e2 0x13c0bb8339067e)) (q (w 0xa60ad8011004e 0x21dc55983411169 0xa601380290292 0x107c08880790159) (w 0x1e444678877090a 0x2c1201fc8c10d8a 0x19e288812b0ac6 0x9c027804d007e)))) (q (q (q (w 0x100c51d403f8022 0x28bc58283bd1596 0x17fc47240a18a22 0x444056c8cf1162) (w 0x2304362879110ee 0x9c01f804d0142 0x3a2a01fc04f0022 0xa4c0b680ef003a)) (q (w 0x7c2050c21d03e2 0x12ec25280db005a 0x440508bb709ce 0x379455840a18496) (w 0x31d408980a10a76 0x2c1475382b50826 0x13c01485110256 0x165404e824b047e))) (q (q (w 0x27601f80270022 0x360c57f84790845 0x1e4a050cbd90b52 0x233c44f828f163a) (w 0x28443b88c10222 0x13c0148113052e 0x44013824b009a 0x28ba04ec09d007e)) (q (w 0x21d206dc51117b2 0x44c63a8a6501e6 0x277c36289cf17b2 0x8c2768029081a) (w 0x230420f812d0332 0x13c01f804d01b6 0x56c04e8011004e 0xfe00883db0053))))))) (q (q (q (q (q (q (w 0x21bc0118a171729 0x13c276852314f6 0x6940088027007e 0x56c01481b707be) (w 0x9e6ba8b6c8047 0xda4014c475113d 0x39204ec01f007f 0x7ac1a5801d01e2)) (q (w 0xaf409088bd1bfe 0x4467b815b003e 0x8c168829302ce 0x68407d81a281df) (w 0x3bc068807903d6 0x13c0b3816d0526 0x8c16886c5139e 0x227c186818281df))) (q (q (w 0x274077812f053e 0x1c5c3af82d1003e 0x70c072409d8046 0x3ec15e801d1bfe) (w 0x1e455980d11b4e 0xa4c4678131029a 0x440b2816702da 0x27442a804f05a2)) (q (w 0xfc097401d8046 0x243a077c01f007f 0x60c14b80f393fe 0x74077829f113e) (w 0xb4400f809d009a 0x3b4011401d8046 0x134033815a813b 0x3e428d803680cf)))) (q (q (q (w 0x78400583291ab6 0x1e40d080fb066a 0x273c02682d101a2 0x4bc133815b0d8a) (w 0x440338033013a 0x7c00e8333009e 0x9840c140378046 0xccc00f812f006e)) (q (w 0x440338033013a 0xce011801d009e 0xcc0b7831b06b1 0x76011801d013a) (w 0x741d381510289 0x8c00f8011009e 0x1340f582a8803b 0xb440b3829f057a))) (q (q (w 0x87431840338046 0x59c01980d119e2 0xce508802305a2 0x16a410884e10645) (w 0x8f4026877d0552 0x4f42fe86310bb2 0x8c0278a110066 0x31d453740338022)) (q (w 0x7c288812b1d4e 0x56c00880e7012a 0x1a1461140378046 0x39c02680a117ee) (w 0x19e011815b0022 0x19c04f8ce10461 0x74019804d006e 0x8dc40f401d8046))))) (q (q (q (q (w 0x23d455a884d10aa 0x1d7c0db88ef0022 0x13400f889f0e2e 0xb9c46940338046) (w 0x14dc1a9846311ea 0x65c0c9810f0e72 0x1e441ef80ad090a 0x233c45886c50f36)) (q (w 0x19e2fd8816806f 0x20604084690e71 0xdf40f48c731e39 0x273c47a847506f6) (w 0x8c00f889f0d8a 0xf7c2238036812b 0x1e444e788b1119e 0xa201bc6c50f36))) (q (q (w 0xe62050c023003e 0x1a7a068c32301f6 0x186c12c854d0caa 0x23439c81311a7e) (w 0x94c1558c0f012a 0x7c44f85e30fe2 0xc9c1d6802302b6 0x227c38b875f0142)) (q (w 0x23617c8023003e 0x7c2050c0af0015 0x5940688dff011a 0x227c38b88b1119e) (w 0xcc0ad8037003e 0x74477804f009a 0x252046c0110046 0xa7c10d800d0662)))) (q (q (q (w 0x233c01b808d047a 0x59c026803302b6 0x23bc00e801102ca 0x1f72006c04f0046) (w 0xa5c77180af0642 0x6dc077816f1b76 0xce00f815b113e 0x99c527802510a9)) (q (w 0x3444878dff052e 0x84c0f8402586d2 0x6ac42a808902fe 0x227c38b812f004a) (w 0xacc11e4025803e 0x2bc14f40378442 0xde01b82851dc6 0xb54458808100ce))) (q (q (w 0x13401988cf004a 0x340ad88010fae 0x8c477801d009e 0x961b48474801b) (w 0x148c4048dd31051 0x6c40d581b50a3e 0x4ba019c01107b6 0xa5c7714025804a)) (q (w 0xcc012831b1b76 0x7c006809d113e 0x89c511400d8046 0x1c5a012c1651bfe) (w 0xb9c460406781a2 0x23cc45888e5119e 0x94033829f000a 0x59c026804f113e)))))) (q (q (q (q (q (w 0x340ad801f0096 0x1600e80230022 0xda448782971a1d 0x150c17f88f4803b) (w 0x18043f683bd0e92 0x1bc657862f030e 0x13444f801d025e 0x12c00288f3027a)) (q (w 0x44006815b003e 0x12c01f40058046 0x2740118011003e 0x9da00ec00d000a) (w 0x1404e801d0636 0x40c002c023001a 0xc8c65081b2801b 0x1e41868a4e803b))) (q (q (w 0x340028149033e 0x1c5c3af86c5139e 0x96011801f113e 0x49c07e80a10039) (w 0x227c01281ab10aa 0x760118005003e 0x141688ad7053d 0x16a01fc023003a)) (q (w 0x230202dc01f015e 0x3f43ee88cf004e 0x3ec02d829f0132 0x5bc00681491566) (w 0x13400e803f000a 0x1bac1a9400d8046 0x341ef80b11baa 0x1f5c00e82d5007e)))) (q (q (q (w 0x8c00f80111002 0x160ad804d000a 0x3605380990015 0x7c0128033113d) (w 0x227a002c0050046 0x2304479808f010e 0x4a46778005042e 0x121451b401191de)) (q (w 0x23046bf8c3f1396 0x20ea00ec6c50f22 0x23d424286151346 0x13c43b88f3119e) (w 0x85c4608165009a 0x227a011ccef000a 0x42c42a40258752 0x23d432789991376))) (q (q (w 0x233c44f8485009a 0x8c02788f31dba 0x33bc00282171182 0x89c31c40118022) (w 0x8e0d28163076a 0xa4a008c01102b5 0xce677800506ee 0x255c03c8207072d)) (q (w 0x21dc12a87170e8a 0x8c0028cef010e 0xa0a011ccef000a 0x177403c8679141a) (w 0xfe00281ff072e 0xbe40e98f43043d 0xf0c01f820903e2 0x13b427e8ab9128a))))) (q (q (q (q (w 0x1408a81af0d92 0x1d7c362878119de 0x1342f187e10e2e 0xbca01fcb17009e) (w 0x23ec29f809b0db6 0x273c01f88d11166 0x13c02686c5130e 0x22dc09c88d4807f)) (q (w 0x11d401f890111f2 0x236c03582f11182 0x594026804f07d6 0x30400886c5130e) (w 0x1b6201fc0230066 0x26c46b81e90a7e 0x21544df8ab506f2 0x2c5c12986cd046e))) (q (q (w 0x227c08a86c5139e 0x345a02dc7170ebe 0x16c46080678d5a 0x13c43b802911e6) (w 0x1401f88ef009a 0x4438b874519de 0x8c01980c1000e 0xf7c03388768047)) (q (w 0xcc0038023036e 0x1467787170e8a 0x1622008c15b0022 0x66c44f847504ce) (w 0x4bc0018369045a 0x21da008c0050022 0x21ca011c8cf082e 0x5b400840299632)))) (q (q (q (w 0x23d417088ce8067 0x4201fc4f51dba 0x38441da405b8156 0x7c41178a1f007e) (w 0x85c460805b00f6 0x1341e88cef11e6 0xcc0bc804f000a 0x73c50c403f8022)) (q (w 0x3ddc46d8d210b46 0x8bc50f83b503ba 0x261c055807b03e2 0x5e4027803f0d8a) (w 0x1402683d10022 0x8bc746403f8066 0x5e401f81a5076a 0xcc008800507a2))) (q (q (w 0x1468a8dc6807f 0x41443b405b99de 0xfc02d801080cf 0x460ad803304ba) (w 0xce0088ba906e9 0xf8465f81eb08b1 0x3b6c2e78458807f 0x23d46ba8c0a80b7)) (q (w 0xea43ab89cd119e 0x193c361406b913e 0x134010889f11ea 0xce47980330022) (w 0x227c040c9ff00d5 0x235c02288e2811b 0x4ec0258128808b 0x44019808f834a)))))))) (q (q (q (q (q (q (w 0xda4133806a8067 0x1417e819b11e6 0x6542a884d680d7 0x13c45388491132) (w 0x4bc027806a812b 0x1ae0198011009a 0x133450d80f50781 0x3ddc0a1857f1cbe)) (q (w 0xd2409f81dd0322 0x38c06a81f10cd6 0x66c1828a4f009e 0x13409d8ba90156) (w 0xcc002801105fa 0x27606980048137 0x139c0528e9f1c8d 0x78c00480d50062))) (q (q (w 0xbd461881f1195e 0x2a7a018c00505fa 0xec403c81d101f6 0x13f40f640a1949e) (w 0x193c4e68987152e 0x23d43ab875d0a92 0xa5c1d688db119e 0x227c43b86170142)) (q (w 0xa5c4d8889e8157 0x21dc45a80a1062a 0x2ac47940a199ee 0xc403d800b0142) (w 0xae40bc82d5009a 0xcc04d804f013a 0x44677806b000a 0x227c04088f28063)))) (q (q (q (w 0x13c02680310103 0x252018c06b0136 0x293a04ac86b0222 0xc5403c873b0106) (w 0x227c43b8111153e 0xb5404d80311182 0x44047803300d6 0x277c353401182b6)) (q (w 0x1c2447a88cf0063 0x215443b80338ef2 0x40c008406b809a 0x227c20388768107) (w 0x384275408f8e2e 0xc7c005409b81b2 0x2641bb800a813b 0x33bc0088005014e))) (q (q (w 0x49c07e809c8133 0x1410b88c100d6 0x33bc04180110292 0xcdc5af406b8132) (w 0x3be440780b711b6 0x2763628987030a 0x99442a8bc5113d 0xae45278297013a)) (q (w 0x3b440cf88c100f2 0x440a480051566 0x273c04c8cef0106 0x1ac38b875f0d8a) (w 0xc7c006406b809a 0xc44224099800a 0x16e4384887d10e2 0x1e461a88c1033e))))) (q (q (q (q (w 0x293c76f826503e6 0x1418f81491dc6 0x44041804d0132 0x11642e78e128063) (w 0x219c04a40999b82 0x99404c80791182 0xc414b8ba902c2 0x440a4831f009a)) (q (w 0x33bc002808300d6 0x173c5cb808c8063 0x3b7c0938ee30136 0x16e4460408d800a) (w 0x23cc72f8877011a 0x293c76f81f300f2 0x1ac04180111dc6 0xc6026804f0062))) (q (q (w 0x7146e08637113d 0x20409380fd0016 0x13401882971752 0x524002806b009e) (w 0x992018c0830022 0x8e2035c00506ee 0x9c5cc881900f2 0xf7c0a481110352)) (q (w 0x61401c408190ee 0x1ac42a8081048e 0xc40268cef0106 0x340e440398022) (w 0x99442a885d0d4e 0x1e6c02683df0292 0x33bc01c83770d8a 0xe60188011000a)))) (q (q (q (w 0x3b7a035c04b19fd 0x1ac0af8a65024e 0x69401c813b0096 0x56c04180110062) (w 0xc6fe86388023 0x231a018c0050022 0x136429285a900b2 0x1e2c48e83bf0866)) (q (w 0x115c3aa87590846 0x18bc14b821d075a 0xf1c027802100d6 0xaf407d8d17022e) (w 0xa241e1802b0016 0x54c5d7823d0bba 0x59c6778adf0baa 0x37f4785801f02ca))) (q (q (w 0x140088031009a 0x1ac07d891a8043 0x1e414b8a6513ee 0x847828ee304ee) (w 0xc46fe8f0b003e 0x460ad80050022 0xc2c05480c50689 0xce403d805b1a3e)) (q (w 0xfc0b282b703e2 0x33bc0028011009e 0x176c1e180228043 0x8403c81eb0047) (w 0x33bc027803f1182 0x300c43b4021800a 0x35e4274402b8e2e 0x13744c640318ba6)))))) (q (q (q (w 0x39424a80310b9e 0x35e46564031958e 0x173c20440398ba6 0xac46080310072) (w 0x59c0f98d1f0616 0xce4027807b009a 0x1467782b703e2 0xae010801102ca)) (q (w 0xbc44b78a0d1061 0x1b1446d89cf0f02 0x5c008804d1066 0xf0c03c80a51a3e) (w 0x8401585db1db6 0x33bc1498167009e 0x5e0b280050022 0x115c24f811f0845))) (w 0x3c468f80a901ca 0x860b1804f00f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,227),(2,1884206),(6,14698111110),(7,1013396232183488536),(8,2031662),(9,16711680033),(10,56829527426905171605481103130450649110),(11,4868228968249746323312313555599392),(13,9150598476037265825825),(14,74961665939354409436602438),(15,1581239),(16,22747005692482462860204185436623341780928096714867),(17,4685796233234465391316955650326542),(18,175934745837600),(19,9297861637919510028314),(20,11437990232078454284338),(22,99517749084314),(23,12987070831176561827872),(25,623987670500143636198675685402),(26,1010265462141119302712112185369),(27,824257149509181486),(30,463901001343262743),(32,113811064496174),(34,5111721883148853303724214791446560),(36,55497358135064917938633509464619204614),(38,253),(39,219),(40,1135043461647220851),(42,9187564043226314006574),(43,47834259308566),(44,931007081019835672894481784936),(46,1013429776818905245),(47,8523350638984000815243),(48,4169401059855294529563),(49,1080987068757049377),(50,14698537099),(51,1396215945881862182),(52,132506654875817),(55,12282405043),(56,136903090692231),(58,544755279439118145865691332752),(59,117661637206151),(61,12148170899),(62,12953559221),(67,1835201),(68,12685058205),(71,7084369470699201626137),(73,68010121106634755521265779),(74,76169411005186842401701920),(79,113809051181102),(81,74961702832842558534066333),(86,103371644061222677013782550),(89,8523413676186322133038),(91,1013428126610808855),(93,1121528813870129312),(94,986407080079597715),(95,50184320121860138040179832348880232454),(97,968389382498607239),(107,127003190681715),(109,623997044324469264367071379571),(110,1121519465469952033),(111,1117019166458962054),(116,554663031141388825653586690108),(117,50029926727699),(118,136901479981102),(121,1134992872366800928),(129,1400987),(140,13872514559911175979096),(141,12953559197),(142,113262583201825),(148,1835041),(151,103366039781530),(152,50029926785038),(153,108208159100003779930284070),(154,623991301078208245865556213786),(155,623989487689375270816709279792),(163,8892344067256501870625),(165,163830185680906),(167,136902151069742),(168,9150598490336756211745),(169,1040455772025577518),(171,1378131176279400466),(173,114),(174,544998782669348889),(175,123158188490785),(177,1548459),(178,11611234350),(179,11476754478),(180,68009198521700650985119776),(181,12953559213),(185,981847946524409878),(186,4462605538603907146411177665495180),(188,1548467),(190,16711942337),(191,12684992669),(192,14631010331),(193,113811265773614),(194,106114751537198),(196,1288108661419540502),(197,8892366595151250333856),(205,12953559208),(207,157232310468622),(219,1761313),(221,9298280541962410467443),(222,105563586494497),(224,11437499269896189689875),(226,127004801294382),(227,1035883995830911000),(228,981890282352754721),(229,1085487370856874160),(237,1085491219147202705),(241,6936795525814429106327),(251,31131758528153741401669642),(252,309518863618569940569451634728),(253,6936795525814429106322),(255,15571148966),(257,76171514199764863045517479),(263,75263934287734666726948897),(264,97317987409966),(266,1121502420557496353),(270,97318255845422),(273,136905372786857),(274,544997684231807009),(275,97318256042030),(278,1040455770146414638),(279,106114751766574),(281,128103306305670),(283,123709487816849),(285,623997044324473767966094024750),(289,103915459821614),(290,131945757794336),(292,8486326530504804843567),(294,810742502336348206),(295,69823804979453883109654575),(299,1121523314097201198),(300,4575067278447493840924),(306,10537361542),(307,12684951709),(310,106114483224721),(311,1035946124077326383),(313,127558852460591),(317,26391433527334),(323,8560329705972183662639),(324,1049439330035351702),(325,1040432129304059950),(326,1042420474522404676952757035030),(327,103372345069028722682322966),(328,1396163716931960857),(329,94018043166766),(333,106114684551325),(335,100617327558790),(338,508963386433069073),(339,235847391854606),(340,9298276038363789779086),(343,1441257437901750304),(344,9187564043226314096687),(347,1121523315976249390),(348,1040455773166034990),(349,9187564043225642967086),(352,113810997600303),(353,7121289988149154619537),(354,120408067366959),(356,8486326530504804917295),(358,136905372278929),(363,37783396267782815871025167),(370,1121519462181617697),(372,8301552797160063942689),(375,136355549855859),(381,8523413695980551921847),(383,563016481593196636),(402,43433863675930),(406,1008919579114192929),(407,981848498159411250),(428,932338592495321134),(429,517963990832963606),(438,1013415473569824792),(441,34759975013195857113907229),(457,123709487841433),(458,826971452515142071626267508750),(466,98967187734574),(467,9187491972435853819937),(468,175926223011872),(482,225331384385924658206408327174),(495,704545),(498,1139534415279947809),(504,41210611668883499845170837058562293792),(507,136904298725409),(510,554663031952743786334015193110),(512,123708950970510),(517,113812742193227),(520,1585390220311461920),(541,1080969475833340048),(543,9298276029016866521177),(547,104584702257691367991533587),(567,106390084357094681826557981),(570,4362567712),(583,1035933474257379361),(593,27506272508047993652527118),(595,981902380672106611),(604,981904030141407347),(612,465519862336850895076083253388),(624,126458401448087),(664,1558296054712647754),(665,34760011924706101771321366),(667,1558295504352788506),(690,1013431426891251745),(693,121510733349021),(696,123709890822301),(702,1008926176184057889),(703,1135030266232520860),(707,65894057930196371574030368),(708,10469515297),(709,856757874586225719177231654945),(738,14563614824),(748,132503030833198),(753,413),(763,123157450194977),(769,563013732679770189),(786,13577731441902855397424),(795,644050484063371290),(811,119859653066785),(816,113809185431598),(823,1135041810433212531),(827,1693419988130267224),(828,206716307144808),(829,206716307144792),(855,1121528813870022824),(858,424),(860,1441214007528095791),(863,43433863675926),(866,428),(873,218254266155014),(876,222652312666118),(879,3449143),(880,4169432579004432777248),(888,15033958433),(896,19646963250823611354791942),(897,136904298733725),(902,123155504037921),(905,4132561606655254822952),(907,432),(911,3186983),(913,3186987),(919,3547439),(921,3186995),(930,3547447),(937,8892339555959286399009),(943,3547457),(954,3318099),(956,1288077325875019802),(958,16175136989),(960,3514703),(968,3514711),(973,3514715),(974,83572547919905),(980,7969961764346053001242),(990,3449191),(1003,3449203),(1007,8043748803868984664179),(1010,132504104444049),(1012,5755947167478973161532),(1014,9298276038363789754568),(1021,846825948315760485068392259672),(1024,420),(1037,1085491218207735953),(1049,136904298438801),(1068,85772108693537),(1079,117659959230487),(1082,856730677555863171585989828686),(1095,1558295504352829451),(1105,123705863839768),(1108,1400667316559282190),(1118,8302016736099458162803),(1150,132506252083360),(1164,123709756547225),(1165,292760366205812750),(1170,69823509831548701609443443),(1185,3481959),(1186,9150666051479267770566),(1192,11142297321521979711530),(1193,1441214007527989280),(1195,2147663886),(1201,123158188458017),(1209,9150404784419448447030),(1219,3514721),(1223,53332488683552),(1233,12953419929),(1236,3099404326940615180298),(1237,3481903),(1238,3691397142),(1246,72544072590571531473723507),(1248,463901001410535438),(1250,12765849529276074516567),(1255,3514655),(1258,29319845722916825407553568),(1259,86447346507247450219020379),(1260,1013416031178588305),(1263,3416411),(1265,127008023109774),(1267,1117015865776078881),(1272,1013423729370775712),(1273,35737282281489),(1280,123155772473377),(1283,1008926173768187931),(1288,9150670554528602513606),(1292,1135030266030686301),(1298,8486484158686758821927),(1302,9150454358654194024600),(1312,13651153631026661179442),(1319,96768432914478),(1321,16175136817),(1328,9298275985029891776528),(1330,132503030603822),(1331,1117015860943790113),(1336,127008090284239),(1337,1117025214578606280),(1339,123709622509772),(1341,136904298930380),(1345,13872514559911175839769),(1349,106115020226720),(1351,9298276019114752237646),(1352,123155772538913),(1354,136905573990569),(1362,68727597850712),(1368,1121520016703504534),(1369,2147696662),(1373,123708011454488),(1375,136905372786864),(1383,1040449725517127830),(1386,131954281152545),(1397,27506272499037494252404765),(1399,13577312602188029493265),(1412,130307229155533),(1418,981868291314892833),(1419,66524815949856),(1422,238048629882912),(1427,119860660633798),(1431,1842040971433844776),(1433,26297235985448724523532298),(1472,30830486416546749686562822),(1475,1558314196654506013),(1484,1745010702),(1495,127008761258150),(1497,63779392602162),(1504,15100805213),(1512,136903762043084),(1529,1540297598853333017),(1530,1044962122311327951),(1544,1288077325875019790),(1550,12765664863547799822362),(1559,62126769430560),(1560,950359589014364275),(1564,1288055334098911249),(1567,9150593986729276547159),(1568,12618090910408166268950),(1579,12765664862997775466522),(1580,1044962122311065646),(1582,14563614836),(1588,118211392684167),(1591,11806479223652350337056),(1592,1747432393037717551),(1593,222657211752454),(1596,1819489987075645487),(1605,869293696008650897),(1616,10403111055),(1618,118211392708743),(1626,130304208887976),(1638,1612415117415727142),(1641,127008760782983),(1644,1288072927291588630),(1648,1135039611141693582),(1649,1121528813870399654),(1652,1288079524898250777),(1654,121510666264714),(1655,1859699),(1656,1049465171377447046),(1657,1035947225669755014),(1658,113259361722383),(1659,15100780697),(1664,12987070831177367224352),(1668,927847080649941007),(1675,8523413693231168536710),(1680,1080987069696835665),(1690,123708816752797),(1693,9187519004480523329683),(1694,9187577554024525258919),(1696,869298094256513184),(1710,123705796304985),(1720,1121528813870096557),(1723,9150666052578712027296),(1741,132504104575136),(1757,4362469408),(1760,93469629595694),(1777,1035951072483262497),(1790,127005875298350),(1797,1013423728565035150),(1799,103367622207080622914215958),(1801,1135039612819464334),(1807,8486430115490425069607),(1813,8486186851289478258711),(1819,1013430876934512797),(1828,170430141227046),(1832,1008919572671488015),(1842,1067448230181216398),(1860,213858702778378),(1875,136904298913952),(1877,7121217923957241544737),(1891,124528251295933721028591641),(1902,12214525975),(1905,96768433111086),(1908,13824811023),(1910,1121528812594897041),(1921,83568722632727),(1925,1499200),(1927,1080943082922696719),(1931,1288079523153321998),(1933,1080983767806246939),(1936,9298194926832661831741),(1945,14361747479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xae42a814d0065 0xc64608877119e 0x1340b38021009e 0x59415b81f10526) (w 0x87400889e319de 0x23ba010c005002e 0x178c46d87cd0c4a 0x38dc1694033852e)) (q (w 0x206201cc2370ae2 0x61455d880b19d2 0x10ec04788a2807f 0x22c47538aef007e) (w 0x178c43b89cf0f9a 0x144401c82970d8a 0x345c027803311de 0x17545d785dd0042))) (q (q (w 0xadc0f88017044e 0x594002801119de 0x21dc0888172802f 0x176c02788c10786) (w 0x33bc00281c50572 0xe9c19d89628043 0xfdc46d40338022 0x53c00940398372)) (q (w 0x40c0088021002e 0x24944de8124802f 0x90c04f800a8043 0xc11681fb03e2) (w 0x4ba01fc005002e 0x8b4133804b860a 0x13b44ea405b8006 0xda418780e9099a)))) (q (q (q (w 0x21dc015813680d7 0x4bc18384cd09da 0x15fc50c809500d6 0x34f2015c6691182) (w 0xcec015845914f6 0xb4c02f83bf0cd2 0xa5c6e0805b0672 0x7bc0058183013e)) (q (w 0x8b401084a7007e 0x14008804d0006 0x2b3a001c04f002e 0x5fc09781e31862) (w 0x861f0825703e2 0x21dc76e88a90631 0x3b8c52781f300f2 0x1e410880228057))) (q (q (w 0x98c0c78ced08ae 0x99c09782d50056 0x3544608cef045a 0x8b40f88267025e) (w 0x14008802119de 0xc004804f002e 0x1469d80108043 0x84026803119de)) (q (w 0xb2010c003009e 0x5c001802100f6 0x8613381fa8007 0x63c2a1898f11b5) (w 0x2f4428884ed00e6 0x8e0bf801109ce 0x7cc38b874500cd 0x35401188c11a2e))))) (q (q (q (q (w 0x4bc0f182d51862 0x8b401081f102fe 0xc00b800519de 0x281c0308f1a8043) (w 0x90c03c819f119e 0x1b144e788b103e2 0x139c27684108047 0x8c09781e31862)) (q (w 0x8b4010804d1432 0x261c00b800519de 0xe02780030d8a 0xda40f8816b0049) (w 0x1d7c0028cef045a 0x30c455840238e2e 0xc011812f03c6 0x8401880170022))) (q (q (w 0x19a001c04d009e 0xc24025402185aa 0x227a001c0170006 0x293c14b822f01e6) (w 0x1b144e7819f00f2 0x33bc116826503e2 0xc0a48005009a 0xcec41d4023802e)) (q (w 0x21dc0a48ab30202 0xe00880030046 0x8e0e280d71b81 0x9602086610499) (w 0xb941d387030429 0x4ba012c011004a 0x7cc13380218042 0xae1ef87170e8a)))) (q (q (q (w 0x852016c0dd02bd 0xfdc018c1a504da 0x345c0f8802b005a 0x6dc677822d004a) (w 0x4400b80230006 0xc40e44025800a 0x8b40f88265004e 0x940a4800d19de)) (q (w 0x8c00183df009a 0x960028011002e 0x9e00883390065 0x7cc1ef80890041) (w 0x33bc0db80271a2e 0xfdc0164021800a 0xce438b87450042 0x5c0118003004a))) (q (q (w 0x6f2010c011000a 0xce401082650676 0x5c0118003004a 0xe0ad80050022) (w 0x5e00282230d5d 0x8ec2fb858711b5 0xc1409782650406 0x18c415d8a6509da)) (q (w 0x1540e280170612 0x17ac677804f03fe 0x44026800302b6 0x24c0f34003800a) (w 0xd6413184c907d2 0xc8c144803702f2 0x2cc19a801f0516 0x13c3428baf02a6)))))) (q (q (q (q (q (w 0x56c7718cef18b2 0x446fe832901da 0x4ba00bc003000a 0xccc00b831d04ce) (w 0x5e001801101da 0xfa43708ea71a41 0xc8c01b835903c2 0x6f448d80fb0516)) (q (w 0x31645d785dd002e 0x56c67780b302a6 0x1e419a8f0b003e 0xe940768ee3052e) (w 0x146fe80110652 0x1e7200bc00311de 0x7c31b89631066 0x3b8c14b83351e16))) (q (q (w 0xe9400b814901da 0xc6fe80110652 0x13c0b84021800a 0x14c0108ca10516) (w 0x4419483a5002e 0x5e00280031bfa 0x3b8c00b85d903e1 0x37f4199832901da)) (q (w 0xe00280110006 0x21a002c9d711a9 0x75c0b4401183be 0x350446781a5010e) (w 0x5e43b8163009e 0x233a010ce0b010d 0xa9441240238fd2 0xcf40cd402591d6)))) (q (q (q (w 0x1608d804f000a 0x14011c02311e9 0x1b144e783690236 0xcf41614005809e) (w 0x9c0088a2c804f 0x92002c04d000a 0x3c5c41040118046 0x21540088f0f11a2)) (q (w 0x273c1b4811b10ee 0x944b940118d8a 0x317427340238c9e 0x8c19788f31182) (w 0xb5461888ef11ea 0x14008812f03c6 0xc00b804d009e 0x460ef817c800b))) (q (q (w 0x26b2011c86f0311 0x200436f83131c56 0x7c4008826c804b 0x144425c4011867e) (w 0x622013c66f152a 0xae36289cf01f6 0x9c0158ab10045 0x7c4043833d10b2)) (q (w 0x1b144e7811b02d6 0xd0401288768047 0x44011812f05aa 0x5c0268005009e) (w 0xf40cf40058006 0x1444f401192ae 0x5e4778003185e 0x5a011c2d90625))))) (q (q (q (q (w 0x1617780050026 0x4636289cf0021 0xc5a00bc3431071 0x8c58b8c711d12) (w 0x21440086df1a12 0x19ec1fd81f88047 0x1d543f083a90cf2 0x24415488b0804b)) (q (w 0x2394001801100f2 0x1340028877004f 0x255c08080168057 0x1fc166881c802f) (w 0x1ad44a18132805b 0x22c4001807903fa 0xc600180110122 0x31cc0c6856b1199))) (q (q (w 0x3c8463c81cd00da 0x36ec40e836906f6 0xd0444f89f308ea 0x40446088390376) (w 0x30440cf81f1021a 0x1b144e7801712ae 0x5e01888ed0006 0x5041f680bd0845)) (q (w 0x2e400380090466 0x32d41358e6503f6 0x384c31783bf04d2 0xb1c776845708b2) (w 0x22bc40e81f119c2 0x1e4048807f005a 0x1340018031002e 0x1e43b80050056)))) (q (q (q (w 0x123c0d581b1038d 0x7f418b4009913a 0xf7c43b80178222 0xae00188010dbe) (w 0xcfc41c8a8311d5 0x366c47681f1067a 0x1f840158009009a 0xf7c0d280050bc6)) (q (w 0xa5c4ec4005800e 0x1e4a8881f010e 0xa9400382350095 0x23bc03e86b51356) (w 0x254c44f400791ca 0x23bc015c5e30eaa 0xc43b8007005b 0x7f413d4007800a))) (q (q (w 0x1ad44d5827c8067 0xf608381c0806f 0x52c19c8251055d 0xf404586d30e4a) (w 0xcc4e0804303fa 0x1b7c2f18755000a 0x9c00188e51002 0x1c0444f4033800e)) (q (w 0xf4008808b010a 0x7f440086df05f2 0x1401380330672 0x13400188e5000e) (w 0x3c0c00a400790ee 0x17dc19b804f0316 0x69454582cf0672 0x22008c3df036e))))))) (q (q (q (q (q (q (w 0x200436f83df002e 0x1b143c880110006 0x260038877000a 0x2b2008c07d0095) (w 0x4416281110582 0x4c028401183de 0xf7c36287910022 0x240038877000a)) (q (w 0x7c2002c04d0006 0x193c012400784da 0x239c4a9889c8023 0x5e05b8086802b) (w 0x20ec04381d90725 0x2acc0808c39103e 0x1b144e787791182 0x9600180050292))) (q (q (w 0x76c006813511b1 0x5440e8839194a 0xc942f18755115e 0x1b144e780031872) (w 0xc40a48ab30202 0x273c3bc88c1004a 0xb400281490d8a 0x21dc0268003004a)) (q (w 0x8c13a8b16801b 0x560488895116e 0x93a011c275062d 0xc012c9e319a6) (w 0x36ec3a28022804f 0x246441840238e2e 0xb6237815d115a 0x91400bc017113d)))) (q (q (q (w 0x1b144e78c111182 0xc774800312ae 0xa7400888f28063 0xc2f185c11b76) (w 0xac430b88f5002e 0x304446089570006 0x4667786c5139e 0x13b40a685510f51)) (q (w 0x177402786771156 0x5e2f187e1050e 0x5c460802d10e9 0x2a3c45b80691096) (w 0x24400a87e51172 0xc4158801119ea 0x1e6c677804d001a 0x4600186c5130e))) (q (q (w 0x33bc0138f3312ad 0x23bc0158002802b 0xfcc0758b80802f 0x23041fe801d187e) (w 0x1fc010881e804f 0xc00b801500f2 0x212200ac00d0022 0x204c2428aeb03aa)) (q (w 0x10fc62040179132 0x383c421402191ae 0x9a015c8d71202 0x21446081110882) (w 0x8c00b40278116 0x9c22b8401081e 0x255c03c807f009e 0x44400a82b10b82))))) (q (q (q (q (w 0x4467780251182 0x233a00ac003001a 0x1c244ef88f5138a 0xdcc40c40179822) (w 0x115c705880b081e 0x17400b807900fe 0x230400a804f010e 0x1340018cef004a)) (q (w 0x3643b800d0022 0x32008cb2f0069 0x30bc78540159e16 0x5e4778003001a) (w 0x9fc0a482a70e59 0xb1c12d8cf5025e 0x35c418d8abf052e 0xccc0f9832903e2))) (q (q (w 0x5c0068cef19c6 0x4423a40238006 0x20ec3628987005e 0x36ec14e88f511b6) (w 0x4678588b1066a 0x20cc024813110a9 0x230440f83cb021e 0xc9406386c50f02)) (q (w 0x36c00180910d7e 0x3c2c6dd82a111ca 0x13400888b10006 0x5c00680030046) (w 0x1b6438f80be8023 0x8e14e8c7918e2 0xa02012c04d11e9 0x400c80278296)))) (q (q (q (w 0x31c63880230e46 0x4447940018532 0x9463780008033 0x36ec3af872f0032) (w 0xc4438b86bf064a 0x3400180910b82 0x3345204001802a 0x2acc4ab82d7019e)) (q (w 0x2eca00cc8010fae 0x22c2016c0c90196 0x1c4c17f40018002 0x290424683b70956) (w 0x31c43ba873302ae 0x2c7414c829d18f2 0x9a017c75f18de 0xa6463881f70e46))) (q (q (w 0x19da013c72f163a 0x290431e84d10b86 0x1ccc017828102ae 0x9c6388159008e) (w 0x1b144e7819f163a 0x1f5c2f187e10e5e 0x1c5c3af8c6f1002 0x9e3278019005a)) (q (w 0xbe04888f311ca 0x9c00c802d05ad 0xbc45788b7151e 0x400a80250d2e) (w 0x3418880030022 0xa000c0170c2e 0x294c58e4011848a 0x5438b80110bd6)))))) (q (q (q (q (q (w 0x1b6407f883a804b 0x11d447a837b18f2 0x92414f803b066a 0x67c58e80fb018e) (w 0x1b144e7800312ae 0x9d466640278e2e 0x11642ee83c31b76 0x4401380791c26)) (q (w 0x1ef40268015004a 0x403880031002 0x34044804011801a 0x240200ac8e111aa) (w 0x8c6dd4025808a 0x42408782d7033e 0x1cbc36289cf0032 0x6638b875f18de))) (q (q (w 0x8e4528119114d 0x27c2013c5c514e1 0x29dc41281cb016a 0x9c00a89f313c6) (w 0x2fd427685dd0046 0xc1f08a7105f6 0x261c677804d003e 0x562f187e10d8a)) (q (w 0x12145c38bf306d9 0x225c02783f11132 0x110400f88a5114e 0x1e6c3c8804d0b82) (w 0x2322011c0150d8a 0x644604025804a 0x210a012c0250033 0x23244138ec703b6)))) (q (q (q (w 0x23cc4f980250032 0x178c00a8023009e 0x1342e083110006 0x400b8011001a) (w 0x18fc4f98a60802b 0x11f416482d5113e 0x3294061812318d2 0x7c032868b0016)) (q (w 0x3dc0ba401984de 0x2c0378179012e 0x138428981490492 0x10f4584819f0b5e) (w 0x29cc03c83bf0872 0xaa445e87ed1422 0x643ef804d01be 0x5c00f800304de))) (q (q (w 0x20043eb86c5139e 0x340008011002a 0x6603b80de8017 0x33c4679877d0b51) (w 0x1dc02780191422 0x3400b80150016 0x2cca000c0110002 0x117c599400b8c06)) (q (w 0x111c0ac84a300ae 0x226466c84f1090a 0x342445288a1051a 0x1e444e78111112a) (w 0x3640086c50f36 0x13c4599845f0945 0x111c0488057111e 0x240445c848506b6))))) (q (q (q (q (w 0x1e444e788d711f6 0x962008c6c50f36 0xb640fa803704a2 0xa472482a30d72) (w 0x1a5c1f288dd1ca2 0x6ac0dc83a110ee 0xf7c38b87450ebe 0x111c0ac800a802b)) (q (w 0x15f432784f119b2 0x299c00e832d15aa 0x1e444e783a1036e 0x5400886c50f36) (w 0x444400828d09da 0x2802005c3df10ee 0x1c3200ac1a5000e 0x541a0829b1916))) (q (q (w 0x336200bc1a50672 0x273c0db88750302 0x1c0c00cc6c50f36 0x227c026833f002e) (w 0x41ef88770222 0x19e2011c04f0006 0x741e185d30bba 0x4432785e30fc2)) (q (w 0x21dc08881b7009a 0x35dc139402587be 0x64012829b0456 0x8c006804d11e6) (w 0x21dc08881a5009e 0x33bc001800107be 0x41d08038801b 0x7cc2ee81fe8033)))) (q (q (q (w 0x443278e490cf2 0x2c27683e511e6 0xe840278019051a 0x20043a287e1001a) (w 0x44400187170bc6 0x2e00083df10ee 0xb3c19e8a8b0029 0x360d28a011522)) (q (w 0x343f287530535 0x268c42c400d834a 0x9ca008c1a51b36 0xc2c03a85710bda) (w 0x33dc69a82cb0692 0x206c008811b0536 0x227c6cd80bb001a 0x2c00081a50006))) (q (q (w 0xc2f582728023 0xe542158530802b 0x661e68b33078a 0x64278801b14cd) (w 0x5540ac8057002a 0x12141ad87810f36 0x13c32b86c51732 0x441d0811d0122)) (q (w 0x21dc08880030016 0x3922005c00107be 0x2e643a280911c3e 0xf7c43b81110e2e) (w 0x140a480030002 0x7c378400b8016 0x56785800a8023 0x3a00cc5890001)))))))) (q (q (q (q (w 0x5400880190362 0x2005c0010016 0xcfc00b400f8252 0x14dc03c840a8023) (w 0x56362879b1732 0x41ef83c305d1 0x25141dd8b26802f 0x13c67788cf002e)) (q (w 0x4005800f07ee 0xce4003820e802f 0xa3c2d84019834a 0x4440d2833f0032) (w 0x41ef801f10ee 0xcdc19e80068033 0x52003c8351032 0x12140a680570786))) (q (q (w 0x6940d381a9000e 0xf7c00f88770222 0xac55287fa802b 0x21542d88cf709da) (w 0x1b143c88019002a 0x13402781b7034a 0x21dc088800f0016 0x41ef8017003e)) (q (w 0x4e0098000802b 0x279c2ef804d00b1 0x1f846f180630026 0x400a81b70bc6) (w 0x13b45e0858a8027 0x1e6c3c881a50b62 0x4c46783df0d8a 0x2352009c04f0002)))) (q (q (q (w 0x233446888cb044a 0x12bc2a789a8802f 0xd6c60e8c5707e6 0x4400e8021002e) (w 0x134362879b0f22 0x4445cc8085036e 0x461ef801f10ee 0x6945128291000d)) (q (w 0x1e00f887707be 0x1c1ad8d5d1839 0x5245cc807f0022 0x7c43b80050222) (w 0x1c5c3cd87450026 0xc02780150d8a 0x110400083df034a 0x15a40a840038016))) (q (q (w 0x51c1fb85af037a 0xc00081a5001e 0x2ec05140058016 0x22003c1a5036e) (w 0x2c5429980070292 0x150c2b28eab19ee 0x16bc08882cb09da 0x21dc47e85b11036)) (q (w 0x1400f8d9b001a 0xf7c0d2800b0006 0x15b0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h31 h53 h55 h59 h61 h79 h92 h95 h104 h117 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,Z937,(R u98 Z1827 98),Z2753⟩,⟨⟨(R u15 Z309 15),Z4053,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1155 u31 31) u55 55),Z2067,(R u92 Z3112 92)⟩,⟨⟨(R u15 Z518 15),Z4167,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1306 18),Z2240,Z3445⟩,⟨Z694,Z1519,Z2379,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R (R Z1901 u97 97) u117 117),(R Z2881 u55 55)⟩,⟨⟨Z345,Z4075,Z345,Z345⟩,Z1190,(R Z2112 u97 97),(R Z3199 u61 61)⟩,⟨Z554,Z1381,Z2267,Z3500⟩,⟨(R (R u15 Z749 15) u31 31),Z1606,Z2458,Z3745⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3938,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1052,Z1958,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z406,(R (R Z4119 u53 53) u117 117),Z406,Z406⟩,Z1218,(R u98 Z2154 98),(R u63 Z3270 63)⟩,⟨Z609,(R u92 Z1439 92),(R Z2324 u111 111),Z3577⟩,⟨Z791,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2594,Z3794⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4029 u53 53) u117 117),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1113 82),Z2016,Z2994⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1251,Z2205,Z3335⟩,⟨Z643,(R u125 Z1482 125),Z2355,Z3620⟩,⟨(R Z824 u79 79),Z1789,Z2655,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3895,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,(R u98 Z1840 98),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z316,Z4059,Z316,Z316⟩,Z1167,Z2080,(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u15 Z525 15),(R u92 (R u82 Z1325 82) 92),Z2250,Z3462⟩,⟨Z719,Z1529,(R u63 (R u15 Z2392 15) 63),Z3704⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R u34 Z1910 34),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z351 u79 79),Z4103,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1199,(R u34 Z2119 34),(R u125 Z3209 125)⟩,⟨(R Z561 u79 79),(R u92 Z1424 92),Z2276,Z3536⟩,⟨(R u15 Z779 15),(R (R Z1629 u28 28) u31 31),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3946,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1074 u81 81) u117 117),(R Z1979 u55 55),(R u125 Z2957 125)⟩,⟨⟨(R u1 Z420 1),Z4123,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1225,(R u98 Z2161 98),(R u63 Z3274 63)⟩,⟨Z618,(R u92 Z1444 92),Z2332,Z3591⟩,⟨Z796,Z1754,(R (R Z2620 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨Z281,Z4034,Z281,Z281⟩,(R u82 Z1120 82),Z2021,Z3007⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,(R Z1260 u17 17),(R (R Z2221 u111 111) u123 123),Z3375⟩,⟨Z653,Z1500,Z2359,Z3637⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),(R Z2670 u50 50),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,Z962,Z1854,Z2799⟩,⟨⟨(R u15 Z320 15),Z4063,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1179 u95 95) u119 119),Z2091,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u15 Z531 15),Z1341,Z2255,Z3467⟩,⟨Z723,Z1538,(R u63 Z2399 63),Z3722⟩⟩,⟨⟨⟨Z159,Z3928,Z159,Z159⟩,(R u92 (R u82 Z1011 82) 92),(R u34 Z1924 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z378,(R (R Z4109 u53 53) u117 117),Z378,Z378⟩,Z1210,(R u34 Z2131 34),(R Z3229 u128 128)⟩,⟨Z569,(R u92 Z1428 92),(R Z2297 u61 61),Z3546⟩,⟨(R u15 Z783 15),(R u92 Z1644 92),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3952,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),Z1997,Z2968⟩,⟨⟨(R u1 Z426 1),Z4129,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1231,Z2174,Z3320⟩,⟨Z628,Z1453,Z2339,Z3602⟩,⟨Z816,(R Z1769 u33 33),Z2636,Z3830⟩⟩,⟨⟨⟨Z289,Z4040,Z289,Z289⟩,Z1130,Z2028,(R Z3017 u114 114)⟩,⟨⟨Z491,(R (R Z4159 u53 53) u117 117),Z491,Z491⟩,Z1277,Z2226,Z3399⟩,⟨(R Z666 u79 79),Z1504,Z2368,Z3644⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),Z2681,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z967 u81 81),Z1880,Z2872⟩,⟨⟨Z332,Z4069,Z332,Z332⟩,Z1184,Z2102,Z3195⟩,⟨Z542,(R (R Z1367 u31 31) u59 59),Z2259,Z3493⟩,⟨(R u15 Z735 15),Z1542,Z2446,Z3735⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3934,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1037,(R u98 Z1948 98),Z2932⟩,⟨⟨(R Z402 u104 104),Z4113,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1214,(R u98 Z2145 98),(R u63 Z3266 63)⟩,⟨(R u92 Z594 92),(R u92 Z1433 92),(R u125 Z2308 125),Z3561⟩,⟨(R u15 Z787 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3774⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3958,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1095 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2978⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1239,(R Z2195 u59 59),Z3325⟩,⟨(R u15 Z633 15),(R (R Z1470 u31 31) u61 61),Z2344,Z3616⟩,⟨Z820,Z1778,(R (R Z2645 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨Z300,Z4046,Z300,Z300⟩,(R Z1150 u31 31),Z2033,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨(R Z511 u66 66),Z4163,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1288,Z2231,Z3432⟩,⟨Z671,Z1512,Z2374,Z3668⟩,⟨Z926,(R u34 Z1812 34),Z2692,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3884,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z940 u17 17),(R u98 Z1828 98),Z2767⟩,⟨⟨Z310,Z4054,Z310,Z310⟩,Z1156,Z2070,(R u92 Z3113 92)⟩,⟨(R u15 Z519 15),(R u18 Z1308 18),Z2241,Z3452⟩,⟨Z695,Z1525,Z2380,Z3688⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3915,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R (R Z1903 u97 97) u117 117),(R Z2883 u55 55)⟩,⟨⟨(R Z347 u79 79),Z4076,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1191,(R Z2114 u97 97),(R Z3200 u61 61)⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),Z2268,Z3517⟩,⟨(R (R u15 Z750 15) u31 31),Z1620,Z2459,Z3749⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3939,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1063,Z1962,(R u125 Z2944 125)⟩,⟨⟨(R u1 Z411 1),Z4120,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,(R u98 Z2157 98),(R u63 Z3271 63)⟩,⟨(R u92 Z610 92),(R u92 Z1440 92),Z2329,Z3578⟩,⟨Z792,Z1746,Z2598,Z3800⟩⟩,⟨⟨⟨Z275,Z4030,Z275,Z275⟩,(R u82 Z1114 82),Z2017,Z2995⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,Z2211,Z3337⟩,⟨Z650,(R u125 Z1491 125),Z2356,Z3632⟩,⟨(R Z825 u79 79),Z1790,Z2656,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3896,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z952,(R u98 Z1841 98),Z2793⟩,⟨⟨(R u15 Z317 15),(R (R Z4060 u53 53) u117 117),(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1176 u95 95),Z2083,(R u127 (R u125 Z3153 125) 127)⟩,⟨Z528,(R u92 (R u82 Z1328 82) 92),Z2252,Z3463⟩,⟨Z720,Z1530,(R u63 Z2394 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 (R u82 Z1007 82) 92),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z353,Z4104,Z353,Z353⟩,Z1200,(R u34 Z2122 34),(R u125 Z3211 125)⟩,⟨(R Z563 u79 79),(R u92 Z1425 92),Z2283,Z3540⟩,⟨(R u15 Z780 15),(R Z1630 u31 31),(R (R Z2483 u104 104) u111 111),Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3949,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1075 u81 81) u117 117),(R Z1982 u55 55),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4124,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1226,(R u98 Z2163 98),Z3317⟩,⟨(R u15 Z621 15),(R u92 Z1446 92),Z2333,Z3593⟩,⟨Z797,Z1763,Z2623,Z3823⟩⟩,⟨⟨⟨Z283,Z4035,Z283,Z283⟩,(R u82 Z1121 82),Z2025,(R Z3013 u114 114)⟩,⟨⟨(R Z484 u2 2),Z4156,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3382⟩,⟨Z654,Z1501,Z2362,Z3639⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),Z2678,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3903,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,Z1867,(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z323,Z4064,Z323,Z323⟩,(R (R Z1180 u95 95) u119 119),Z2093,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z532,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2256,Z3488⟩,⟨(R u15 Z725 15),Z1539,(R u63 (R u15 Z2401 15) 63),Z3724⟩⟩,⟨⟨⟨Z172,Z3929,Z172,Z172⟩,(R u82 Z1012 82),(R u98 Z1936 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z384,Z4110,Z384,Z384⟩,Z1211,(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨Z574,(R u92 Z1429 92),(R Z2299 u61 61),Z3553⟩,⟨(R u15 Z784 15),(R u92 Z1649 92),(R (R Z2487 u104 104) u128 128),Z3764⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3955,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2969⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1234,Z2179,Z3321⟩,⟨(R u15 Z630 15),Z1455,Z2341,Z3613⟩,⟨Z817,(R Z1770 u33 33),(R (R Z2641 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨Z293,Z4041,Z293,Z293⟩,Z1132,Z2029,Z3071⟩,⟨⟨Z492,(R (R Z4160 u53 53) u117 117),Z492,Z492⟩,(R Z1282 u81 81),Z2228,Z3412⟩,⟨(R Z667 u79 79),Z1506,Z2369,Z3651⟩,⟨Z917,(R u34 Z1801 34),Z2682,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,Z1882,Z2875⟩,⟨⟨Z333,Z4070,Z333,Z333⟩,Z1186,Z2103,Z3196⟩,⟨Z546,(R u92 Z1369 92),Z2261,Z3495⟩,⟨(R (R u15 Z745 15) u31 31),Z1545,Z2448,Z3739⟩⟩,⟨⟨⟨Z194,(R (R Z3935 u53 53) u117 117),Z194,Z194⟩,(R (R Z1046 u17 17) u53 53),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z403 u104 104),Z4114,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1215,(R u98 Z2148 98),(R u63 Z3267 63)⟩,⟨(R u92 Z597 92),(R u92 Z1436 92),Z2309,Z3572⟩,⟨Z788,(R u98 Z1735 98),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3784⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3959,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),(R Z2989 u50 50)⟩,⟨⟨(R u65 Z446 65),(R (R Z4136 u53 53) u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1242,(R Z2196 u59 59),Z3327⟩,⟨(R u15 Z634 15),(R (R Z1471 u31 31) u61 61),Z2345,Z3617⟩,⟨Z821,Z1779,(R (R Z2646 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4048,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1151 u31 31) u55 55),Z2034,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R u18 Z1293 18),Z2233,Z3434⟩,⟨Z674,Z1513,Z2375,Z3670⟩,⟨Z934,(R u34 Z1813 34),(R Z2696 u114 114),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u17 17),(R u98 Z1829 98),Z2768⟩,⟨⟨(R u15 Z314 15),Z4055,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1158,Z2076,(R u92 Z3117 92)⟩,⟨Z522,(R u92 (R u82 Z1316 82) 92),Z2242,Z3458⟩,⟨Z715,Z1527,(R u63 Z2385 63),Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3916,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 (R u82 Z998 82) 92),Z1905,(R Z2884 u55 55)⟩,⟨⟨(R Z348 u79 79),Z4077,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1192,(R Z2115 u97 97),(R Z3201 u61 61)⟩,⟨(R Z559 u79 79),(R u92 Z1421 92),Z2273,Z3521⟩,⟨Z777,(R (R Z1627 u28 28) u31 31),Z2460,Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3944,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1071 u81 81) u117 117),Z1965,(R u125 Z2955 125)⟩,⟨⟨(R u1 Z414 1),Z4121,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1223,(R u98 Z2158 98),(R u63 Z3272 63)⟩,⟨(R u92 Z611 92),(R u92 Z1441 92),Z2330,Z3579⟩,⟨Z793,Z1751,(R (R Z2615 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨Z276,Z4032,Z276,Z276⟩,(R u82 Z1115 82),Z2019,Z3003⟩,⟨⟨Z455,(R (R Z4153 u53 53) u117 117),Z455,Z455⟩,(R Z1256 u17 17),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨Z651,(R u125 Z1493 125),Z2357,Z3633⟩,⟨(R Z826 u79 79),Z1791,Z2664,Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z960,(R Z1850 u104 104),Z2794⟩,⟨⟨(R u15 Z318 15),Z4061,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1177 u95 95) u119 119),(R Z2086 u33 33),(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u15 Z529 15),(R u92 (R u82 Z1329 82) 92),Z2253,Z3464⟩,⟨Z721,Z1532,(R u63 Z2396 63),Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R u34 Z1917 34),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z363,Z4105,Z363,Z363⟩,Z1202,(R u34 Z2126 34),(R u125 Z3212 125)⟩,⟨(R Z564 u79 79),(R u92 Z1426 92),Z2285,Z3542⟩,⟨(R u15 Z781 15),(R (R Z1631 u28 28) u31 31),(R (R Z2484 u111 111) u128 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3950,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,(R Z1983 u55 55),Z2965⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,Z2166,Z3318⟩,⟨(R u15 Z622 15),Z1447,Z2335,Z3595⟩,⟨Z814,Z1764,Z2624,Z3826⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,Z1126,Z2026,(R Z3015 u114 114)⟩,⟨⟨Z486,Z4157,Z486,Z486⟩,Z1267,Z2223,Z3385⟩,⟨Z663,Z1502,Z2364,Z3641⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),Z2679,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3906,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z964 u81 81),(R (R Z1875 u33 33) u53 53),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z329,Z4067,Z329,Z329⟩,(R (R Z1181 u95 95) u119 119),Z2094,(R u125 (R Z3175 u117 117) 125)⟩,⟨Z536,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2257,Z3489⟩,⟨(R u15 Z726 15),Z1540,(R u63 (R u15 Z2402 15) 63),Z3726⟩⟩,⟨⟨⟨Z185,Z3930,Z185,Z185⟩,Z1023,(R u98 Z1937 98),Z2912⟩,⟨⟨Z387,Z4111,Z387,Z387⟩,Z1212,(R u34 Z2135 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z588 u28 28),(R u92 Z1430 92),(R Z2300 u61 61),Z3559⟩,⟨(R u15 Z785 15),(R (R Z1656 u95 95) u128 128),Z2488,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3956 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R (R Z2006 u104 104) u111 111),Z2971⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R Z2191 u59 59),Z3323⟩,⟨(R u15 Z631 15),Z1464,Z2342,Z3614⟩,⟨Z818,(R Z1772 u33 33),(R (R Z2642 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1135,Z2030,Z3085⟩,⟨⟨Z498,(R (R Z4161 u53 53) u117 117),Z498,Z498⟩,(R Z1285 u81 81),Z2229,Z3417⟩,⟨(R Z668 u79 79),Z1508,Z2370,Z3654⟩,⟨Z922,(R u34 Z1810 34),Z2690,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3912,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z971 18),Z1887,Z2878⟩,⟨⟨Z336,Z4073,Z336,Z336⟩,Z1187,Z2106,Z3197⟩,⟨Z547,(R u92 Z1370 92),Z2262,Z3496⟩,⟨(R (R u15 Z747 15) u31 31),Z1546,Z2453,Z3741⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3936,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1048 u17 17) u53 53),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z404 u104 104),Z4115,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1216,(R u98 Z2151 98),(R u63 Z3268 63)⟩,⟨(R u92 Z607 92),(R u92 Z1437 92),(R u125 Z2310 125),Z3574⟩,⟨Z789,(R u98 Z1736 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3787⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3960,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),Z2013,(R Z2990 u50 50)⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,Z2198,Z3328⟩,⟨Z637,(R (R Z1473 u31 31) u61 61),Z2349,Z3618⟩,⟨Z822,Z1780,Z2647,Z3849⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4049,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1153 u31 31) u55 55),Z2064,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨(R u15 Z513 15),Z4165,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1297 18),Z2235,Z3437⟩,⟨Z675,Z1515,Z2376,Z3680⟩,⟨Z935,(R u34 Z1815 34),(R Z2697 u114 114),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u98 Z1839 98),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u15 Z315 15),Z4056,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1161,Z2077,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z524 15),(R u82 Z1322 82),Z2247,Z3460⟩,⟨Z718,Z1528,(R u63 Z2390 63),Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3917,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R u34 Z1906 34),Z2898⟩,⟨⟨(R Z350 u79 79),Z4078,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1197,(R Z2116 u97 97),(R u125 Z3208 125)⟩,⟨(R Z560 u79 79),(R u92 Z1423 92),Z2275,Z3524⟩,⟨(R u15 Z778 15),(R (R Z1628 u28 28) u31 31),Z2474,Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3945,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1072 u81 81) u117 117),Z1971,(R u125 Z2956 125)⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,(R u98 Z2160 98),(R u63 Z3273 63)⟩,⟨Z613,(R u92 Z1442 92),Z2331,Z3589⟩,⟨Z795,Z1752,(R (R Z2619 u55 55) u59 59),Z3814⟩⟩,⟨⟨⟨Z277,Z4033,Z277,Z277⟩,(R u82 Z1119 82),Z2020,Z3004⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,(R Z1259 u17 17),(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨Z652,(R Z1494 u95 95),Z2358,Z3635⟩,⟨(R Z828 u79 79),Z1792,Z2665,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3901,(R u1 Z89 1),(R u1 Z89 1)⟩,Z961,Z1852,Z2795⟩,⟨⟨Z319,Z4062,Z319,Z319⟩,(R Z1178 u119 119),(R Z2088 u33 33),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u15 Z530 15),(R u82 Z1331 82),Z2254,Z3465⟩,⟨Z722,Z1534,(R u63 (R u15 Z2398 15) 63),Z3719⟩⟩,⟨⟨⟨Z139,Z3925,Z139,Z139⟩,(R u92 (R u82 Z1010 82) 92),(R u34 Z1922 34),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z377,Z4108,Z377,Z377⟩,Z1205,(R u34 Z2128 34),Z3220⟩,⟨Z565,(R u92 Z1427 92),Z2294,Z3543⟩,⟨(R u15 Z782 15),(R u92 Z1643 92),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3951,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),(R Z1984 u55 55),Z2966⟩,⟨⟨(R u1 Z424 1),(R (R Z4128 u53 53) u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1228,Z2170,Z3319⟩,⟨Z625,Z1452,Z2337,Z3596⟩,⟨Z815,Z1766,Z2630,Z3829⟩⟩,⟨⟨⟨Z288,Z4039,Z288,Z288⟩,Z1129,Z2027,(R Z3016 u114 114)⟩,⟨⟨Z488,(R (R Z4158 u53 53) u117 117),Z488,Z488⟩,Z1273,Z2224,Z3395⟩,⟨Z664,Z1503,Z2367,Z3642⟩,⟨(R u82 Z910 82),Z1799,Z2680,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z966 u81 81),(R (R Z1877 u33 33) u53 53),Z2859⟩,⟨⟨Z330,Z4068,Z330,Z330⟩,Z1182,Z2100,Z3177⟩,⟨Z541,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2258,Z3491⟩,⟨(R u15 Z729 15),Z1541,Z2435,Z3733⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3931,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1025,(R u98 Z1938 98),Z2922⟩,⟨⟨(R Z401 u104 104),Z4112,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1213,(R u34 Z2137 34),(R u63 Z3265 63)⟩,⟨(R Z590 u28 28),(R u92 Z1432 92),(R Z2302 u61 61),Z3560⟩,⟨(R u15 Z786 15),(R u34 Z1723 34),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3773⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3957,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2977⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1236,(R Z2193 u59 59),Z3324⟩,⟨(R u15 Z632 15),(R (R Z1469 u31 31) u61 61),Z2343,Z3615⟩,⟨Z819,Z1777,(R Z2644 u123 123),Z3837⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4045 u53 53) u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1141,Z2031,(R Z3092 u59 59)⟩,⟨⟨(R Z509 u66 66),Z4162,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1286 u81 81),Z2230,Z3424⟩,⟨(R Z670 u79 79),Z1510,Z2371,Z3661⟩,⟨Z924,(R u34 Z1811 34),Z2691,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3913 u53 53) u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),Z1893,(R Z2880 u55 55)⟩,⟨⟨Z342,(R (R Z4074 u53 53) u117 117),Z342,Z342⟩,Z1189,(R Z2111 u97 97),(R Z3198 u61 61)⟩,⟨Z548,(R u92 Z1375 92),Z2266,Z3498⟩,⟨(R (R u15 Z748 15) u31 31),Z1551,Z2456,Z3742⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3937,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1051,(R Z1955 u104 104),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z405 u104 104),Z4118,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1217,(R u98 Z2152 98),(R u63 Z3269 63)⟩,⟨(R u92 Z608 92),(R u92 Z1438 92),(R u125 Z2319 125),Z3575⟩,⟨Z790,(R u98 Z1739 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3789⟩⟩,⟨⟨⟨Z244,Z4019,Z244,Z244⟩,(R u82 Z1109 82),Z2014,Z2992⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,Z2200,Z3333⟩,⟨Z638,(R u125 Z1480 125),Z2354,Z3619⟩,⟨Z823,Z1781,Z2652,Z3854⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4050,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1154 u31 31) u55 55),Z2065,Z3111⟩,⟨⟨(R u15 Z517 15),Z4166,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1305 18),Z2236,Z3439⟩,⟨Z679,Z1516,Z2378,Z3684⟩,⟨Z936,Z1824,(R Z2699 u114 114),Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
