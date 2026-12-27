import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 90119) (lf 101717107974297) (lf 1925227) (lf 128658296356966)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 3195139) (lf 47832447000599)) (node (lf 127005875314855) (lf 1513254010252525640) (lf 3293509) (lf 127005875314855)) (node (lf 1450033) (lf 12765570287955625000986) (lf 1687630) (lf 1450033))) (node (node (lf 13355835527) (lf 1548349) (lf 15906726093) (lf 13355835527)) (node (lf 972878685320454280) (lf 14564270217) (lf 3211543) (lf 972878685320454280)) (node (lf 15637749927) (lf 133605092925651) (lf 3359067) (lf 15637749927)) (node (lf 102816485367955) (lf 761933) (lf 100066027552796) (lf 102816485367955))) (node (node (lf 43432789794827) (lf 516127) (lf 1666395641519685682) (lf 43432789794827)) (node (lf 86441664369572614550798350) (lf 1053955576194228362) (lf 3162407) (lf 86441664369572614550798350)) (node (lf 129205167055019) (lf 14832804051) (lf 3391851) (lf 129205167055019)) (node (lf 12416622771) (lf 6376054815) (lf 100067235512366) (lf 12416622771))) (node (node (lf 1812127763) (lf 14228750536) (lf 7852466233) (lf 1812127763)) (node (lf 1417385) (lf 44535523139599) (lf 3424567) (lf 1417385)) (node (lf 12685025453) (lf 14430126278) (lf 3375485) (lf 12685025453)) (node (lf 101717107957927) (lf 1612345848116297766) (lf 119859250413626) (lf 101717107957927)))) (node (node (node (lf 1204363) (lf 1531963) (lf 1630361895557480490) (lf 1204363)) (node (lf 47830836371463) (lf 7047028807) (lf 3293443) (lf 47830836371463)) (node (lf 127005875298439) (lf 1728595) (lf 3342663) (lf 127005875298439)) (node (lf 11879702701) (lf 120960977617098) (lf 1917034) (lf 11879702701))) (node (node (lf 1138699) (lf 499771) (lf 130307833036972) (lf 1138699)) (node (lf 50029859659795) (lf 58829979639883) (lf 3244315) (lf 50029859659795)) (node (lf 58827026571307) (lf 133605361377491) (lf 3318163) (lf 58827026571307)) (node (lf 133602945163411) (lf 121510666338508) (lf 126454307012636) (lf 133602945163411))) (node (node (lf 9961593105863866925062) (lf 4228243487) (lf 134156727894194) (lf 9961593105863866925062)) (node (lf 1302670) (lf 5436448843) (lf 3244331) (lf 1302670)) (node (lf 1053937981860438154) (lf 14564368533) (lf 3285391) (lf 1053937981860438154)) (node (lf 12685090997) (lf 1585318752055590944) (lf 119858445107246) (lf 12685090997))) (node (node (lf 5570256915) (lf 56630151012359) (lf 206715971371064) (lf 5570256915)) (node (lf 1368103) (lf 12322848423588720590862) (lf 3506491) (lf 1368103)) (node (lf 26941189349391) (lf 729175) (lf 3383707) (lf 26941189349391)) (node (lf 12282380454) (lf 127008828350631) (lf 117661569302606) (lf 12282380454)))) (node (node (node (lf 2617319431) (lf 11584834534455804051482) (lf 129758144512170) (lf 2617319431)) (node (lf 84628054252200188107210772) (lf 7047159881) (lf 3482023) (lf 84628054252200188107210772)) (node (lf 1384489) (lf 63228026216531) (lf 3490127) (lf 1384489)) (node (lf 63225878470707) (lf 14698561738) (lf 100065759117336) (lf 63225878470707))) (node (node (lf 2885902347) (lf 499757) (lf 1908945) (lf 2885902347)) (node (lf 50031738707987) (lf 129206509478091) (lf 3490079) (lf 50031738707987)) (node (lf 10994736874783114616842) (lf 981902380739747986) (lf 3490145) (lf 10994736874783114616842)) (node (lf 1482805) (lf 778331) (lf 100066161770526) (lf 1482805))) (node (node (lf 96217938911367) (lf 1441185969646010400) (lf 958579) (lf 96217938911367)) (node (lf 2214846489) (lf 7315628109) (lf 3522863) (lf 2214846489)) (node (lf 4094009387) (lf 48934106587159) (lf 3424627) (lf 4094009387)) (node (lf 16443220149) (lf 194620672491619) (lf 102266795671606) (lf 16443220149))) (node (node (lf 115460667506835) (lf 127007486189767) (lf 208914994790492) (lf 115460667506835)) (node (lf 56628003266567) (lf 113813078204559) (lf 3408193) (lf 56628003266567)) (node (lf 11142112670088899641358) (lf 729161) (lf 3506559) (lf 11142112670088899641358)) (node (lf 3825655849) (lf 127008761233574) (lf 133054732320846) (lf 3825655849)))) (node (node (node (lf 2617434119) (lf 103366643826858) (lf 1941613) (lf 2617434119)) (node (lf 119309428072601) (lf 15638012103) (lf 3162383) (lf 119309428072601)) (node (lf 7046832169) (lf 12470404365078758055954) (lf 3359063) (lf 7046832169)) (node (lf 11289920813158069854226) (lf 761947) (lf 119856968712216) (lf 11289920813158069854226))) (node (node (lf 13624500363) (lf 103915929829532) (lf 1990771) (lf 13624500363)) (node (lf 121508719730837) (lf 120410416439435) (lf 3227941) (lf 121508719730837)) (node (lf 129204361732267) (lf 6241820755) (lf 3424615) (lf 129204361732267)) (node (lf 4094107701) (lf 6376087639) (lf 119857371365406) (lf 4094107701))) (node (node (lf 927828394254614662) (lf 178126521466952) (lf 958517) (lf 927828394254614662)) (node (lf 88521357631641) (lf 14832771277) (lf 3309875) (lf 88521357631641)) (node (lf 7315365933) (lf 12617996332616565440534) (lf 3449251) (lf 7315365933)) (node (lf 11437260579666835947558) (lf 16242262243) (lf 126456051843126) (lf 11437260579666835947558))) (node (node (lf 17044108140563) (lf 118211393151111) (lf 778303) (lf 17044108140563)) (node (lf 100617059377319) (lf 113813011087502) (lf 3547567) (lf 100617059377319)) (node (lf 96768768688294) (lf 119311374647496) (lf 1294366) (lf 96768768688294)) (node (lf 466997) (lf 1621353597059530792) (lf 133055269191766) (lf 466997))))) (node (node (node (node (lf 141838208024582) (lf 101717107875993) (lf 58830516477995) (lf 133056342933606)) (node (lf 30238650327059) (lf 1035945575462789254) (lf 3227907) (lf 30238650327059)) (node (lf 100617059360903) (lf 14027448525) (lf 3342661) (lf 100617059360903)) (node (lf 3288719405) (lf 12765570287955624935450) (lf 1753174) (lf 3288719405))) (node (node (lf 13356032135) (lf 4094124085) (lf 15906726061) (lf 13356032135)) (node (lf 50029859676187) (lf 1663051) (lf 3375385) (lf 50029859676187)) (node (lf 12416589993) (lf 118211795902611) (lf 3391835) (lf 12416589993)) (node (lf 133603213615283) (lf 761885) (lf 113260167282716) (lf 133603213615283))) (node (node (lf 25840603750407) (lf 4228341791) (lf 1666395090623021106) (lf 25840603750407)) (node (lf 86441664369572614550765582) (lf 1053962173263995018) (lf 3211559) (lf 86441664369572614550765582)) (node (lf 129204361715851) (lf 16443416787) (lf 3457387) (lf 129204361715851)) (node (lf 12685058227) (lf 6375989279) (lf 102266258800686) (lf 12685058227))) (node (node (lf 3422740499) (lf 1630279) (lf 7047159865) (lf 3422740499)) (node (lf 1482921) (lf 44535523106831) (lf 3506487) (lf 1482921)) (node (lf 15906349229) (lf 1777753) (lf 3391869) (lf 15906349229)) (node (lf 101167352135846) (lf 1612345848116068390) (lf 126456320278586) (lf 101167352135846)))) (node (node (node (lf 9799024774) (lf 33539064422427) (lf 130307900334251) (lf 9799024774)) (node (lf 47832447049751) (lf 5973352521) (lf 3326211) (lf 47832447049751)) (node (lf 819750800968704134) (lf 50033618231379) (lf 3293515) (lf 819750800968704134)) (node (lf 11879702697) (lf 120960977617098) (lf 1982578) (lf 11879702697))) (node (node (lf 1812062219) (lf 4094124077) (lf 1941737) (lf 1812062219)) (node (lf 32437673615371) (lf 50033081278475) (lf 3359007) (lf 32437673615371)) (node (lf 58827831894059) (lf 120410953375891) (lf 3375457) (lf 58827831894059)) (node (lf 133603213598867) (lf 121510666338460) (lf 128653330300956) (lf 133603213598867))) (node (node (lf 96217938911371) (lf 4228358201) (lf 134156727763122) (lf 96217938911371)) (node (lf 1318945) (lf 6241755211) (lf 3309867) (lf 1318945)) (node (lf 1053944578930204810) (lf 16443482325) (lf 3482023) (lf 1053944578930204810)) (node (lf 12416622741) (lf 1585318751787155488) (lf 126455514972206) (lf 12416622741))) (node (node (lf 5570453523) (lf 56630687883271) (lf 206715166064696) (lf 5570453523)) (node (lf 56628003282983) (lf 12322848423038629232654) (lf 3522875) (lf 56628003282983)) (node (lf 26941189316623) (lf 5973401625) (lf 3408255) (lf 26941189316623)) (node (lf 1515577) (lf 127558852821190) (lf 119860592590926) (lf 1515577)))) (node (node (node (lf 1543626759) (lf 11584834534455803985946) (lf 1062978719843958954) (lf 1543626759)) (node (lf 84628054252200188107210760) (lf 7047028745) (lf 3514795) (lf 84628054252200188107210760)) (node (lf 3288670247) (lf 50033618214931) (lf 3260753) (lf 3288670247)) (node (lf 63225610002451) (lf 1810525) (lf 102264782405656) (lf 63225610002451))) (node (node (lf 5033385995) (lf 499741) (lf 1908913) (lf 5033385995)) (node (lf 85232590957988797898440714) (lf 113813212455051) (lf 3522847) (lf 85232590957988797898440714)) (node (lf 10994736881380184383498) (lf 1089988771796639890) (lf 3514795) (lf 10994736881380184383498)) (node (lf 3825639475) (lf 778327) (lf 102265185058846) (lf 3825639475))) (node (node (lf 113810124955783) (lf 1441185969645944864) (lf 7852679253) (lf 113810124955783)) (node (lf 270367) (lf 14027432139) (lf 3211569) (lf 270367)) (node (lf 7315234859) (lf 12617996333166656897094) (lf 3252619) (lf 7315234859)) (node (lf 1499191) (lf 133606435250403) (lf 113261912113206) (lf 1499191))) (node (node (lf 10182981059645553156114) (lf 113812943986823) (lf 208914994790460) (lf 10182981059645553156114)) (node (lf 56628540137479) (lf 114363102478534) (lf 3440961) (lf 56628540137479)) (node (lf 11142112669538808283150) (lf 729113) (lf 3539327) (lf 11142112669538808283150)) (node (lf 3825655833) (lf 1908841) (lf 119861129461846) (lf 3825655833)))) (node (node (node (lf 4764917767) (lf 12617998514) (lf 7315742797) (lf 4764917767)) (node (lf 828750302635262088) (lf 14564335817) (lf 3244303) (lf 828750302635262088)) (node (lf 7046897705) (lf 12470512451469814947858) (lf 3424599) (lf 7046897705)) (node (lf 11289920815357093109778) (lf 6241869853) (lf 126454038577176) (lf 11289920815357093109778))) (node (node (lf 94568470126730) (lf 516155) (lf 64329148424243) (lf 94568470126730)) (node (lf 1302559) (lf 129206509461643) (lf 3260709) (lf 1302559)) (node (lf 102815948431499) (lf 6241820693) (lf 3457383) (lf 102815948431499)) (node (lf 7852204085) (lf 6376087631) (lf 126454441230366) (lf 7852204085))) (node (node (lf 927837190347636870) (lf 1679561) (lf 16443408564) (lf 927837190347636870)) (node (lf 10805821596) (lf 15906611405) (lf 3326259) (lf 10805821596)) (node (lf 11879686315) (lf 118761685926086) (lf 3506553) (lf 11879686315)) (node (lf 11437260579666835947542) (lf 1892455) (lf 128655075131446) (lf 11437260579666835947542))) (node (node (lf 30238247673875) (lf 127007486173319) (lf 25636356158) (lf 30238247673875)) (node (lf 96218610196615) (lf 1712209) (lf 3178821) (lf 96218610196615)) (node (lf 96768768688270) (lf 119311240331416) (lf 1425454) (lf 96768768688270)) (node (lf 3825541145) (lf 15638257865) (lf 126458467762266) (lf 3825541145))))) (node (node (node (node (lf 1138823) (lf 101717040857256) (lf 1630362445917470794) (lf 133056611369066)) (node (lf 47830836371475) (lf 5436416071) (lf 3260675) (lf 47830836371475)) (node (lf 127005875364007) (lf 14027448521) (lf 3162439) (lf 127005875364007)) (node (lf 3288719401) (lf 12765570287405265141786) (lf 1785946) (lf 3288719401))) (node (node (lf 92919001325703) (lf 4094124077) (lf 130307900154029) (lf 92919001325703)) (node (lf 50031738724379) (lf 50033081294923) (lf 3490073) (lf 50031738724379)) (node (lf 15637881001) (lf 133605361361107) (lf 3490139) (lf 15637881001)) (node (lf 102816619585683) (lf 121510733455517) (lf 117658213859356) (lf 102816619585683))) (node (node (lf 43432789794823) (lf 4228309039) (lf 133605898215603) (lf 43432789794823)) (node (lf 1310879) (lf 1053962173398212746) (lf 3309863) (lf 1310879)) (node (lf 129205167022219) (lf 14832836821) (lf 3244397) (lf 129205167022219)) (node (lf 12148170901) (lf 1585318752055656528) (lf 113261375242286) (lf 12148170901))) (node (node (lf 5570224147) (lf 56630687899719) (lf 206715971502168) (lf 5570224147)) (node (lf 1482925) (lf 12322848423588720623686) (lf 3522871) (lf 1482925)) (node (lf 1433647) (lf 5973401685) (lf 3416479) (lf 1433647)) (node (lf 12349530290) (lf 1612345298024710182) (lf 128655343566906) (lf 12349530290)))) (node (node (node (lf 1105927) (lf 32439015923739) (lf 129207851638955) (lf 1105927)) (node (lf 84023517546404981246148614) (lf 7047094345) (lf 3350935) (lf 84023517546404981246148614)) (node (lf 1035923583082487942) (lf 63227757764691) (lf 3342667) (lf 1035923583082487942)) (node (lf 1466419) (lf 14765744338) (lf 86871619387416) (lf 1466419))) (node (node (lf 2885804043) (lf 4094124061) (lf 1941681) (lf 2885804043)) (node (lf 50029859659787) (lf 12175328519691929477130) (lf 3408159) (lf 50029859659787)) (node (lf 58827026554891) (lf 133605092909203) (lf 3408225) (lf 58827026554891)) (node (lf 1089971177462849682) (lf 121510666272924) (lf 133051376877596) (lf 1089971177462849682))) (node (node (lf 113810124955787) (lf 4094107697) (lf 133605831098546) (lf 113810124955787)) (node (lf 2214846493) (lf 6241787981) (lf 3326251) (lf 2214846493)) (node (lf 1417261) (lf 14832803989) (lf 3359091) (lf 1417261)) (node (lf 16443187381) (lf 1859683) (lf 128654538260526) (lf 16443187381))) (node (node (lf 14161191059) (lf 12027736546106405347334) (lf 7852630109) (lf 14161191059)) (node (lf 56628540153895) (lf 114912858300559) (lf 3350935) (lf 56628540153895)) (node (lf 11142112670088899674150) (lf 5973401625) (lf 3441023) (lf 11142112670088899674150)) (node (lf 3825655861) (lf 127558852821158) (lf 126457662455886) (lf 3825655861)))) (node (node (node (lf 2617368583) (lf 103916399648939) (lf 129758144315562) (lf 2617368583)) (node (lf 119307817394325) (lf 14027399367) (lf 3547567) (lf 119307817394325)) (node (lf 3825541159) (lf 63227757748243) (lf 3162451) (lf 3825541159)) (node (lf 63225878437907) (lf 6241869909) (lf 113259898847256) (lf 63225878437907))) (node (node (lf 11476787339) (lf 103916399665309) (lf 1712305) (lf 11476787339)) (node (lf 103914654638229) (lf 129207314784459) (lf 3178789) (lf 103914654638229)) (node (lf 102816082665643) (lf 1089990970819895442) (lf 3539297) (lf 102816082665643)) (node (lf 4094074931) (lf 778319) (lf 113260301500446) (lf 4094074931))) (node (node (lf 113811198697607) (lf 1441185969377509408) (lf 7852679221) (lf 113811198697607)) (node (lf 270365) (lf 14832738507) (lf 3162419) (lf 270365)) (node (lf 4094042157) (lf 12617996333166656897046) (lf 3375481) (lf 4094042157)) (node (lf 31339772796951) (lf 15705358563) (lf 117659958689846) (lf 31339772796951))) (node (node (lf 954862087519248530) (lf 127008023060679) (lf 208914994659388) (lf 954862087519248530)) (node (lf 10847144907794660253702) (lf 114363102478478) (lf 3506497) (lf 10847144907794660253702)) (node (lf 97318524510375) (lf 119311441764505) (lf 1245208) (lf 97318524510375)) (node (lf 466999) (lf 7047274569) (lf 126458199326806) (lf 466999)))) (node (node (node (lf 13355786375) (lf 12617998506) (lf 7315742765) (lf 13355786375)) (node (lf 972878685320454292) (lf 15638077641) (lf 3178773) (lf 972878685320454292)) (node (lf 11879653543) (lf 12470512453668838203410) (lf 3490135) (lf 11879653543)) (node (lf 102816619602099) (lf 6241869853) (lf 128653061865496) (lf 102816619602099))) (node (node (lf 1171471) (lf 516151) (lf 1666395641519816786) (lf 1171471)) (node (lf 17044242358287) (lf 129207314768011) (lf 3309861) (lf 17044242358287)) (node (lf 129205167038635) (lf 7852433429) (lf 3211625) (lf 129205167038635)) (node (lf 4094074901) (lf 6376087583) (lf 128653464518686) (lf 4094074901))) (node (node (lf 1812111379) (lf 1745097) (lf 7852597337) (lf 1812111379)) (node (lf 10805805208) (lf 8707854109071898132620) (lf 3359031) (lf 10805805208)) (node (lf 12684992683) (lf 14497276114) (lf 3187075) (lf 12684992683)) (node (lf 11437260579666835849238) (lf 57731273482279) (lf 113262180548666) (lf 11437260579666835849238))) (node (node (lf 30238650343447) (lf 127008023044231) (lf 3162371) (lf 30238650343447)) (node (lf 127005338443943) (lf 5436465229) (lf 3195205) (lf 127005338443943)) (node (lf 96768768655502) (lf 1794139) (lf 1490998) (lf 96768768655502)) (node (lf 466985) (lf 15638257833) (lf 128657491050586) (lf 466985))))) (node (node (node (node (lf 1204359) (lf 101716906541208) (lf 1630362445917274154) (lf 1204359)) (node (lf 30238650327047) (lf 5973286983) (lf 3285391) (lf 30238650327047)) (node (lf 127005338427527) (lf 114912791199944) (lf 3211591) (lf 127005338427527)) (node (lf 1369121227842879528) (lf 121510733439179) (lf 1884262) (lf 1369121227842879528))) (node (node (lf 109962438189190) (lf 4094124061) (lf 15906480301) (lf 109962438189190)) (node (lf 32437673615379) (lf 58829979623499) (lf 3522841) (lf 32437673615379)) (node (lf 1400875) (lf 120410819158163) (lf 3539291) (lf 1400875)) (node (lf 133603213631667) (lf 121510733389981) (lf 119857237147676) (lf 133603213631667))) (node (node (lf 43433863667727) (lf 4228309023) (lf 134156727894226) (lf 43433863667727)) (node (lf 10738720910) (lf 1679437) (lf 3162411) (lf 10738720910)) (node (lf 837765199746654346) (lf 16443449557) (lf 3309933) (lf 837765199746654346)) (node (lf 16443154611) (lf 1585318752055656480) (lf 117659421818926) (lf 16443154611))) (node (node (lf 3422773267) (lf 56630687948871) (lf 206715971502136) (lf 3422773267)) (node (lf 12081004712) (lf 12322848423588720623630) (lf 3359035) (lf 12081004712)) (node (lf 26941189349415) (lf 5973401673) (lf 3359103) (lf 26941189349415)) (node (lf 12349530278) (lf 128108608413863) (lf 133053390143546) (lf 12349530278)))) (node (node (node (lf 1006706695) (lf 11584834534455804051498) (lf 129758144512202) (lf 1006706695)) (node (lf 1253401) (lf 5436416009) (lf 3449251) (lf 1253401)) (node (lf 1035927981128999046) (lf 63228026200147) (lf 3457359) (lf 1035927981128999046)) (node (lf 63225610018867) (lf 14765744330) (lf 95667712540696) (lf 63225610018867))) (node (node (lf 5033287691) (lf 499765) (lf 15906513073) (lf 5033287691)) (node (lf 50031738740763) (lf 120410416455883) (lf 3440927) (lf 50031738740763)) (node (lf 10994520702001000833034) (lf 133605361344659) (lf 3440993) (lf 10994520702001000833034)) (node (lf 1089973376486105234) (lf 121510263619740) (lf 95668115193886) (lf 1089973376486105234))) (node (node (lf 113811198697611) (lf 1441185969646010416) (lf 2007157) (lf 113811198697611)) (node (lf 2214846489) (lf 7315529805) (lf 3457327) (lf 2214846489)) (node (lf 3288703019) (lf 1761367) (lf 3391859) (lf 3288703019)) (node (lf 12685058197) (lf 63229100089443) (lf 133052584837166) (lf 12685058197))) (node (node (lf 14161436819) (lf 118211393167559) (lf 7852499005) (lf 14161436819)) (node (lf 56628540203047) (lf 114912858267791) (lf 3375425) (lf 56628540203047)) (node (lf 11142112670088899674126) (lf 729173) (lf 3473791) (lf 11142112670088899674126)) (node (lf 3825655861) (lf 127558852591782) (lf 128656685744206) (lf 3825655861)))) (node (node (node (lf 4764852231) (lf 103366643826858) (lf 129207784521898) (lf 4764852231)) (node (lf 119309428007061) (lf 14564270279) (lf 3383707) (lf 119309428007061)) (node (lf 3288670217) (lf 63228026183699) (lf 3293523) (lf 3288670217)) (node (lf 11289668611578937106450) (lf 6241869901) (lf 117657945423896) (lf 11289668611578937106450))) (node (node (lf 13624270987) (lf 103916399599773) (lf 129757943038128) (lf 13624270987)) (node (lf 121508719763613) (lf 129207314800843) (lf 3195173) (lf 121508719763613)) (node (lf 96218878664843) (lf 1744981) (lf 3309923) (lf 96218878664843)) (node (lf 7852171315) (lf 778271) (lf 117658348077086) (lf 7852171315))) (node (node (lf 113811198828687) (lf 696397) (lf 958549) (lf 113811198828687)) (node (lf 270361) (lf 15906480331) (lf 3277107) (lf 270361)) (node (lf 7315267629) (lf 12617996333166656798742) (lf 3424633) (lf 7315267629)) (node (lf 31339772698647) (lf 16242229475) (lf 119858981978166) (lf 31339772698647))) (node (node (lf 954862087519273109) (lf 127008023109831) (lf 208914457788476) (lf 954862087519273109)) (node (lf 10847144912192706764806) (lf 114363102445710) (lf 3522881) (lf 10847144912192706764806)) (node (lf 96218744414351) (lf 119311441666201) (lf 1277980) (lf 96218744414351)) (node (lf 3825655833) (lf 7047274537) (lf 128657222615126) (lf 3825655833)))) (node (node (node (lf 11208351879) (lf 12550815914) (lf 1639370194860736556) (lf 11208351879)) (node (lf 972878684850651272) (lf 15638143177) (lf 3277077) (lf 972878684850651272)) (node (lf 12416524455) (lf 120410953392339) (lf 3539287) (lf 12416524455)) (node (lf 133602945179827) (lf 761941) (lf 95667980976156) (lf 133602945179827))) (node (node (lf 25840603750411) (lf 516143) (lf 1666395641519816754) (lf 25840603750411)) (node (lf 86441664369572614550798358) (lf 981897982156300426) (lf 3326245) (lf 86441664369572614550798358)) (node (lf 102816082649227) (lf 14564368595) (lf 3342697) (lf 102816082649227)) (node (lf 7852236853) (lf 6376054863) (lf 133051511095326) (lf 7852236853))) (node (node (lf 3422724115) (lf 1745101) (lf 7852597305) (lf 3422724115)) (node (lf 160532187676712) (lf 1695823) (lf 3408183) (lf 160532187676712)) (node (lf 15906218155) (lf 14497276102) (lf 3219847) (lf 15906218155)) (node (lf 11437260579116744491030) (lf 1612345848116297798) (lf 117660227125306) (lf 11437260579116744491030))) (node (node (lf 47830836387863) (lf 963883583378350214) (lf 3187075) (lf 47830836387863)) (node (lf 100616656707719) (lf 5436465225) (lf 3260741) (lf 100616656707719)) (node (lf 96218677297294) (lf 12765570287955625001034) (lf 1523770) (lf 96218677297294)) (node (lf 466969) (lf 128108541313192) (lf 133055537627226) (lf 466969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12aa303c29b04c1 0x182627784ab8ad2 0x13ba305c3730b35 0x125427b460d8ad2) (w 0x183e1b9857489ef 0x13cc308c5590aad 0x185614d837a8c27 0x98230bc3d307d5)) (q (w 0x8f42e0437786ee 0x156429745c1847e 0x12ac29545578aae 0x186e2b8847a8c33) (w 0x187606184b10926 0x125e24b856708f5 0x15a42aa461f8aaa 0x14ac2b485668c43))) (q (q (w 0x18961e5862388f6 0x14ea273c56909cd 0x189e1f2853b8922 0xe22310c62109b9) (w 0x7ac0f24629856e 0x18b616986068c57 0xb74130462f85ee 0x18c60d481e485bb)) (q (w 0x12ca159c2b304c1 0x5040bf44b3892a 0x18d60d381e48c67 0x11a231bc1a70431) (w 0x98c17b461f8c3e 0x5fc08e810e8c73 0x2bc060463b82f6 0x18be31782f88c7b)))) (q (q (q (w 0x170a31fc12b02dd 0xfba2e1c23f0476 0x6ac0054641820e 0x13562ae84d48c87) (w 0x66606f8199096a 0x111a322c1f503b1 0x191e190835d068e 0xf9e14c83e707fd)) (q (w 0x116a127c229049d 0xa6c1af41cd839a 0xc0c130429b852a 0x1052324c2950502) (w 0x624211817b006e 0x88410d464b8272 0x34403e80c28c9b 0x139c277464f848e))) (q (q (w 0x8a4128820f09cf 0xcfc316465181a6 0x158c2b2852c8c5b 0x194e11d82528a5b) (w 0x13d432ac5330a61 0x143e2a5850e8caf 0x1382288c5330a21 0x1594278448f891e)) (q (w 0x15a429044e18ac6 0x124c27444f18a56 0x123428144e98a4a 0xbca290c4bf04b2) (w 0xcac005465984ee 0x15b62b6847a8cb7 0x133a1bbc37506ed 0x13400544918922))))) (q (q (q (q (w 0x13762b484dc8cbb 0x13ba32fc61308d1 0x156428d466189ba 0x1462331c4af0a37) (w 0x19962aa85198ad2 0x15ba257c48f095d 0x133e23d84cf0a96 0x1254268466782e2)) (q (w 0x19a608281e889a3 0x14aa335c3690ba9 0x15942b1466d8a32 0x12c624984b08cdf) (w 0xf22338c12101cd 0x5ea249c4930a62 0x121c26b453180ae 0x962243c4bb0336))) (q (q (w 0x123425f44bb89f6 0xd410f448d81be 0x19ce09f800a897f 0x32233ac32b06b9) (w 0x50420a46778096 0x19ee02b80c88cf3 0x104233ec2b90015 0x1594291467f87a6)) (q (w 0x3f41fe83ee8d03 0x1a1602782f68d07 0x73c1a680b900e9 0x2e6082817e80eb) (w 0x11ec129860d0acd 0x16ba2b3c233069b 0x16f22d7c241047e 0x1a1e2df860d879e)))) (q (q (q (w 0x13c344c13f02f5 0xc0c21384368d17 0x15c62998570884f 0x171a346c1a503c9) (w 0x58c20a468f86d2 0x9ec17b469182ba 0x15462ac85508d27 0xbdc17c82d30585)) (q (w 0x15362b4854c85a7 0xb022b4c0d90189 0x1a561c6839105aa 0x161234bc1a50435) (w 0x2dc11c46998762 0x11d427082508d37 0x1a761db857889c3 0x137a34fc31f04c1))) (q (q (w 0x197226fc54f0aca 0x1554235465d80a6 0x1a8e17d82f68d43 0x1a960e081c90435) (w 0x842353c15b01cd 0x39a273c25109ce 0x5f40bf81350246 0x87c0ae81488d53)) (q (w 0x157423e46ab8436 0x37c00184b50d5b 0x1ac6094812d0d5f 0x11a2359c45308d1) (w 0x15942a746b586e6 0x15362a685548a9f 0x9a35bc12b02e5 0x11f400142a18542)))))) (q (q (q (q (q (w 0x1144220447d88fe 0x774310846a88ff 0x5f40ad814a8d73 0xd041d746bb82fe) (w 0x1afe11a80e68d7b 0x982360c1c30359 0x125427546c3860a 0x13ae2288474892b)) (q (w 0x31a35ac1f70d69 0xdc20b46c580a6 0x14400546c7806a 0x1b2e1da85808d93) (w 0x150a366c32b0721 0x5840bd45438a96 0x4740bd454b82ba 0x15062b285408d9f))) (q (q (w 0x83a368c30505ed 0x157428a420f892a 0x15ea369c4fb0a2b 0x49c10f46d580ae) (w 0x1b6622d84488daf 0xa0236dc0530191 0xd841ae86dd852e 0x1b8619483908dbf)) (q (w 0x79229cc5590a71 0x9dc17c4559835e 0x1b9613782608dc7 0x982373c02306c1) (w 0x15c17a46e9868a 0x1bb613782f28dd7 0xd82316c62d06bd 0x153423446ef84f2)))) (q (q (q (w 0x1bc60c681e88a9b 0x2a379c0e1040d 0x15c17c46f5806a 0x79408f810c80af) (w 0x13ea37cc1e90def 0x13ee12c80030d5a 0x7a2356c1d108b5 0x69c10f46fb834e)) (q (w 0x148629080de8dfb 0xeae1d5825f0759 0xd721d6c11f01cd 0xd2c22346ff8652) (w 0x1c0e192838d0e03 0xe32243c48701bd 0x1132382c39105aa 0x15942564707834e))) (q (q (w 0x1c26228861e895b 0x15aa311c623078d 0x11ec1bf870b8d02 0x1c3e1d883990e1b) (w 0xa9615282ab09f5 0xa7614e829507dd 0xaae0ed84af0185 0x1c460e4816301cd)) (q (w 0x942389c23304a1 0xb6c214465f8cbe 0x2bc12180be8e2b 0x12b625685228e2f) (w 0xc2e189830b09f5 0xc4e15480a30705 0x5fa291c27706c1 0x13c41e346cf8d9e))))) (q (q (q (q (w 0x69c22447198702 0x1c760a286fc8e37 0x1c7e08083fd07d9 0xf1a390c2ff0795) (w 0x15c428e472386e6 0x1c961ab857188f6 0x51a393c56b08f5 0xe8c311414782be)) (q (w 0x3fc10181e682bf 0x1cae1cc86228e53 0x158e2b185650ad5 0x15ae238856588f6) (w 0x1472281c50304b1 0x91c392451d8a66 0x12542b947258116 0x14d427b87128e5b))) (q (q (w 0x139627c84e48e5f 0x1cc623d81db0ae6 0x11ca399c0d70c45 0x7922b1c47b0ac6) (w 0x22c05f4735839a 0x1ce609181e68e6f 0x9fa39dc1c101cd 0x1cf61f583ed0046)) (q (w 0x96239fc27b07e1 0x71c22d45018a02 0x9620e3c447089a 0x14cc292445b8da6) (w 0x1b4e396847a8a4b 0xf1a396c08b03b5 0xe415f472f8e5e 0x8423a0c411081e)))) (q (q (q (w 0x1c2c1c042118da6 0xd2c35646d388f6 0x193e1db864e8e17 0x93a38bc3bd0e2d) (w 0x8f4322424f8476 0x1cde12387368c8b 0xaaa328c2410ca1 0xec439542ab848e)) (q (w 0x1c661d887188e87 0xa244c4890005 0x1204001448b8916 0x120e24180028903) (w 0x37a001c4850005 0x12dc06f4485896a 0x12de25c80de896b 0x96206fc4bd01bd))) (q (q (w 0x13fc12c44b989fa 0x12f62b9847a84b3 0x129223dc56f08f5 0x13e425344a58a66) (w 0x13e62ae8504894f 0x130224cc55d0931 0x157426344c18aba 0x12062af8480898f)) (q (w 0x12e225ac55f0969 0x154c24144b98abe 0x12de2a984b68907 0xa27ec5490a25) (w 0x152412c40038a92 0x13fe294850a84b3 0x1222282c5290a2d 0x14a428044898a52))))))) (q (q (q (q (q (q (w 0x133627684cc8a03 0x122a26dc4ed09b5 0x4841f3448b89da 0x13b61e0873687cf) (w 0x7a2285c3c10e49 0x89c1284513803e 0xfd41fb85208a2f 0x14ce00386f88a53)) (q (w 0x13ba2a4c0090d55 0x122426c4553892e 0x157e1a087008abb 0xd0e22483430899) (w 0xbdc17980370585 0x224042848a8587 0x15ce118848c8adf 0x952380c6810e4d))) (q (q (w 0xc2422547258aa6 0x1d16184838c8e6f 0x1d1e30d84b1017d 0x9423a4c56108e9) (w 0x2041aa474b8aa6 0x1d3e0c681e48e9b 0x151e20f85010a8d 0x14f41fc415982b2)) (q (w 0x27a3a8c4b50a7b 0x134c0c34027804e 0x14241364187896a 0xc241ae44b58916) (w 0x1426037853289a7 0xc6a299c02106c1 0xaa4386475388b6 0x98c184835a8e1b)))) (q (q (q (w 0x107e2a2841e86b7 0x151613a83fb07d5 0x71a29ec4b90a79 0xf4c207475587a6) (w 0x1d6613a83ee8eaf 0xb9616682cb05c9 0xd4c1ab80650639 0x108415a840e863b)) (q (w 0xb441658404856b 0x1d7629683c68eb7 0xaf41c7475f88ea 0x1d8e02d80c88ec3) (w 0x1d961f8829907d9 0xf4c3ab82d50e81 0x1d9e13e835e8e83 0x87c360c6c10439))) (q (q (w 0x1dae27782548ed3 0x194a3b6c1450439 0xd4a3b7c2290aa6 0x118423a477184ce) (w 0x152603785488ee7 0x11023bac27506bd 0xe3a3bbc18d0612 0xccc00487798582)) (q (w 0x7241d6477b871a 0xe9c1d28260875b 0x12dc2648130874b 0x124c30d4131829e) (w 0x124e2968476874f 0x7a40f381c1035d 0xd62264c109035f 0x103a3bec315010a))))) (q (q (q (q (w 0xb64303477f8842 0x8a41284607868a 0x194e11486528f03 0x10f2286c48b0a19) (w 0x2a3c1c56d0aa2 0x6940f446978d2e 0x1e1e0d2800a8f0b 0x1dc23c4c19d01cd)) (q (w 0x15c62b887718622 0x86a3c5c2d904c1 0x1434156478d834e 0x1e3e13b83ea8a1b) (w 0x982314c33f0c51 0xdac3a647918562 0x1d360e8821a86d7 0x9b23c9c3a5071d))) (q (q (w 0x9b61aa83530036 0x18a23cac03505e9 0xac43bf4629868a 0x1e5e15b838e8eff) (w 0xf1a3ccc51906a5 0x12e428345578aae 0xfdc07683e08973 0x1e6e04580c28a0f)) (q (w 0x1ba23cec01f0215 0xcb41ae479f85aa 0x1e8e19783908f43 0x1b0a3d2c2b105e5) (w 0xc1437646c38606 0x96c12f83788ddb 0x1e9e20c843686f3 0x87a161c26f0585)))) (q (q (q (w 0x135c0cb47a98356 0x120c24d80488f57 0x1ebe0c684428f5b 0xe323d8c1090e7d) (w 0x9ec1f747b3865e 0xcfc19a47b58212 0x1ee613b835e8f6f 0xd4a3ddc31106a9)) (q (w 0x114432f47bd8622 0x1f06321821a8f7f 0x1f0e0cb84db0a05 0x84a155c07d0555) (w 0xe8c3af4495892a 0x1f1e05283808f8b 0x5040be810707a9 0x1f2e09f821c8f93))) (q (q (w 0xe42397c3a30e5d 0x1f36195836105e2 0x105a3e7c141043d 0xcfc31747d187a6) (w 0x1bbc13c87d386be 0x1f5e0a2821e8fab 0x14823ecc04f05e9 0x2ac24547db86de)) (q (w 0x8bc12847dd814e 0x6ec23a47df83f2 0x12120ddc22f04a2 0xd7a3f0c183030a) (w 0x2b424446e58dca 0x61406f47e38152 0x70c10f47e58306 0xcfc22347e7843a)))))) (q (q (q (q (q (w 0x8a427547e9868e 0x1fb60a0821c8fd7 0x1fa2217c42f02f5 0x8c0bf47ef87a6) (w 0x1fce07e83ec8fe3 0xdfe1e384f106fd 0xafe20882d7057d 0x6ac10d44f1882e)) (q (w 0x1fde120861a8feb 0xd7a3fcc121021d 0x3f40bc47fb8042 0x28c1de80c08ffb) (w 0x9c613882608fff 0xae417986070715 0xfcc07486b88c0f 0x5ba35cc3eb07e2))) (q (q (w 0xd141c6480189a2 0x70c11c480384c2 0xd7a0b0c161100b 0xd043c548078f6e) (w 0xbda3c5c391071e 0x1074239462d8c5a 0x202619586de883b 0x1da2405c1510d5d)) (q (w 0x1c14401480d827e 0x203e08281e69007 0x42a14ac2950f15 0x42e1f583f10242) (w 0xd7a1f5c7d306c1 0x1e2e13c86ef067e 0x51e20b8147081d 0xfc232ec65d0d95)))) (q (q (q (w 0xa5417a47d384ee 0x9dc085429585f2 0x38c08f85589023 0x1aba086c1af021a) (w 0x10f2075c0f101d6 0x131c2424559879e 0x20562a784409027 0x76240bc4d102d9)) (q (w 0x18b429148198322 0x1a72316c2770dc6 0xa641af46e38192 0x8436e4299853e) (w 0x6ba36ec36106ba 0xfc240dc10d003e 0x119a40ec01f0042 0x63423f481f88a2))) (q (q (w 0xd7413a88029043 0x1974371427586c2 0x1f3434c465d8d3a 0x197637186cb0cba) (w 0xa6e12d829b0585 0x160a161c2290afd 0xe3a32ec3b30cba 0x1a661c883330682)) (q (w 0xa0a139c2730da1 0x14c3494283860a 0xc1607486f080a7 0x1a7624084c301ed) (w 0x1b2e20882d7082d 0x1b462c080470af1 0x5ca174c26705d1 0x11c30e44cf899e))))) (q (q (q (q (w 0x1bc604583548dc7 0x12f23e6c4230821 0x15f2107c229041e 0x1b22401c579048e) (w 0x4d407346c98096 0x209612085789047 0x732413c10303d1 0x31a414c4490686)) (q (w 0x11a2415c35d0132 0x1bc1c845578aae 0x20be3b2827e905b 0x862418c3d307e1) (w 0x47c0bc48338392 0x15fa41ac0e70246 0x20e60d288378476 0x7a241dc823043d))) (q (q (w 0x8fc2bd48399072 0x1e661338798907b 0x78441e883b106d 0x78610182011072) (w 0x152e09a854b0439 0x1b24064483981ce 0x20f40f088250d93 0x20ee11e857c83c3)) (q (w 0x70441941e183c2 0x20fe09a857a9067 0x87a420c3730b31 0x20ec0d281e902ee) (w 0x20ee41b86c90192 0x20f2421c0510191 0x1a94073483b9076 0x211e01080c8908b)))) (q (q (q (w 0x212635281ad0435 0x169e1cc83a30b4d 0x162a425c4510be1 0x11e42ab484d88a2) (w 0x48e09186a6909f 0x1762353c2670ba5 0xdc3704851879e 0x13c60a084f090a7)) (q (w 0x1cda42ac141082d 0x41c0be4737889e 0x21660c480e690af 0x4e43e6485b8316) (w 0xc1e12f830690bb 0x52e0be80350295 0x217e32e823d0e65 0x16e2430c2a90705))) (q (q (w 0xa5c30b48638732 0xff421b4865853e 0x7cc392486781ce 0x189c23d486981ae) (w 0xdb42c84627879e 0xda41b9859690d7 0x21be01a817890db 0x282438c3690b6d)) (q (w 0x21bc0be4025804a 0x1a2602586888143 0x21be1c9838d0b4d 0x174a439c0d30af1) (w 0xf043784875808e 0x1eee1dc87ba8de3 0x18f2189c3bb0625 0xeec3b843bd877a)))))))) (q (q (q (q (q (q (q (w 0x1dc61e0877c8c7b 0x1fda1e0c3c10f35 0x1c264477d876e 0x15c61dd85708993) (w 0x83a3b7c23b0edd 0x8f4434420f8476 0xdae1d9836a8f37 0x1ef2121c2430779)) (q (w 0x91c1e043b98772 0xf06004880c877b 0x1b62386c3bb0e19 0x40c0d746d98686) (w 0x1fde1c9838c8f7b 0x15a406c2b70529 0x79202bc6eb0506 0xa041af41c38386))) (q (q (w 0x11e623c87c48507 0xf5a375c17b0af5 0x40c00547c5888a 0x20bc1f8486983ce) (w 0x21de22885f8905f 0x5e243cc2a90811 0x9242bc41398272 0x21f60d3882890f7)) (q (w 0x86a435c86b0ba9 0x8dc3c4482d905a 0x85a43fc21f043a 0x792440c235033a) (w 0x1ba2441c0ff0f12 0x1ba61ae8361052e 0x78a442c01f03cd 0xc243fb41e3820a)))) (q (q (q (w 0x15962b284ea8fef 0x15841c0873708e9 0x1cde30d84970a4a 0x14b61e3852d09d5) (w 0x1d22443c2670b69 0x20cc41a4749892e 0x1d363a6871a9067 0x161a41ac0390dc1)) (q (w 0x165a444c57d01de 0x20622cbc08b00fa 0x1fc2ea48198476 0x166a03fc5970b22) (w 0x12f22cbc0ef00fa 0x1ba41c645d5902e 0x77240bc3290e0a 0xb4405488b8116))) (q (q (w 0x842446c17102da 0x1f1410f42118476 0x1f161c88145082e 0xcbc10f840d0e0d) (w 0x4f431b47078f46 0x10b621684108c6f 0x1c92441c88303cd 0x69c225472583ea)) (q (w 0x1bce07286f2911f 0x11ca448c0fb02f9 0xe7c280489382ae 0x15ce1178572912b) (w 0x140a44bc02d0265 0x105a44cc3a1073e 0x225c0b8489b857a 0x21f431a489782da))))) (q (q (q (q (w 0x1c861b8872090fb 0x1cfa44ac3a11129 0x5407b473f820e 0x1fca44ec16d02de) (w 0x68410d47f387fa 0x3d600c80f4913f 0x227624284c11139 0x2286363814302f5)) (q (w 0x1f12451c81d105d 0x40c0be47c5857a 0x2292453c055114b 0x1dcc31148a5910a) (w 0x123444c84970ac2 0x14ac3ef82510e42 0x22a624b84ef092e 0x11f2455c1570a8d))) (q (q (w 0x12dc20f48ad8156 0x125624a84bc883f 0xede1db80d30e95 0x12de21082b10829) (w 0xcc622683430661 0x140a3a5c08708f9 0x7c3fc48af86de 0x22c611d84968ff3)) (q (w 0x22b23e3c39b0f8d 0x22ce24288ad814e 0xf123a5c0830e95 0xe6423a43c586e2) (w 0xf4422a843e916b 0x12221e8c53701be 0x16da29bc043007e 0x20a40f248b780fe)))) (q (q (q (w 0x22e636382949053 0x188a45dc8950fc9 0x150420448bd8726 0x107a45fc3cf0e4e) (w 0x11c12148c182ae 0x56e0ad873a9187 0x11fa39dc5370fc9 0x15740cd48c58622)) (q (w 0x120c25480b28abb 0x12a602a817c8167 0x15ea463c1410af5 0x3a40b588c982fa) (w 0x1572465c181007a 0x5042c4455d80ce 0x215e02a8856919b 0x1612467c08b0af9))) (q (q (w 0x200425e48d18732 0x234e0bc857a9003 0x105246ac04f0d9d 0x152c2bd4425884a) (w 0x10402280b291af 0x236e0ce823891b3 0x1092119c2330aed 0x1540bf4425827a)) (q (w 0x237e276857c91bb 0x15da470c369078d 0x238647088e38746 0x15ea472c1a30b15) (w 0xe643a446738ce6 0x21d643a85b08e93 0x239e0fa81ff0b21 0xd3c03f80810b19)))))) (q (q (q (q (q (w 0x23ae3a1858491d3 0x163a476c0b90af5 0xd441c0458f847e 0x3bc33348ef8a4a) (w 0x23424084a08ccf 0x12863f187e4811b 0x188c30d88ef0e8d 0x23c60fa857c91df)) (q (w 0x18f42e548f384a2 0x17162e485c50b9e 0x1ffa47ac36f0975 0x7f42b947ff8966) (w 0x23be05788ee91ef 0x84247cc0af0e8d 0xa1418e48fb831a 0x12c40b4824291fb))) (q (q (w 0x8a430d876f092a 0x7ac0f34169815e 0x23fe0b8825501d2 0x11c423a82cf02b1) (w 0x1a04164838282b3 0x24061cb8727074e 0x15fa481c5731131 0x2bc2e84905815e)) (q (w 0x8040cf81e4920f 0x1f8426080f6833f 0x5a612081689213 0xf12485c0d50aed) (w 0xda423543c585fe 0x7d42e9490d83ea 0xd9c17f8624921f 0x244e1cc85fc9223)))) (q (q (q (w 0xc4a186c30d09f5 0x1ffc29343138736 0x15da189c313019a 0x16ca066c579019a) (w 0xc6a293c5dd008e 0xdcc2ca431b8a2a 0x183e30783c68fff 0x1b7a48ac3730b25)) (q (w 0x245e0f383610046 0x183a48cc647038d 0xb641d4491b91a2 0x247e0578584923b) (w 0xdea490c9050b09 0x51420b492384be 0x1a8624b86a0924b 0x11c29380af0bd5))) (q (q (w 0x21ee43d80c3017e 0xd741b0829706f5 0x18be13b862e852f 0x160a493c19f01cd) (w 0x134064492986d2 0x227e11a889e9257 0x84a474c1d311d1 0x8ec31f42138476)) (q (w 0xba61df82e88c7f 0x1d321dfc3b10f8d 0xed4390474d833a 0x1c1e0d587068e43) (w 0x199a0e1c1c90385 0x8f43924667848a 0xf0e1e186e28e4b 0x238224ac23b0929))))) (q (q (q (q (w 0xf4c22343b38766 0x1b8e123888a888f 0x1cb21dac3b50789 0xeec4304247848e) (w 0xede12083b68777 0x1cba1d8c3b10e91 0x9241e140d581aa 0xc1e12e83068493)) (q (w 0x1de21e1c6f50191 0x1a54199834104be 0x14cc0108806878b 0x1cb644385ba8deb) (w 0x1eaa2efc3690bbd 0x203c2bd40038006 0xe2619483888e5f 0x245a3a4c36309a5))) (q (q (w 0x1c9c2a781e50eee 0x52e0a581788eef 0x98c221830507c9 0xf3c1ae835f0612) (w 0x28607c80a0860b 0x1de641a885302f5 0x1c741ea874d0db1 0x1bdc37d46d9834e)) (q (w 0x69437c46f7834e 0x15cc3f2834c8e9b 0x1eae3118899112a 0x1d761cc875d1169) (w 0x114412882290bcd 0x1bc0d747c788c2 0x23e42fd480783d2 0x51a429c5e30b76)))) (q (q (q (w 0xd742c14861856e 0x21ca443c36306d2 0x126425d488b818e 0x69410f44998092) (w 0x34c2dd48b58282 0x274150809a91c3 0x126c48880488137 0x21424584830a06)) (q (w 0x1d241c040498026 0x27630d85250c46 0x3e40e58097040d 0x18c43d081e900e2) (w 0x171204bc1a9065a 0x1a3c2e383c70cda 0x8fc49486228397 0x18e20e5c92b0396))) (q (q (w 0xbec2d183b9009a 0x186c31285710a3a 0x16942d6823f06d2 0x16141cd859f0b52) (w 0x72e33b86d90396 0x2162150c83d0e55 0x12c34488810d9e 0x15a443682a1027e)) (q (w 0x72e2bc85850396 0xcd412e833f0505 0x13437b86dd0507 0x15e400480c90cee) (w 0x1f3446d41cb8396 0xa860a2821f043a 0x224042826509f5 0x1d0a1cdc7bb0772))))))) (q (q (q (q (q (q (w 0x9043a144839252 0x1f0a24dc1cb1252 0x10fc21e83f500d6 0x1f7c1cf845108ca) (w 0x15542a885410eb6 0x15b4393862309de 0x74c2fe8497079e 0xda412085fb0412)) (q (w 0x11442b145a58be6 0x10443b684190442 0x17fc12085a5028a 0x72c36c83d70936) (w 0x16b418285aa8937 0x2741b180a30b52 0x14e42a885a70c46 0xf5c15082410ada))) (q (q (w 0x1e52150c49b0396 0x16bc3a145638072 0x14e418245a58176 0xc161b1856d0aa2) (w 0x244c1d3845102b1 0xdbc24b8561060a 0x16942c5858706e2 0x126c0e580bb0b5e)) (q (w 0x1a2c46a8858860b 0xd7c19a825d0502 0x904395836306ba 0x220424d81cb0012) (w 0xa861508305027e 0x162c0f584610eed 0x1db4110872b076e 0x5ec2d784170576)))) (q (q (q (w 0x1b1c0a2849b085a 0x72c05d82a107ae 0x2a0e5c5850db2 0xc160e582a18e9a) (w 0x3740f0868d0015 0x126e41d8824882f 0x3e40f086f31089 0x72c00587850d1a)) (q (w 0x22d40054305860a 0x94411086968b4b 0x2c34681eb0aa6 0x1eaa0e5c1cb060a) (w 0x1f7c23281fd07ea 0x15b430884510e12 0x1652182c49709de 0x154e2d185b50ad2))) (q (q (w 0x168e31e839b0b69 0xd5413582850615 0x9ae3dd860306ae 0x1b7a086c0090219) (w 0x72c08642838506 0x168c13186848617 0xa42de85bf0c4e 0x12602482428b53)) (q (w 0x1474258839b0bce 0x188c1cb83950c36 0x13c2b1817e8737 0x16fc2d485a301d2) (w 0x14740b280290736 0x188c1cb83950c36 0x1242f1439b85f6 0x9ac33b839b0b76))))) (q (q (q (q (w 0x12c428e8395072e 0xa430d86230c4a 0x1672024c36902ca 0x160a135c5bd0ad2) (w 0xe5c29440498092 0x39c17d81b1074e 0x5540bd81370ac6 0x118c1db82550302)) (q (w 0x14e41f283e30d0e 0xdbc24b84ef0ada 0x4c24c4137809e 0x214c05782431202) (w 0x3e409b85e30b76 0x6bc13182df01d2 0xdbc1b8835f0506 0x186c258874306c6))) (q (q (w 0x19dc0b280290012 0xc2c0e588370092 0x160c1b4872a8053 0xbd421784128093) (w 0x4de0a182bb009e 0xc2c01480490506 0x240e583d7106e 0x1262e184828053)) (q (w 0x1f941a688f704a9 0x1c3c15385030a02 0xa9e24b84ef0fbe 0xc2e1b8836f0bca) (w 0x16aa1cdc12b041d 0x2bc1cd826b84d6 0x186c29283bf013a 0x1c34135439b8732)))) (q (q (q (w 0xefc04e80af0aa6 0xc2a135c61b0a4a 0x1be4184818d0736 0x15ec0248373110e) (w 0x170c3a181cb0b86 0x170c3a140498396 0x90433b85788617 0xa8c3ec85dc8737)) (q (w 0xd74184870f0e1a 0xe9c1b185df05f6 0x17941cc839b0e86 0xf8e11d8742877f) (w 0xa8c3ec43e586d2 0x221c184870f04d6 0xdcc11d83a705f6 0xf942c183e30732))) (q (q (w 0x1260e58049077e 0x140423087e504a9 0x1c3c1d382c902b2 0x158427783990fbe) (w 0x9ae1b8836f092e 0x10043a188870612 0x72c02485c30af6 0xf9611d872a877f)) (q (w 0x2282050c18b0141 0x2720a1c143085a 0x67c2c680af0732 0xda41b985830cee) (w 0x39c2bf823b07ca 0x1241df80a10c96 0x221a014c1cb0052 0xa4185800b0a12)))))) (q (q (q (q (q (w 0x92c42740498396 0x179c22883990eba 0xda40cfc7430476 0x67a125c1cb0b06) (w 0x108c21b419f8396 0x8042f280e70312 0x245424d86490c4e 0xc2e13185e30bce)) (q (w 0x13bc1dfc23b0f01 0xc2c0f5823b092e 0x79407480f907ce 0xd7c191806f100e) (w 0x2c0cf8363110e 0x12401481cb0496 0x72c1f1857e833f 0x25e04b800a8397))) (q (q (w 0x25c2c183690395 0xa60148049033e 0x1260c580f902f1 0x22ea014c0290b09) (w 0x1dbc3ef856506e2 0x125c2778229060a 0x141447e40978476 0x1f7c0c287e50f56)) (q (w 0x1894311876f073e 0x147424b84ef06d2 0x11d207cc23b0c36 0x9443f28461112a) (w 0x13bc114876f0fbe 0xdc411d84970ac2 0x72e0048698833f 0x92e10e86970072)))) (q (q (q (w 0x1d8a185c7cb0d2d 0x1a62191c38f056e 0xf8e45a85a5057a 0x163c21e81ff0a99) (w 0xe4c1c685690612 0x114423c875f0b3e 0x173c2e685cb079e 0xf961208579047e)) (q (w 0x1a940f0811f040d 0xccc0d2868d03d2 0xe341c782c104be 0x105a08fc6770cf6) (w 0xf9433b811f016e 0x15e4062824b0442 0x212a08fc0290482 0xa343d541e19152))) (q (q (w 0x155431281e108ca 0x7e41a681850306 0x88424b84ef04a2 0xb0615c8039043a) (w 0xe341c785490016 0xcce2bd86230726 0x2842a58789043d 0x1a641f2c0370072)) (q (w 0xfcc3d343e78012 0x1b5a209c46508e6 0x18140058407034a 0x604209845108da) (w 0xbec2aa85610a82 0x189424b8727069a 0x8841c782a30c46 0xf9c45e80290616))))) (q (q (q (q (w 0x47e014811f0666 0x1d7c1c987610645 0x173c12584510442 0x782191c23f0b5e) (w 0x6141c78413056e 0x15542b081810306 0x125c1a6839305f6 0x8842bd86230c4a)) (q (w 0x47c1f183230496 0xb041c7411f8052 0xa842bd86230726 0x2a0f0c49b0052) (w 0xe341c7832b07ca 0x126c0f086230726 0x110208fc11f0052 0xe44184858b109a))) (q (q (w 0x87410d8039031a 0x786014856d0aa2 0x63422088a90be1 0xc2433e8039043e) (w 0x11d41c9838d071e 0x125c2b685510ac2 0x9440c1818508c2 0xa840f08221069a)) (q (w 0x15ec24b84ef0e9a 0x78608f8029107a 0xf3c1c987450f05 0x17e443b85f70aca) (w 0x15942c5424b8bea 0x20e401b838f0726 0x28409f821f033a 0x126c12586750016)))) (q (q (q (w 0xa40f0830b0442 0x28608f836906c6 0x47e2d281411135 0xa41eb80a103c2) (w 0x22ea086c10d0143 0x7862f186530fbe 0x78418280f90bcd 0x188c2c18353050a)) (q (w 0x186c28e84ef0c4a 0xc24086865b092e 0xdf43118393071a 0xa405085c30af6) (w 0x179c2ac85e4821b 0x1f1c23a82290bc6 0xe3c18483930497 0x125c2b084ef0722))) (q (q (w 0x1792160c56d0aa2 0x25e21e83cf012e 0x7820cfc19f0bcd 0x1f1c125819f012e) (w 0x125c2b084ef06e2 0x221a04bc56d0aa2 0x11c204bc0970612 0xe4c2b084ef0f8e)) (q (w 0x125c207838f0832 0x19d404b800b057a 0x4341b183690b06 0x2842e1857b07ae) (w 0x224c1a640978052 0xa3444c8573091a 0x15840fc81fd08ca 0x188c31287090aaa))))))))) (q (q (q (q (q (q (q (q (w 0x792086c451092e 0x4342c5419f80de 0x15fa086c0a1106e 0xe40bd81810ede) (w 0x50c160424b806e 0x92c33b882507ae 0x160c1b186750016 0x28404b810d06d2)) (q (w 0x1e642ee40978052 0xe1c1e380570a56 0x15e18485e30726 0x782050c6d90015) (w 0x1772086c58304ce 0xa14086867d01f2 0x1894277851d06a6 0xdf424b861b0c46))) (q (q (w 0x170c2bd858306d2 0x284125800a81f3 0xcbc19480a101f2 0x10e41c6838f0612) (w 0x223a07cc029012e 0x28410d832f0e16 0x1bfc2c140a1834e 0x25c311836306d2)) (q (w 0x43607c83930052 0x25c07c80a10b86 0xd2c0e641e18052 0x6a60d486310896) (w 0x7360d4839b0015 0xca42ef80570b05 0x28411d8825039a 0x3e40f0810d0052)))) (q (q (q (w 0x1b0c1794029812e 0x25e0a7819880af 0x312050c0d70ae9 0x43643980f98196) (w 0x157c1d440298052 0x87401a80c88333 0x78618a830c839b 0x1bba125c02306bd)) (q (w 0xb06003878b066a 0xbda179c0070de9 0xcac1c64305806e 0x3240d384be861b) (w 0xcce184847e8647 0x22da0e5c2b90395 0x4fc31d433591d2 0xe6e32e84968697))) (q (q (w 0x16e42da870d0b79 0x1974057838087c7 0xd7c3fd82808703 0xc1c48e42818192) (w 0xf9e06985b887cb 0x1672203c65d0e01 0x6242bd40d781ae 0x8ec47d87368827)) (q (w 0x19743b744178cba 0x96c12e83a8885f 0x118e3d086c88883 0x1974114823b1151) (w 0x15ec21781850306 0x118e07c858108c6 0x1dca236c229082d 0x1c9c31183b70cde))))) (q (q (q (q (w 0x3bc26744718cba 0x106c3a944798cba 0xb6c0cc4483876a 0x105a0ccc74107a6) (w 0x12661148579015e 0x2c422b848308ed 0x105c1d8866f0caa 0x10e4393861b07c6)) (q (w 0x120e32e85bd0476 0x84a24cc3930931 0x84e057838109d2 0x55c1ef845f049d) (w 0xed4152854704d2 0x14e4058845708ee 0x1c3c27b866f0caa 0x186c2b684170762))) (q (q (w 0x16d42dd84bd0e4e 0x197411d82290426 0x93e23184988427 0x16e41f3822908e1) (w 0x118c11d8393049e 0xa9632e88b0849f 0x120a1c0c8270af5 0x15a423680af0452)) (q (w 0xe4c2c0834f08bf 0xd141bd81990756 0x118e2c2824f0882 0xd3c2c0845f0b09) (w 0x15a41bd445f86f6 0x1d4c109446d868a 0x19540588457076a 0x10e430d84170762)))) (q (q (q (w 0xd3c114865d0476 0x103c20a83cd024e 0xe4c2c0846d0802 0x161416a82db058e) (w 0x11041d5839308be 0x118c12783450752 0x1954391859c8163 0x84e32e861b0e1a)) (q (w 0x2104399424f8726 0x35a163c65d0b32 0xe4c163824f0e1a 0x93e0fc848481af) (w 0xb1e2e9885f0b29 0x1c321a6c65d0699 0x69c39a43cd8b86 0xfa441444178e36))) (q (q (w 0xd04374445f86be 0x2c42bf446384be 0x1bec12586f688db 0x15fc1e1821c8497) (w 0xdea23bc7a10ece 0x36423b8441068a 0xd161d580b70162 0x190a23bc1a31045)) (q (w 0x1f2c10d84838ece 0x1f2c3e044998afe 0x2dc0588498897f 0x1a0c07344998756) (w 0x12fc09a81a304fa 0xb1a267c21d0436 0x60440042c78ffe 0x219a274c65d0af6)))))) (q (q (q (q (q (w 0x13a4241813b0e2a 0x87410d81270346 0x2c41f286d10afe 0x16bc2bd83ab016e) (w 0x15fa09dc499068a 0xeac05b80b1099e 0x68c2d786228347 0x32c1c9813b06c6)) (q (w 0xeea09dc65d068a 0x149417e87530152 0xe9c386836f06e2 0x162432e87430efa) (w 0x200c1a785810af2 0x87423b821a8347 0x10e41c981a2868b 0x19a21f2c13b018a))) (q (q (w 0x21cc23683e5034e 0xf962c2813b018a 0x188c1b1845f0df5 0x16bc0d1865d034e) (w 0xe4c2bf8439018a 0x117e1f2813b0162 0xa9c3f080a90635 0xdbc1b8822f013a)) (q (w 0x174c31183b70e4a 0xd3c2f785b5121e 0x19742d7857b0872 0x1c341ad82ea813b) (w 0x1d4a153c65d0552 0xa9c135831b86de 0x143c25880c10152 0x186c1b1828b05fa)))) (q (q (q (w 0xd3c31183a708f6 0x9ae32e80470872 0x19bc27781bb0a41 0x60c1b7837105fa) (w 0xe9c3938497030a 0x8fc2eb87250c46 0x11c42dc42a78cba 0x1e3435582210646)) (q (w 0x8fc2f082a7034e 0xe4c22f85eb0b92 0x312153c3e50162 0x4ee15388730276) (w 0xdfc41283630501 0x17742f282a90e1a 0x2242140c65d0726 0x12fc1a280510316))) (q (q (w 0x68a153c0c5016e 0x110414082a70872 0x71c18480b10756 0xe4c09d83d50abe) (w 0xc24220828110fa 0xf542af80b1038e 0x34c1f141a38276 0xa9c43e88030503)) (q (w 0x2c41c981a30afe 0x157c0e383090756 0x17920d1c13b07aa 0xb1a153c5dd079a) (w 0x105c2e085690426 0x9ac04e421387aa 0xf540e3830907c6 0xc2410985af0af6))))) (q (q (q (q (w 0x2761ea8417038e 0xe4c2b480d7058d 0x170404e82810612 0xc240d182a7082e) (w 0xeac0588393038e 0x161409d83d50abe 0x2c613e8640813b 0x35e13e810707e1)) (q (w 0x4ee2be807d0ae9 0x68e12882210439 0x84e16d82d50cf1 0x27410984630751) (w 0x21cc128421388da 0x7ac01288e684d7 0x8d405b80e704d6 0x1fec10d80c90442))) (q (q (w 0xd7419684450016 0x9632e849709de 0x175439280ef11c1 0x1a841f984370302) (w 0x15a42be865d03ea 0x118c012836306f6 0x10542078127028a 0xb6416d82d5084a)) (q (w 0x11b41d584630752 0x84c2e0857b0882 0x16ea012c09d0332 0x249a135c0ef0b2e) (w 0x92c37d837b01fe 0x109420a81450542 0x118c1d482db05aa 0x9404e81990882)))) (q (q (q (w 0x15b2012c46d0426 0x1974369409d8cba 0x66632e855681ff 0x7a40f5818d09cd) (w 0x2fa109c105101e 0x197406140bf8cba 0x92e32e83528187 0xf1a140c65d0795)) (q (w 0x197406042a18cba 0xa9e32e83828183 0xd5a163c65d0791 0x19741ac42d58cba) (w 0xd4e32e83548647 0xb9a1aac65d0709 0x197417542e78cba 0xd5e32e861c85d7))) (q (q (w 0x188a1acc65d0acd 0x1974384435b8cba 0xe1632e87308707 0x12f21d4c65d0c3d) (w 0x197439343ab8cba 0xf2632e861a878f 0xc721e5c65d08f5 0x19743a3431d8cba)) (q (w 0xb9632e82e4879b 0x1892136c65d04d9 0x197410743e38cba 0xf9632e8626841f) (w 0x1e6a20bc65d0f05 0x19741d344258cba 0x110632e856a874f 0x842222c65d0ac9))))))) (q (q (q (q (q (q (w 0x197439242118cba 0x118e32e88be88bf 0x23ba236c65d0ba9 0x197433344778cba) (w 0x35632e80d488f7 0x1252241c65d1201 0x197430744958cba 0x5a632e8168892f)) (q (w 0x246a155c65d0555 0x197435044998cba 0x133e32e887a897b 0x14b20afc65d02bd) (w 0x197401444e78cba 0xdfe32e837e8053 0x16c2274c51d05a9 0x79a03fc07f066a))) (q (q (w 0x198c19143358046 0x43e00f810e8a03 0x14260bc87f902f5 0xb1a296c2af0cb1) (w 0x13ea2a3c2fd072e 0x5b22a6c33900d2 0x17427d416d822a 0x454405433b8676)) (q (w 0x5bc03080310032 0x134406180c102e2 0x148a2a9c1b90966 0x5b444e45578656) (w 0x9542a9825282db 0x17405f455389ee 0x23fa02ec0790122 0xeaa03cc4f709a2)))) (q (q (q (w 0x144c37c45598966 0x152c36780e68a27 0x4141f8454b827e 0x7940ae83ac8abf) (w 0x69c37d86fd0f1a 0x69e28e83b882bb 0x15ea1d6c31106a9 0x12b41aa45658316)) (q (w 0x159e42d857a895b 0x12b605784ad0485 0x13ba2b5c39b0ed5 0x1b8a2b6c2510736) (w 0x1474191458d8cc2 0x165e40a83c68b1f 0xa822cec2b70721 0x22442bd459f8732))) (q (q (w 0x16962a183ca8b47 0x43e0bd810f02f1 0x121a2d4c06f0359 0x6d424345ab80c6) (w 0x16be0a081a28b5b 0x15ea2dec1190ea1 0xd9c28145bf91ba 0x5542de436586ca)) (q (w 0x170e27483c88b83 0x6f435745c584ce 0x24408b800f02aa 0x30c049825500ba) (w 0x45e228844080bb 0xf1a02ec05d04a1 0x169420441bd904a 0x1106168841e8813))))) (q (q (q (q (w 0x16963eb81450d81 0x22e22e3c18b0ff9 0x152434a45c9856e 0x47431945cb8012) (w 0xbaa0bdc14102f6 0x14041de45cd808e 0x1af41c845018116 0x21640bc45cf871e)) (q (w 0xd4a2eac19d0092 0x27428d835b0fee 0x17c611f83c88bcf 0xe642f544e989d2) (w 0x10460a084108bef 0x11da2fcc5590485 0x4043c244778732 0x180e082857a8bff))) (q (q (w 0x92a302c74f0421 0x1b14439460f8612 0xda4150461b8196 0x187e1b482808c3b) (w 0x1f32311c1030af5 0x1c3a64625827a 0x18c600388088c4f 0x133a28bc23b0a2d)) (q (w 0x8fc47944cf8176 0x169600485a48c67 0x154a109c23b0425 0x8fc03c423b8482) (w 0x916122847880f3 0x11c223cc04b0a95 0x58c21442418482 0x152e02a889088e3)))) (q (q (q (w 0x662298c5310af5 0x7d42d8419986d2 0x18e60c185bc8aa7 0x94431ec6570c39) (w 0x192e341857a8c93 0x1b8a329c6610c89 0x18bc1af46579196 0x18be408881d04ee)) (q (w 0xd6a115c22b0839 0x6434e441d91c6 0x17ac05785dc8cb7 0x6ac226465d8b6a) (w 0x47439c444d865a 0x1c0048058823b 0x15662ac80c08cc3 0x17420d9c1b30ab9))) (q (q (w 0x7d41df466383ea 0x19d6133824a8ccf 0x19e62ec808b0b75 0xd4c2ec80810b35) (w 0x1a9c33c40818cea 0x1cb41a9824b0de2 0xbfc44c46798496 0x1bb233ec2a10502)) (q (w 0xc1613786c3060a 0xb9a203c4070775 0x4ac24a46838552 0x1a1e48385d68d0b) (w 0x15d2344c26f0f21 0x169c1ad40cf819e 0xb2416784048d1f 0x46c08a83e0859f)))))) (q (q (q (q (q (w 0xc841ba835c822b 0x17941e785e28237 0x1a8642885da8d3b 0xcea353c36907c5) (w 0x144417546bd851e 0x132e26581328d83 0x1f3a362c0550af5 0xb2428646c98c86)) (q (w 0x9a427d42c98066 0xc5c18788790062 0xeec17582cf050a 0xaa4341870d079e) (w 0x14941e585430a1e 0x32c44542698792 0x1fbc4328260862f 0x1436320857a8777))) (q (q (w 0x220a320c6a50d51 0x190408188dd026a 0x1eba320c0550206 0x49c3588219062a) (w 0x14ec1e78463022a 0x162c1e3854f0796 0x5240a6858302da 0x6e4110821d024e)) (q (w 0x15ec0e9856b069a 0xa8c43983ab09a2 0x190400686990db6 0x14a208ac15d0936) (w 0xcdc18b841b0fbe 0xfcc21b86c305da 0x10140b3841907c2 0xf3c34c82a308c6)))) (q (q (q (w 0x6040c1858b0b0e 0x14ec1d584f7022a 0xf643d883cb0a86 0x57424d86410af6) (w 0xadc34c41158b12 0x1c002815d022a 0x5364628584822b 0x186c2c283690e85)) (q (w 0x45608a85830936 0x79c0f481250f11 0x59e00387bc824b 0xf5a0b6c8a70af5) (w 0x158c20a41b98bfe 0x13c1a543158576 0xb6c21b4337800a 0x6240bc42db85b2))) (q (q (w 0x1fb21a5c103026a 0xec21e3c7cf100a 0xf862b6835b08c2 0xfb2202c4230829) (w 0x20740be84158866 0x1c0c0e34423820e 0x195c1de41c7865e 0x13dc25984e504aa)) (q (w 0xe4c1c785a688c7 0x20443ce87d48ac7 0x210c41745ff8fa6 0x4740ad461b820a) (w 0x56e0ba886903d2 0xe9a320c62d0b05 0x172443046578732 0x6140fd856a8b93))))) (q (q (q (q (w 0xf34032835483f7 0xd561e485250152 0xb4a0e0c1c10cd1 0x15b2334c2f90072) (w 0x1aa62b9868383ea 0x1482369c28d0b79 0x554145836f037e 0x184412884bd08ce)) (q (w 0xa2e1cd84ef013a 0x1b5e08181050051 0x13a22abc5570015 0x974182436d86da) (w 0x16c3dc8626860b 0x162a274c7fb0016 0xe5c25d46d99062 0xeec37f4395872a))) (q (q (w 0x1b7e21484368977 0x20e21a3c3470d59 0x5ee0a087e702f6 0xa82378c7a90b15) (w 0x1f3c2bd46f5910e 0x156602385588def 0x15642f581690bb9 0x33e06785788df3)) (q (w 0x162a09cc1890271 0xca42c5467f8cfe 0x1126224858a8653 0x162a225c44b0b15) (w 0x190c2c543d387a6 0xf6621c83d88c87 0x162a0d6c4390359 0xc942c543218642)))) (q (q (q (w 0xcbe197858a864b 0x162a196c32d0b15 0x1b842c541ab8356 0xf5e21c83d68dc3) (w 0x162a37dc6fb0b15 0x185c2c546ff8eaa 0xd0e1a1858a8c2f 0x1dea380c7570b15)) (q (w 0x10e426447038872 0x18d631a858a8993 0x162a384c7a30b15 0x1ecc2c547158fd2) (w 0x6be21c81ae8e37 0x206a1e0c4390781 0x1fd42c547238872 0x1c9e21c88488e4b))) (q (q (w 0x162a395c8350b15 0x205c2c546378c6e 0x1c1e383858a8e5b 0x162a198c3310b15) (w 0x111c2c547318fa2 0x6a60d4858a888f 0x201a179c43905e5 0x10e416047338872)) (q (w 0xa0e21c82828583 0x162a39ac87d0b15 0x10e40e547378ef2 0x96012858a8397) (w 0x162a25fc4bf0b15 0xd142c543898712 0x1ce621c884a868b 0xf1237ec6fd0b15)))))))) (q (q (q (q (q (q (q (w 0x10e42d243c58872 0x5760ae858a8b4b 0x1eda3a0c4390ed1 0x10e434c47458872) (w 0x1136226858a8d33 0x59a1ddc3bb0b15 0x10e40dc41678872 0x1b26364858a8373)) (q (w 0x162a323c6470b15 0x46c2c5471d8e3a 0x10e621c85a88237 0x162a2d4c9190b15) (w 0x12ec2c541c7838e 0x162e1e788788977 0x1b9e1af87450dcd 0xe7624d839d080d))) (q (q (w 0x1a52203c8430015 0x8f434147478652 0x88406280cb0e93 0x884341474d843a) (w 0x1d36466874c8d07 0xd2405a81cf00ed 0x1c61ae8071012a 0x86a03bc1f30ad9)) (q (w 0x25611e806f0d06 0x68a038c0710435 0x19140fa84dd09de 0xf641f680e902ee) (w 0x1b74038818d0356 0x32c33d823d012a 0x3243a68401018a 0x32c04a4071880e)))) (q (q (q (w 0x7d425e4095818a 0x8f41ae8363016b 0x101c038809507e6 0x85c110856c80e3) (w 0x6943c281eb02ee 0x32c2be868d1076 0x1c400580c50192 0x9d2038c6771086)) (q (w 0x239c2b540958656 0x8f601e86a2842f 0x15ea13ac25b1245 0x146c04e434980a2) (w 0xbc1d644078f76 0x11f405680c1005f 0xf8c1ad8285072a 0x12c420380850112))) (q (q (w 0x8121d6c3c90a4a 0x4d408741c98392 0x184c128410f81c2 0x76209ac1f508ce) (w 0x9b207ac1db01ea 0x7dc1c142058622 0xe0c0ea859683ef 0x1664188840708a2)) (q (w 0x7dc2be44dd8b22 0x41c0bf41f789ba 0x1f9c07344dd80a2 0x184e0fa82508b33) (w 0x20ba2c7c58f0791 0x216a0a0c14107b2 0x19ec0a081790fce 0x5dc2cc405180a2))))) (q (q (q (q (w 0x15ec064805101fa 0x50631e861280a3 0x11aa0bcc3f708cd 0x15a2ccc3530cca) (w 0xb1a159c3050566 0xae414a430591a2 0x7de24d81f68c7b 0xb3404886bd0125)) (q (w 0x19de0eb856a8ccb 0x15442b84350d25 0x10d6385844a80ab 0x12ea314c62900ad) (w 0x18a225dc3d3056a 0x18a615b87b904ee 0xf4c3dc87150c5d 0x19b6336861c8c5f))) (q (q (w 0x47a341c18b02f9 0x2b406041038206 0x3f4341411f8082 0x186630c859e8d07) (w 0x1232346c6bf0689 0x1ba2246c183030a 0xadc3704387870e 0x1a7e34f86e88d27)) (q (w 0x77c371802b0365 0x12cc27284ed077a 0x52e0a5857a8d47 0x98c13b850b0b05) (w 0x1ee414f878e8d7b 0x240038762853f 0x9841dd87748d7f 0xdfe1cc837e8dd3)))) (q (q (q (w 0x126c1bf80b50bad 0x108438082a3062e 0xc24194861707e6 0xeec36c83610212) (w 0x1d9c13e881d06c6 0x191c37f40b587a6 0xd7218bc3d3065a 0xdfe1dd86e90642)) (q (w 0x2c01c84210e01 0xdfc36580b5062e 0x11c11d437f87a6 0x5ac35143bb8756) (w 0xd5c1d5856b0086 0x12d211fc08b047e 0xd9c01580a9002e 0x101c1ab83cd0b1e))) (q (q (w 0xa1c23240178622 0x15ea143c3f507be 0x1c42bd41e383c6 0xd9e06c83b280e3) (w 0xeaa1efc49b0791 0x8b427343ab8936 0x126c1f1422d8746 0x47c3a5839487eb)) (q (w 0xf8c1ad84b105fe 0x1b7a1e4c49b0792 0x2fa0c5c0e10316 0x101e24d81db095e) (w 0x872257c2990eb1 0x15ea25ac237027a 0x14fc1fc44bf897e 0x170c17183e28c8f)))))) (q (q (q (q (q (w 0xbc435d42e38936 0x11b21f1c55f020a 0xf2c24886b70e76 0x126c03b446d8936) (w 0x184c30483bc80ef 0xd8c28543bd8936 0x182630c84ec8a17 0x5ba0b8c49b02e1)) (q (w 0x126c0b9416f8936 0x95624d825482e7 0x2fa129c49b04a5 0x126c06140bf8936) (w 0x30624d80c08187 0x7720edc49b03b5 0x126c12841dd8936 0x76624d81d884a3))) (q (q (w 0xd5a0efc49b03bd 0x126c1ac43578936 0xd6e24d835a86b3 0x1c3a30cc49b0cbd) (w 0x126c389465f8936 0xe0e24d83828d47 0xe12365c49b0e85 0x126c1cd43858936)) (q (w 0xea624d83a88737 0xf2a04ec49b0139 0x126c38643cb8936 0xf3624d83cc8dd3) (w 0x15c2270c49b09c1 0x126c0dd45718936 0x1bfe24d87de8377 0x1ae2380c49b0f7d)))) (q (q (q (w 0x126c1f246b98936 0x105e24d841687cb 0x225a1d3c49b074d 0x126c446470b8936) (w 0x111624d84448e1b 0xec21a6c49b0699 0x126c06a43b18936 0x120e24d848281ab)) (q (w 0x12f2189c49b0625 0x126c0af44bd8936 0x68e24d81a282bf 0x15aa07fc49b01fd) (w 0x126c02e456b8936 0x45e24d811680bb 0x10222e2c49b0b89 0x126c2d744098936))) (q (q (w 0x179e24d85e68b5f 0x11da2e1c49b0b85 0x126c32444778936 0x107624d841c8c93) (w 0x1a3a2cbc49b0b2d 0x126c2b6468f8936 0x17e624d85f88adb 0x9a20fdc49b03f5)) (q (w 0x126c1f042698936 0x118e24d846287c3 0x1be21aac49b06a9 0x126c14546f98936) (w 0x156624d85588517 0x1aa2353c49b0d4d 0x126c10b46a98936 0x50624d8140842f))))) (q (q (q (q (w 0x184a09ac49b0269 0x126c2c746138936 0x195e24d86568b1f 0x3d235bc49b0d6d) (w 0x126c1d640f58936 0x19de24d8676875b 0x23aa08fc49b023d 0x126c1dd470f8936)) (q (w 0x5e24d80168777 0x1f9224dc64d0ad9 0x1d1429141bb8376 0xda4125464d8f72) (w 0x1b842c1809d0a36 0xc9402b82630612 0x1c5615c87138722 0x82e129820b02dd))) (q (q (w 0x12c427b84d10182 0x181a129c5f10756 0x9dc3dc82b3067e 0x1c8a159c7150396) (w 0xacc38a8009009e 0xffc213404f8c7a 0x87c402816101c2 0xe9401a869f043a)) (q (w 0x72c1c786ed052a 0x1c5415c82b3009e 0x3860c0834c809f 0x19220b0c8f104a1) (w 0x199c2f241cb8aa6 0x14741ef42b38bb6 0x18f40268872867f 0xe4c1618444874b)))) (q (q (q (w 0x241c78741084f 0x1b8431e8035009e 0x19ac1ad46078572 0xf402b82630a02) (w 0x181c2c183a50c7a 0xe3c1a083930612 0x15e402782b90722 0x77a026c63d009a)) (q (w 0x6fc2e0404f8326 0x12f41db856b05fe 0x6fe06986a70752 0x76c359819309f5) (w 0x11a421d81da8327 0x7f424242b983ea 0x1bfc1a6856b0462 0x15aa1a0c39b09de))) (q (q (w 0x7541e643a58302 0xe5c19d41d58422 0xa84140828f001e 0x129432a80930122) (w 0x76c203802b09c6 0x76e03e80d10556 0xa0400780ad0cc9 0x24c05f864f0542)) (q (w 0x34425284b10caa 0x10ec38c400f80fa 0x9640cd80ad072e 0x127424f84d508fa) (w 0x4402f833d00e6 0x34404980910526 0x64c2ae4011836e 0x2b400a8397051a))))))) (q (q (q (q (q (q (w 0x2fc32782a10502 0x128c25384ab0a6a 0x11ac0ee81b70022 0x3c2ad84e30d6a) (w 0xdcc068807d03b6 0x99c36083de801f 0x560e0880e8023 0x126a02fc5bd08cd)) (q (w 0xb2c1d3407383ae 0xf7c28882fd05ce 0x24e3f2872e8123 0x90c38b80450119) (w 0x23d41e440d1823e 0xf7c258811f0e96 0x89408981868327 0x184c22f86450446))) (q (q (w 0x42413e83f0836f 0x2d617980b48213 0xd820a9c153083d 0x5fa0e0c35f0e8a) (w 0x1ee2091c17d0246 0x1144232417d86c6 0x75e11d83aa82ff 0xf3207fc4d301fd)) (q (w 0xcc20441db8152 0xd2c2bd42258062 0x9660f5856c8487 0xd5a0a6c18d0299) (w 0x11bc2b6427d85c6 0xa060ff835b0752 0xd120bdc17b0af5 0xd4a147c68d046e)))) (q (q (q (w 0x1844247851b0572 0x1df41d681a68527 0xa862d7857a834f 0xa1410284f90729) (w 0xd6c1fa851d0772 0x15c42dc420587be 0xaae2db85bb0b6a 0xe7c17f845b0639)) (q (w 0xfd428d850f05ca 0xae604e83cb06b6 0x10406080330021 0xb9417f867503c2) (w 0x224259851b0a1e 0x2741e5835b07ea 0xce13385c50756 0x20620f0c8550af5))) (q (q (w 0xb2e1f9846b0c42 0xb8e2f085df0d95 0x1b2a0d3c369034d 0x177c01942e586d2) (w 0xce2c185b30bba 0x5c241856f06c9 0x6240874205840a 0x81401785f8821f)) (q (w 0xf7c29285d10d0e 0xbc0458016805f 0x48c40740178b06 0x48e06d809a805f) (w 0x10242b581f50bb5 0x816249861c8313 0x1622173c6ff0fc1 0x54017433b8d6e))))) (q (q (q (q (w 0xb84153402f820a 0xf401742a7874e 0xb861ef84b10182 0x64a19ec585120a) (w 0x19542a385d10e42 0x6440db419387be 0x17e118805e836f 0x114437f856b0e42)) (q (w 0x2bc34386630c26 0xeac27b83df0caa 0xa9a1a5c39b0aaa 0xf7c25880c10732) (w 0x1a041ed834b054f 0xd2e19e80bb037a 0xd2c2f081b70bad 0xeac27284f7067a))) (q (q (w 0x22ba0dbc10d02ca 0xe6436583e10ae6 0x151c390823b030a 0x15ec02383df0caa) (w 0xcf608683ab036e 0x114c111813501ed 0x140c3f084c307f2 0x122c23e84810a7e)) (q (w 0x1732111c1850032 0x13fc24482ad0036 0x8360b9820d07a2 0x6140c182230d6e) (w 0x133c10580ab014e 0x178439080910ab2 0x15ec023833d07ce 0x195427b84d1036e)))) (q (q (q (w 0xeac2a784b10a22 0xf6c05d81bd07be 0x108c13f41b785be 0x4142af876506fe) (w 0xc5c00542ad87a6 0x167c0a184230bbe 0xf4c1ef8655015e 0x6f434082a7036e)) (q (w 0xc6c37442df8176 0x167c2f2861d076a 0x2bc05485470732 0x6dc16f82a7062f) (w 0x195405d81bd0d02 0xdfc2ef42df87be 0x156446183170d96 0x12c432a82df0af6))) (q (q (w 0x21ca0dbc1b707be 0x24a0dbc1b70176 0x7ac2eb8093912a 0x184c12087210dfe) (w 0x8a432a84f7076e 0x17841ef83ab085e 0x6de05d81b707ce 0xbe0178661035d)) (q (w 0x84e05782290425 0x15ea16fc03d0c59 0x2ec32e82e10df2 0x5f42c14317836e) (w 0x69c1cc835b02fb 0x199c2e94317862e 0x198c1c1433d8bba 0xd2c16f85f88697)))))) (q (q (q (q (q (w 0xcf400b87b906c6 0xf6c18b83ab09ee 0x6dc2c04017836e 0x5a4109857a836f) (w 0x84e2ef859e82d3 0x10da0b4c1690afd 0xfcc361805705ae 0x11ac1ba83770302)) (q (w 0x13dc308859304aa 0x35429a852f001e 0x174433183630b3e 0x12b41848522801f) (w 0x196417b82a3007a 0xc84291405784ee 0x9dc00780570d86 0x5a40db80170f72))) (q (q (w 0x243408c8486801f 0x18441188255048e 0x2a422c84f709ca 0x66429a852f0282) (w 0x177c10983990c12 0x5c2e886630b06 0x11dc2c1401782d2 0x1ada007c00f002e)) (q (w 0xfc417b80e9007a 0x3e0078584802f 0x1e3c1b180e90595 0x3a02bc7b90fa6) (w 0x15ea007c0bb10e6 0xa9a0a0c55905c2 0x2be05783df0a4a 0x5a61b187b90bbd)))) (q (q (q (w 0xd8c1b487b90b05 0x6de114856c8333 0xbe05d8105005d 0x2ac05382230419) (w 0x13441ab83df0a22 0x15640c181850756 0x94c2c087210122 0x15fc017857b0da2)) (q (w 0xe6c0de852b0a9e 0x10041be83db0176 0xe84163402f801e 0xb9c217410585fa) (w 0x11ca106c043115a 0x114437f84450882 0x82c0c281830452 0xeac26884f7041a))) (q (q (w 0x3d2105c39b0ac2 0x3d626283d109be 0x3d2017c02f0af9 0x464148814f112a) (w 0x4d4328870109c2 0x1144017819103ea 0x15fc21783db0452 0x82c2ac402f8802)) (q (w 0x15fc017858101eb 0x8bc02f402f8802 0xd2c2b6855506e2 0x17e22886630736) (w 0x8ec0f581f90125 0xeac0df835b05fe 0x5ca049c3db0d4e 0x24a08cc0f70062))))) (q (q (q (q (w 0x2ec156857b0a4e 0x24c33181be8127 0xf6c25d85830bbe 0x93a049c02f001e) (w 0x6140c181bf115a 0x9f42ac82530112 0xab42bd8369008e 0x12ec2c1809307b6)) (q (w 0xd9209ac02f001e 0x11429587dd020a 0xd5c13e839b079a 0x12ec2c18135119e) (w 0x116049802f001e 0x145444a82850639 0x14741cf87e10fca 0x1df4217824103f2))) (q (q (w 0xda411486a7076e 0x9b209ac37d0127 0xc2414682cd0972 0x111c235861f0c3a) (w 0x115c28c86110caa 0x13bc27984f5089e 0x8a41ed83bf0c32 0xab42bd419186d2)) (q (w 0x6444878135037f 0x177400784bb0b06 0x139a017c02f008a 0xda43cb83930586) (w 0xbc00786290b06 0x4d61b484e6808b 0x16720c8c08b0525 0x172439f800b065e)))) (q (q (q (w 0xbc026804507a6 0x1872017c0d3001e 0x1c0a022c39b0a56 0x1aea105c25d0a8a) (w 0x16201cc0b90072 0x1ccc1c58039006e 0xf6408480bb0dae 0x18fc089865a8073)) (q (w 0x92435b80ab014e 0xf6c07a8141008e 0x2e61d584d103a6 0x22b4236801906ad) (w 0x12543f08195041a 0x8a421786ff041e 0x13bc05c85ef0256 0xe42bd40b98736))) (q (q (w 0xbc00784270172 0x157c19a827e8073 0x2e440f857b03d6 0x155401c873d07e6) (w 0xbc2bf83d90736 0xe412d820a8073 0x109c01783d9001e 0x174402f845e8073)) (q (w 0x8ac0fe818680bf 0x2e622883bf0dfe 0x24405580a70445 0x11c12486b70ab2) (w 0x14ac27787210172 0xeac268839b0ac2 0xcf4159805f085e 0xe41cd84ef07b6)))))))))) (q (q (q (q (q (q (w 0xe7c4554039805e 0x2ec439803880bf 0x140c1b7867c8073 0x3da053c1050e42) (w 0x10c29b870d098a 0x7f4146853c8157 0x11441c1839f08ca 0x5a41ad83f5059a)) (q (w 0x2e61cd855507b6 0x3d63d8804d0aad 0x2ae12980ab0699 0x1194239828d1155) (w 0x8a4228842f073e 0xb341cd85610aaa 0x98c307838a8213 0x1474026855f07c6))) (q (q (w 0x2424236411387be 0x4ac0fe81f90156 0x1dc42e18089077e 0x44c2bd801704c6) (w 0x187417d83930212 0x13dc1ed83690d4e 0xe6c29583ab09a2 0x2e40e983df0a3a)) (q (w 0xf6401c80f50b06 0x1b4a00bc00f005e 0xea425e815508aa 0x198c1fa845f0c26) (w 0x2ae1ed81690ba2 0x15e2be81f500ad 0x160c1b481910af9 0x2ac04e83d900ae)))) (q (q (q (w 0xbc1d584f7002e 0x5e05d88730072 0x3a017c3290a45 0xeda01cc0170e5a) (w 0x203c0f580578452 0x2ac049857a8157 0x15fc00b800f06fa 0x2ec43980390b06)) (q (w 0x15f40fa8056801f 0x160a007c00f0afe 0x118c1d540178e5a 0x15e0b380288073) (w 0x562055c3d70b92 0x195c365872106de 0x17842ee84510732 0x2e61cd85610a56))) (q (q (w 0x1f7424a81fd02a5 0x8a41df86ff08e6 0x13bc2288105014e 0x3d61cd85610a56) (w 0x3407a85f70fd5 0xe6c2b080b90052 0x2bc33385d681eb 0x13bc05c80f5067a)) (q (w 0xcca057c00f0736 0x1564030838d032e 0x15ec0a383870492 0x74c0148057000a) (w 0x5e4354405787ae 0x136c02b85d10cc6 0xcc22880a70dfe 0x13bc05d85e30bba))))) (q (q (q (q (w 0x15441cd85550a56 0x11ca019c00f013a 0x8a4217847500be 0x10043908451020a) (w 0x15e1cd85610a56 0x11cc0fe83a11181 0x10bc37f847500bf 0x15c39c8229077e)) (q (w 0xe6c2b084ef0802 0x11cc0fe88c080af 0xad402b80328173 0x3c1eb8401015e) (w 0xdbc1b881588067 0x15841cc86570d96 0xfdc48140578736 0xdc43098467022e))) (q (q (w 0xd2c2e886630832 0x178415b80ab081e 0xf5c2f1845100ae 0xe6c2aa84ef0802) (w 0x1bfc02f82408157 0x1144114842f077e 0x2ac1cd856109de 0xce019800f0802)) (q (w 0x45c1d3841b0601 0x136c27e8895014e 0xe9a02fc4d709b2 0x240c1b78529059e) (w 0x141c1a584670462 0x65c0e981f50c26 0xa1c21f806b00be 0x14e42a885410dfe)))) (q (q (q (w 0x6f427b86550aaa 0xf7c20b839b013a 0x178c34e83ab08a2 0x7e405c405f8bca) (w 0x9042b685610742 0x2ae114839b085e 0x1a12057c8a50051 0x2ac057857b1166)) (q (w 0x7e40fe847302ae 0x15b42b0818103d6 0xa4006839b085e 0xa1c29040af8452) (w 0x7f411586a10bb2 0xe841cf81f503f2 0x2ac2aa85610a72 0xe6c04e82410ada))) (q (q (w 0x114405784510452 0x2ec007803300be 0x7ac36b81e68067 0x5e045801680bf) (w 0x15b4055c1eb0c09 0x2484057c57f0452 0x2ee333857e8173 0x3d61cd84ef0d0e)) (q (w 0x4c2082c1930bc1 0x10bc1df849503fa 0x156402081050452 0xe6c27786ff0802) (w 0x12c407a80c1079a 0x195a020c0b907be 0x98415882f505f6 0x174403e85930236)))))) (q (q (w 0x1f61f5826f0bc2 0x7fc031802d0119 0xefc3338211092a 0x10419e807d0452) (w 0xf34060803d0026 0xf7c27784b101ea 0xcc1a780b90736 0x10448f82e28083)) (w 0x3cc2ae407d815e 0x13b43718247015a 0x178c2f085d10cc6 0x7c033001e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(7,51513386145610213346808340499558301727),(8,463918595677175822),(10,127005875413167),(11,986350994248163351),(18,995415378846400626),(19,65289373785574159936553094),(20,15436537990),(23,1040451924875927666),(25,102262299164703),(28,391843957598060575),(32,8670951617572238524447),(34,6174728224),(36,100617059385513),(38,14698537099),(39,11437499269896189689875),(40,69823362131476081516896302),(41,1040445877024710791),(42,127007485976711),(43,63778788696096),(46,53174921293816299727917475598088454154),(47,12282355769),(56,118210050646062),(57,6899883954540231524375),(58,121508719665298),(59,32989040082969),(60,15975704552955713945614),(62,8670951601629118595103),(63,963870386419859479),(64,846820506821127387566534443087),(72,43435876941838),(73,34457706664795805527048223),(74,127008291610771),(75,282266651374322594358569009170),(77,6789158511833712328838),(78,420),(80,1245217),(83,224323995033632),(85,824191721117523994),(88,1044962121572802695),(89,27202970889757340920266758),(90,8671010166018608849031),(92,981886985629335583),(93,175934343143456),(95,1288047087694594070),(96,1288047087694594062),(97,1288047087694561294),(102,10604478497),(103,10604445729),(104,47521746761534239977301490485610872850),(106,5906038813),(107,1040455773166362759),(111,222104838832168),(112,11878760480),(117,31131758528153741401669642),(124,1302561),(127,972895723186774042),(129,71032730817071915745009831),(133,8523413684433464967302),(134,33),(135,1035930730847658157),(138,963884132261617799),(139,7718404188),(140,50184320121860138040179832348880232454),(141,118211795427442),(142,12282372265),(143,10551947481160811274251),(145,55616786519936221746200710),(146,1049441529796853926),(154,517964540521447456),(155,1058470171138973835),(156,129204361732262),(157,100065758928919),(161,129207784300683),(165,8633913992795328397358),(166,1666451720907939927),(173,6752305564330484711562),(174,12550856818),(175,5905842205),(176,175934074748960),(182,932345739991900206),(183,1360113478899417102),(184,1360113478899384334),(185,1360112928808026126),(189,129205166784558),(190,127007485272150),(191,206715904393304),(196,70728875503692085631205408),(197,8634121175972521042089),(204,15503843417),(207,116010826260627),(209,1441254696504721440),(211,517963990765404191),(212,995410978651922546),(213,102816350888050),(214,819754100241612915),(215,837770147146121331),(217,34456525938062699905761286),(219,3959881760),(220,8375664083211111260275),(221,122115528747776027486707744),(222,3408030),(223,8671010159419391361070),(224,981902929555505267),(225,12685074613),(227,124259511984242),(228,103916265455784),(229,55011954377971918168129566),(230,103366643671179),(234,18136064266755552825303066),(235,216198622784774158),(236,1396146674501828646),(237,409845160357314579),(238,1396146674501730326),(239,1396146124410372118),(240,1058470170803527726),(241,1040432681274720302),(251,8043600154840147886167),(253,25841274978329),(258,486439343129853984),(264,32989308665882),(267,100065759068192),(274,58830448975883),(278,517962339618914333),(281,1278013),(285,15975096566455256473614),(286,113812741693455),(287,282276625233717865230715060255),(289,842273747243163694),(290,463901001343385614),(292,355810211233259542),(293,1540279456911474758),(296,175925887434784),(298,175925618933792),(300,12415631392),(308,34760565381073707878440974),(309,69519064483545852848431127),(312,1040448076048335047),(313,113812943519879),(314,14564303000),(320,5905842201),(321,69521278376644494291419251),(323,13873563895874768879689),(325,31435060024824660784119840),(327,842269348861288562),(330,120410416431246),(331,118211728785560),(332,15638126793),(333,1053962174002225353),(334,127007620407462),(335,1040455773166624969),(336,11806974655894640771104),(338,3383355),(341,569518312424578215683681878046),(345,11806970151753713795104),(348,34457706669314800465002528),(351,71032730812578762820239498),(352,981902930159394931),(353,1523773),(356,32039854998553744164143110),(361,8634058125027579117706),(362,1540279456911376406),(365,127558181560496),(366,71334740879533037279838348),(370,6107619360),(372,12322888959833724805134),(373,1504245711217672206),(377,981902925864427635),(386,193528676876320),(387,14295900366),(389,846779546565206150),(390,120960977658003),(393,3948013102772724670478),(394,1062978718636040331),(397,34457669766817254566592530),(400,118211795902578),(401,1540278906820018198),(402,120410819158130),(404,120410953375858),(406,118211661160562),(407,120410684416114),(408,8338910223695174844530),(411,8486434621845811880075),(413,11142887295272121319438),(415,343),(416,26038632480),(417,124259109585010),(418,846779546028277874),(419,16443449533),(420,87420772081710),(422,4026925088),(425,1540279456911474710),(426,409868250168680467),(427,17594266599438),(428,3221487645),(429,6174736416),(435,12987232994852973764640),(437,1540278906819895321),(438,391851653642526742),(443,119311441690777),(444,14564376781),(447,129208120172658),(448,100617260425262),(449,7718240312),(450,30790016974870),(451,995415928602198219),(452,990912328974811250),(458,213311497658440),(461,413),(462,481935193209544730),(466,11878727712),(467,6174670880),(468,7785349176),(469,432),(472,7785373756),(473,193524516184096),(477,355810761995714591),(478,3210003715041821712398),(479,175925820325920),(480,842273197621600371),(481,94018915680390),(482,70730241085243671257890931),(483,1058448728514723996),(485,424),(486,17594266632214),(489,129208120270962),(491,15436898419),(492,15705333875),(495,428),(498,517972787932479526),(506,5906235424),(514,129206173671594),(520,1062978719843836079),(521,11879686190),(522,127008761061542),(523,63779392733266),(526,10469703712),(527,4021867631414115401768),(529,127008761045127),(530,3691380761),(534,129207784317098),(535,3959816224),(538,995410979054829682),(540,950359589014364275),(546,7718273084),(548,134155586650226),(549,134154512908402),(550,1017931725836279922),(559,3691380768),(561,15975272211790069760031),(568,130307833036989),(572,842272098110136459),(573,463901001410535438),(574,213856219643910),(575,203417369329714),(580,222652312666118),(581,224851335921670),(582,224853617942575),(583,3449143),(584,3481903),(586,32989308600346),(587,193524247789600),(588,193528677466144),(592,27504981078318701862936582),(596,932341891634348167),(599,127008023060646),(600,3514655),(601,3547423),(602,129205167038621),(603,129206509478058),(605,1058472920723677298),(606,6980042808),(607,846779543276372014),(608,3186983),(611,3186987),(612,1040433780785995891),(613,14905446625006609326090),(614,3350827),(616,3547439),(618,3186995),(621,3350835),(622,1040427732599824519),(626,3547447),(627,517964540588556320),(628,65289927201415417851666570),(629,208914927550524),(630,10551929453568162258970),(632,71032730812578761746538634),(635,3547457),(640,26297162157928485549760526),(641,224306009833544),(642,3318099),(643,1612345298024587305),(644,8597218666330316988586),(645,977328952593276959),(646,1044962120431624238),(648,3514703),(649,1035928531555958927),(651,1441184320109936669),(653,3449175),(654,3514711),(657,127008023134415),(662,8523382168583667310797),(664,932341891298746414),(665,118211594018951),(667,1823983689688825871),(669,3481959),(673,3481963),(675,1585317101915709472),(676,1053958323832209555),(677,932341891634372743),(678,28110587807869520008265734),(680,3449203),(681,100066161795102),(684,355810211233259546),(689,13557268573),(690,11879653422),(691,12081045550),(692,10671595673),(693,3758489632),(694,4026990624),(697,27448025128),(709,109412029908202684592807978),(710,11843201539279130247199),(711,47834259308566),(715,63779392602162),(716,3837319131933054533654),(718,129207314825423),(721,792726452680319022),(722,1058448728984215667),(723,14631010397),(724,124259244064882),(725,34456525915544702910005271),(726,34456636623030742931537938),(735,932338592495231022),(739,127005338452137),(741,8634062628076712738963),(742,12322780866295170981919),(743,120410215104668),(746,6899906540717217235110),(755,986336702744494102),(760,3506223),(763,119860592615502),(767,69823804979453883109982376),(769,127005875298350),(773,126454038577241),(774,8633787858466026315806),(777,175925887426592),(778,119311240405144),(779,1058473471284658290),(781,69823804974949733793915039),(782,193520221216800),(785,100616522227758),(786,129207784399021),(787,1035930730914758803),(788,1058472920723677391),(789,12282380345),(790,127008023109774),(791,71032915266509249380204658),(792,1035948325248549011),(793,1441251940343603232),(794,102816686727282),(795,8670816494190054449266),(796,3874275662226906292271),(797,8486322025257252274310),(800,127007485706326),(801,842271545871089778),(802,170427993702438),(803,1837526379173314600),(805,127006881947694),(806,8523377664983972331635),(809,176475307655206),(810,3514721),(811,6107562016),(815,6107578442),(816,113260302065807),(819,175925820317728),(820,8634058125027579355278),(821,117659958714422),(822,188572418891808),(823,3416445),(824,128105185640615),(825,842267148361449518),(827,247724370401951767),(828,846820507706706249576388157522),(829,13892968607),(831,1062978720179241074),(833,127005338443918),(834,481918149437284378),(835,8043618185727237677083),(836,8670938105125499658439),(837,932347939015483531),(839,119857237131296),(840,129206173802669),(841,1058466323385409650),(842,1053962723422486666),(843,846779546564903046),(844,986405979695497331),(845,995399433578709153),(848,8634112154473641828406),(849,175925618802717),(850,12550873269),(851,5839126560),(852,224853819195424),(853,1053945129088696458),(854,16443408573),(855,1918659564040838266886),(856,32340684347767820887670790),(860,69823804902827260046139414),(862,8523328116583991533599),(863,113261375905939),(866,113809051148334),(867,129207784038539),(868,8670811983990337093746),(869,6107627552),(870,120410953302163),(871,96218677321870),(872,113260301246479),(874,113810124955694),(875,12282355879),(876,1058472919313989746),(877,13892837511),(878,1035946125889749135),(879,8634121175972521050284),(882,972895731240788172),(883,65894390160753530367959155),(884,481935743771099215),(885,96768432914478),(887,118211594543239),(888,102815746908274),(889,12416557208),(890,193528140103712),(891,129205167079470),(893,102816619479154),(894,102816619511922),(895,21475270688),(898,14698561741),(899,8670956105778502721650),(900,120410080436338),(901,747805852612901954708832616486),(903,14630453280),(904,130304812982440),(905,120410416431218),(909,120960977100914),(910,1058448729051324530),(911,127008761110697),(912,193519348686880),(913,69520097640890996618289267),(914,103366643572850),(915,6936818046562150269043),(916,100616656593031),(917,986406527370879090),(918,14698602610),(919,127005942538286),(920,1058472919582457970),(921,950361788238839923),(922,124257364795506),(923,8080642274973436698738),(924,113257550340174),(927,1040455772629491847),(928,842273197286113395),(931,8634062633025789837426),(932,4026982432),(944,129207382007947),(947,127008090284167),(950,129205234262155),(952,12618090908207934595091),(959,129207784562893),(963,842273747645841542),(964,842273747646120104),(967,1044962122311327951),(969,120410080870557),(971,129207382008015),(975,121510599155912),(978,1058460275534569670),(982,2877899250978160459782),(986,1044962121035997319),(988,127008090284239),(994,1058472370967634059),(996,68613440138143526198296711),(1001,1040455773166624934),(1002,118211392684167),(1005,3283862758277888966696),(1008,213308745850927),(1009,1824007878944710662),(1010,222104838873135),(1011,12550840490),(1014,129205234262191),(1016,896312544523829383),(1017,127008761045161),(1021,118761685377159),(1030,129207314800782),(1032,69823804979453883109982342),(1033,164380478373928),(1038,127008760782983),(1040,203421664567378),(1045,7933045809332352131214),(1046,986399381686542483),(1047,8523413693231168536710),(1049,842274846889312426),(1055,102815948431406),(1057,11745353863),(1059,13355966599),(1070,129207784300717),(1073,119857371389982),(1077,963870386016690230),(1078,14362542169),(1079,14094139485),(1080,117658348101662),(1081,1294369),(1082,7600878300365559554063),(1087,842273747042107549),(1090,101167351849095),(1091,1720409),(1092,126456051392551),(1098,27179851848),(1100,27381178440),(1103,102816485187731),(1105,8523413693231168536719),(1117,418874351254118447),(1123,129205167022126),(1124,96768164479022),(1128,1785949),(1129,96768433111086),(1131,102815948193838),(1132,222853085496267777941774155791),(1135,10552357313124948500506),(1138,102816485367922),(1139,12215058489),(1142,1040432130646196270),(1144,1491001),(1147,27448025145),(1157,1277985),(1159,113261912113209),(1163,8486470663288825249975),(1170,1058470170803527819),(1173,13892837515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x84424a8085012d 0x199c0fe8687079a 0x3c114842f077e 0x12c424786ff00fa) (w 0xe6c1ef809d09de 0x10601980410b06 0xe64365836301fd 0x13bc05d85d080fb)) (q (w 0x1a1a046c0b90736 0x3442eb40978cce 0x18c01680130f5a 0x1254060868503aa) (w 0x23c04b83cd0422 0x23411483bf11ce 0xacc1ef84b1069e 0x2e4020839b09de))) (q (q (w 0x3e37f800e8027 0x160c007809711bd 0x13bc258848f0026 0x2e41cd83df013a) (w 0x11f43f28340801f 0x13bc37f803f0a6e 0xb2417540138736 0x15ea016c08905d2)) (q (w 0x8a42b6809300be 0xcc396858306fa 0x2362007c57f001e 0xce1c2835700ce) (w 0xe6c27786670af9 0xbda007c00f0afe 0x1b92020c2f50d12 0x34c007405f86ee)))) (q (q (q (w 0xce01983cc801f 0xfd2046c3690bcd 0x23e35e8357047a 0x24e17c87f10c75) (w 0x17aa04bc07d0bf5 0x6cc0ee40af80fa 0xac077804303be 0x53c24484ca8057)) (q (w 0x2f4122847b0062 0x30a05cc083010e 0x12cc27280bf0056 0x2ee1c983a68057) (w 0x19541ad861d02f9 0x114402b40bf87be 0xabc16c83888187 0x195424c40d18a5a))) (q (q (w 0x2415e869881a7 0x3d62fb861c81e7 0x182a07fc6cb0571 0x1652082c3630f72) (w 0x21b2040c36b0102 0x41c2bd4105820a 0x3ee07d857a820f 0x52202dc16500b5)) (q (w 0x4fc2bd410982ca 0x12e025857a8227 0x15ea095c1770af5 0x5d42bd40fd81fa) (w 0x4fe345857a8263 0x15220a0c6cf0af5 0x1f242bd414782ca 0x53e1e0857a8293))))) (q (q (q (q (w 0x1c8a085c1650215 0x594408415382ca 0x55e278857a82ab 0x15ea0acc85d0af5) (w 0x20cc2bd41678cf6 0x5d63f9857a82d3 0x15ea0bbc1650c4d 0x1cdc2bd40498092)) (q (w 0x5f6185857a82f3 0x15ea0a1c1430af5 0x5943554187868a 0x35e06b857a8323) (w 0x15ea058c0b10af5 0x59428941938a12 0x6ce3f6857a832b 0x15ea0eac4790af5))) (q (q (w 0x4dc2bd41df8822 0x7e60b285ca826f 0x15ea0fec5c70af5 0x17542bd41ff9086) (w 0x8362a5857a8417 0x15ea107c1650bfd 0x186c2bd415b82b6 0x84e364857a8423)) (q (w 0x15ea111c3370af5 0x108c2bd422b878e 0x906254857a847b 0x13a209cc1390af5) (w 0x1b5c2bd424782ca 0x94e39f857a849f 0x15ea087c10f0af5 0x1542bd425d89ba)))) (q (q (q (w 0x9b60b2862e80ab 0x15ea081c1030af5 0xa3c2bd426f8d06 0x5960b286be84fb) (w 0x15ea0c5c18b0af5 0x24c2bd4015802a 0x3e00785788127 0x2a02fc11b00bd)) (q (w 0x34c27a42858d8a 0x4ac15f873081a7 0x71c0b3882f0192 0xf4c11e800b06fe) (w 0x199a0e3c3d30286 0xa362bf839b09de 0x77411781850b55 0x13bc128856b03b2))) (q (q (w 0x8be1d584e50736 0xa3207fc26701fd 0x15cc323428d821a 0xa4e146857c851f) (w 0x188c0b6815b0b7d 0xa4a0adc005000e 0x5b600786db0052 0x148c0f5819f0c99)) (q (w 0x15dc2b48574854f 0x6642bf822d0502 0x1c6a0ccc00f02da 0x14a0d4c32f0352) (w 0x6a400587b50862 0xa4c007816d009a 0x234405f40538332 0x3a029c05302da)))))) (q (q (q (q (q (w 0x145a029c05301f2 0x15dc11380a50156 0x16c06440a58b0a 0x8a445d84ea80b7) (w 0xeca055c42f0dfe 0x160c05fc39b0a56 0x3241a4802882db 0x12620d4c2930333)) (q (w 0x6a400742278a56 0x158439080aa8353 0x174c15284ef0a56 0x2ae029828d0ba2) (w 0x14c0b281530191 0x2ae00781a90156 0x9fa0a9c099040d 0x10dc183829d052e))) (q (q (w 0xff4101871f0816 0x39c2b380490c96 0x4e439780150e66 0x6a630184c900a6) (w 0xd7400a81530189 0x1c7c108872f0e66 0xa4c30181a907b2 0x56055800f00a6)) (q (w 0x15b431583091041 0x15a420e82c3110e 0xcea0a9c09d0aa2 0x3240d7803d01d2) (w 0x594005876109a2 0x14ac0a984970726 0x14c2bf82a50756 0x3c14984c90526)))) (q (q (q (w 0x89a00ac0ab002a 0xe6c00780ab8ad2 0x13bc0524153802a 0x54c052c57f0736) (w 0x560868293002a 0x6dc00581eb1109 0xe3c06480370afe 0x14c0b2835b0726)) (q (w 0x21b40cc8153801e 0xa4c2b480150e5a 0x20ac06e4165801e 0xca448b86dd018e) (w 0x54029800f0526 0x5940b640c782ca 0xe6c05540c7818e 0x59600780c70157))) (q (q (w 0xd8c1af88470051 0xa4c06381650d1e 0xda4347416d801e 0x5b42c180c702ca) (w 0x59633586ca818f 0x7ac37983a50295 0x14c3978603037e 0x5406382930ad2)) (q (w 0x21b40a94053801e 0x54396856900a6 0x160c05f800f0526 0x2ac00ac0150e5a) (w 0x5414980a5001e 0x56104800f821a 0xadc04987090509 0x57400788c70446))))) (q (q (q (q (w 0x3c15b81e107ae 0x53c21c869480a7 0x24e00787e7043e 0x3a052c19d001d) (w 0x239400740ab8342 0x52e11a800e818f 0x3a09ec13d001d 0x231c0074145828a)) (q (w 0x5b6321800e82a7 0x3a0cec219001d 0x86c00741a1843a 0x6be10f800e8353) (w 0x66a099c0150265 0x540cb419b802a 0x4be00a812e832f 0x3a0dbc83f001d))) (q (q (w 0x6ac00741138226 0x6960d2800e8357 0x3a0dfc215001d 0x4fc00741e1846e) (w 0x82637d800e827f 0x3a0a3c147001d 0x52400742118c6a 0x856378800e8293)) (q (w 0x3a0a7c14f001d 0x55c00742198e4e 0x86e46b800e82af 0x3a10ec6a5001d) (w 0x21fc007421f8f12 0x8a6416800e844f 0x3a116c0150e15 0x18dc00742358f8a)))) (q (q (q (w 0x5a60b4800e846f 0x3a140c89f001d 0x5405942858e0e 0x5de0bb800e8167) (w 0x3a146c735001d 0x1a5c007417d82fa 0xa5e25f800e8527 0x3a0d1c1a3001d)) (q (w 0x6440074187830e 0xa96492800e8323 0x3a156c6fd001d 0x1bdc00741b38366) (w 0x7560ea800e8563 0x3a0efc1df001d 0xa8400741f983f2 0xace2d2800e8543))) (q (q (w 0x3a15ac76d001d 0x82c007415d82ba 0xae63a0800e8417 0x3a15fc625001d) (w 0x49400742c3889a 0x6e60dc800e824b 0x3a109c213001d 0x88c00742c78e3a)) (q (w 0xe00a80028447 0x3a115c22b001d 0x90c0074115822a 0xb263f3800e8487) (w 0x3a0e6c1cd001d 0x19cc0074247848e 0x43e087800e8597 0x3a038c071001d))))))) (q (q (q (q (q (q (w 0x40c007405180a2 0xb363c3800e8207 0x3a13ec27d001d 0x5411f417b82f6) (w 0xb3e25a800e847f 0x3a16bc725001d 0x54019400f80e6 0x1ce00a80b88067)) (q (w 0xaa05cc0150b59 0x54117402b802a 0x5060a080e6802b 0x18c03286a10885) (w 0x86c0a0422f8106 0xca42d4421b8592 0xe3417d80ba85b3 0x2ee13c831f05ee))) (q (q (w 0x19e2106c5650419 0x58216fc58306d2 0x6a41cd84ef0442 0x1a84228843c82c3) (w 0xe341c9804485c3 0x1c141c3858300de 0xb2c0378229071a 0x982022c161037e)) (q (w 0x2ee14a82af0176 0x27c2a9850b0d41 0x7410b82550312 0x10dc17b818104c6) (w 0xe6c27786a705f6 0x160c3628153024e 0xffc0e282190176 0x9cc21482a301c6)))) (q (q (q (w 0x54c00381ad037e 0x1143628295055e 0x165a00ec10f02c2 0x1a54184804588a2) (w 0x6340898153003a 0xcfc16f401d82c2 0x1a543a3809f8612 0x740b68187041a)) (q (w 0x54c0898161037e 0x5ec33082b8803b 0x84a029c053003a 0x39c46980fb046a) (w 0x14c0d780c70ace 0x62a029c01d021e 0xe44382819305da 0x1bc2b380e70282))) (q (q (w 0xae404982c9035e 0x14e029801d021e 0x5e401b809f0721 0x1bac07d800b0446) (w 0x6ac2b380e711a6 0x7402981af018e 0x40a00ec873021e 0xac4156820b07ae)) (q (w 0x56c014405382a6 0xe0205dc01d013f 0x154431882cb1042 0x44c34a8309013a) (w 0x9640cf40fb80a6 0xf14003817d0442 0x14c089869501f6 0x3ec12788d281f7))))) (q (q (q (q (w 0x6a411080e081f7 0x3ec2098565043e 0x21cc02983d5051a 0xb4a00ec01d0176) (w 0x14e36282410046 0xbcc46480230dcd 0x162c2e94023800e 0x55a05dc5d90bae)) (q (w 0xa82070c3d7029e 0x3ee1d581f509ee 0x68a081c14302ad 0x1b2c02b84f708c2) (w 0x100407d85d70756 0x3ee439801d02a6 0x6a421c83990de9 0x8841cd852b0502))) (q (q (w 0x43e1d584f70c26 0x60402982cb0466 0x13dc111845f0c26 0x68a0a0c5850756) (w 0xeac27b814103ea 0x5062be801d01f6 0x6041108053052d 0xeac27b845f0c26)) (q (w 0x50400e80fb0446 0x15ca029c8730afa 0x184c1e780a70a0e 0x175c2f585fb0bfa) (w 0xe6c29583ab09ee 0xb2a0a0c3cb0a76 0x160c1198023021e 0x184c0c084630346)))) (q (q (q (w 0xeac27b81f508be 0x1334097410f8282 0x47c05383b102a2 0x176c2e984510176) (w 0xeac2598141021e 0xf2c2a1839b0a56 0x29c28386a88177 0x16c42dd85b50c1a)) (q (w 0x14ec1cd852b0176 0x3ec029801d0796 0x3b40cd86448177 0xcc2b984db0106) (w 0x184c05386ff0d46 0x13dc2f585fb03ea 0xe6c29583ab09ca 0x1fec2d181868067))) (q (q (w 0xda42c182c30016 0x88408986cb06c6 0x117c30981a30302 0xeac27b83d503ea) (w 0xda418d40338066 0x1c8436583550cbe 0x175c2e982a90a8e 0xe6c29580330bb6)) (q (w 0x14c00e80bb0af2 0x792019c87301f6 0xb340ce80490e22 0x54c019815b026e) (w 0xf5c08183d703be 0x126019815d003a 0x17a2029c09f0065 0xc3c374409f834e)))))) (q (q (q (q (q (w 0x122c23e8503072a 0x151c08f872106aa 0x16242c2809f0552 0xe6c29583ab0966) (w 0x8c2b2821e813f 0xaaa011c2430702 0x34011809f10e2 0xcc00e88730052)) (q (w 0xcc0ae80530092 0x31405b822a801b 0x6cc1648439071a 0x760a981590562) (w 0x202011c1670019 0xb841d983690ad2 0xc2428d85510a56 0x8c34a809d0736))) (q (q (w 0x1c400e814f0b06 0x3407c800d07ae 0x3842168530803b 0x197a019c3d702a6) (w 0x50418880c30552 0xe6c295858301ea 0x7401180710066 0x7600680f9001a)) (q (w 0x7fc14b82210c25 0x341cd84ef003a 0x7600680f90afa 0xac41a4804b0599) (w 0x664006402382f6 0x1ab4224400d803a 0x634022401d837e 0x1c6c19784348067)))) (q (q (q (w 0x1261978694808b 0xa7c366879f0619 0x158c0e5404b8f72 0xfc401e82f1077a) (w 0x7d42c640539192 0xda406a40818c26 0x14c07480810aa6 0x5d407382810aee)) (q (w 0x8840db815307b2 0x19ac1d184e680a7 0x4c420a409f8b42 0x14c04f40bb801a) (w 0xf640ba80e70502 0x160c11081b702a6 0x94c165804b0176 0x14e006815307b2))) (q (q (w 0x9dc3e9812b0cd1 0x169c09a40bb82a6 0x6dc0ba80e70502 0xf6405d85830442) (w 0xb2c0d4805302a6 0x54c1ec800d04a6 0x39c12982cb0156 0xf640db800d02ea)) (q (w 0x35c1e2405382a6 0xf64089800d0596 0x3a404040bb82a6 0x15e404f83d9105e) (w 0x5d4073814b0442 0x160c0db815307b2 0x1a5405d80070656 0x54c0298113001a))))) (q (q (q (q (w 0x2062d3844480a7 0x6a411080530296 0x54c1ec817501ce 0xe72029c1b7001a) (w 0x174c2eb85a10146 0xb2a051c5b10bb6 0x5d407380ab047a 0x14c0db800d07b2)) (q (w 0x72a029c87302a6 0x27c2c180ab877a 0xfa41b080cd10de 0x39c167813902b2) (w 0xae401e806f0442 0x5ec15881b30592 0x1be029800d03fa 0x27a05dc053035d))) (q (q (w 0x7842c183930156 0x39c01e804b071a 0x86c15c82210872 0x7f404981a10592) (w 0x784040404b87b2 0x684164822101ce 0x3405d804b03fa 0x12e439806f00a6)) (q (w 0xcb43dc83470895 0x414336835280a7 0x112c184809b00fe 0x7440e785a701b6) (w 0x6dc07381c904fa 0xe64102406f8b06 0x112c18485010bae 0x10dc12f84190d5a)))) (q (q (q (w 0xf413182ef0316 0x9bc1fe85650c96 0x1540a983db00de 0x11402985830442) (w 0x1bc43181ca80df 0x8840298583008a 0x154165829702da 0x116089800d0096)) (q (w 0x10cc28682630b1d 0x22c1de803d0292 0x14c335815e80a7 0x8842bc827d0aee) (w 0x192a029c5830352 0x14c02ac26f0042 0xc2419282cb003a 0x3434a87470092))) (q (q (w 0x6a40a980450226 0xec16e401d8096 0x2c41fd842b0862 0x112c19683210596) (w 0x6dc006814b03a2 0x15402c403b8226 0x9401d80e704de 0x12c0d481b7001a)) (q (w 0x960a98113058a 0x10da01dc7490145 0x96c14e804988e2 0x1594325805504fe) (w 0x52c07380fd07fa 0x88400e80250076 0x6dc0a9800d0352 0x1540c3401d808a)))))))) (q (q (q (q (q (q (q (w 0x44c00681bf02da 0x94439801c804b 0x21b42cc401d8096 0x48c1f988e700fe) (w 0x160c184807505b6 0x5e41c8838f0b9e 0x194c30940258392 0x174c18985d68077)) (q (w 0x942bc803b0bb6 0x41c0b6813f006e 0x19fc066857701d2 0xf40b181e111a6) (w 0x8840738567031a 0x68416481af0436 0x12c00e81fd042a 0x4941f6401d801a))) (q (q (w 0x180c0a981b707b2 0x78a012c00d003a 0x234c105841302d2 0x3400e8603004a) (w 0x3400e86030412 0x7843a4809e803b 0x15b2012c1a10442 0x6dc012403b8442)) (q (w 0x3407c807100a2 0x12416b4025803a 0x9fc165825b053a 0x159432580550daa) (w 0x39c07e826f07fa 0x940e38071036e 0x2a022c01d001a 0x754022825d042a)))) (q (q (q (w 0x116012800d003a 0x38c0c3814b017d 0x9402280710b06 0x61c0a5890b003a) (w 0x9602280e3004a 0x8c36a83d91145 0x1c402881b711da 0x340128603003a)) (q (w 0x3401286030412 0x764448172801b 0xe12011c88903b1 0x27424781d904d6) (w 0xd5c03980c0804b 0x126409822c808b 0x1161ef84b10089 0x23c40ee80830025))) (q (q (w 0x3bc20080450086 0x12e006809d091e 0x119c028c291051d 0x7d430981110706) (w 0x155402580e708a2 0xf5c15f839b09de 0x119c02884688097 0x7d427785550c26)) (q (w 0x15f4025857880a3 0x63c0f781d88097 0x122428380de80a7 0x21c0968129079e) (w 0xd5c1228045045e 0x14c2a883cb0a76 0x14e04e848f01de 0x2742a8822f0025))))) (q (q (q (q (w 0x23c40ee80530086 0x14e077809d091e 0x114422f818500a1 0x15e4006839b00a6) (w 0x11cc168854c80a7 0x1ac00181b5088a 0x3c400d83e480ab 0xd5c060822500aa)) (q (w 0x10fc2b083df0962 0x14ec143809d0aa2 0x1561cd85550796 0x122c0da88990889) (w 0x154021803f0006 0x176c21f828700d6 0x16c417086a108a2 0x14ec2a880530bb2))) (q (q (w 0xe6c1e5809d0aaa 0xc12001c00d0096 0xf440682f705f6 0xe43980028097) (w 0x1661e5849102dd 0xd340f882310091 0xf2c24880ef0ad6 0x13a024c00d0802)) (q (w 0x6140c186af0106 0x114021803f0092 0x3bc20080030362 0x342c3809d091e) (w 0x15f4029857d0af2 0x1144028400390e6 0x12cc2768640808b 0x5ac0ee40498756)))) (q (q (q (w 0x14e33b8170809f 0x13a035c13d01cd 0x614022406f89ca 0xeac1cd84d100a6) (w 0x1161ed800d06ae 0x7b435140538006 0x1ac40b940718fc2 0xc368804480e7)) (q (w 0x18b4022c579001a 0x1e9203ac03d0006 0x1c41ac40818606 0xc8c18880b308fa) (w 0x1d413185830ee2 0x195427b80bd0096 0xf7c1d580490a3a 0xfc01e8003008a))) (q (q (w 0x12600680530086 0x1f4c3c78121041d 0x160c045808c8097 0x14e00683d90096) (w 0x14c2c281db0025 0x160c04583570086 0x11402483d90096 0xe2bc800d0006)) (q (w 0x13dc1dd86ff0919 0xc2be40458756 0x11c03c83aa8007 0x874080806a8093) (w 0x14e0f281e9035e 0x105a035c6ff0941 0x3dc039405580aa 0x1c60c287e10982)))))) (q (q (q (q (q (w 0x1f8424484c10231 0x1112039c1850fca 0x18e4233824d1176 0x15541ef86550e42) (w 0xeac27b86ff0736 0x100c21f407588a2 0x640cb85cd02e6 0x1f8403884d50036)) (q (w 0x1c609981728037 0x1cc26380010032 0x60c180610fc2 0x15441ef85110035) (w 0x11c1d584d1013a 0x1bfc22880010033 0x12427b84d100c2 0x74c1d582490ab2))) (q (q (w 0xc006804707b6 0x19c23f401b8b02 0xd5c021801300d2 0x12604e8551079a) (w 0x18e03180650b2d 0x2021c0430025 0x134427b823b0dfe 0x184133802c8003)) (q (w 0xce420f8116805b 0x65c23f831904ae 0x1f943f0850509aa 0x1bfc11d8183030a) (w 0x74c016806589ee 0x2742a883df0a22 0x156403083ab008e 0x131c038402d8492)))) (q (q (q (w 0x8ec0c187e101d6 0xb408f806789a2 0x156403080010dfe 0x12c40e980470492) (w 0x341d584f707be 0xf7423240018802 0x65c23f843f06a2 0xc426a806502e6)) (q (w 0x8ec03387e1015a 0x13441ef84b10182 0x2742a8839b0aaa 0x18c1d584f70dfe) (w 0x18c021802d8092 0x42f687390092 0x600681d30802 0x11c30080190475))) (q (q (w 0x9242ac80610756 0xb41e780548033 0x1bfc00c802d88a2 0xeac27b804708a2) (w 0x12403180428033 0x642f68739005a 0x74c006801b0002 0x23dc2b540018006)) (q (w 0x19540538075069a 0x42bc401987be 0x6e16681908003 0xe0a016c2bb0549) (w 0x1ee41b18629054e 0x30403981d68063 0x12404280890026 0x1bfc26883df0962))))) (q (q (q (q (w 0x4e2c183ab09ee 0xf6c0e9800d0062 0xe6c2aa817e8063 0x1e3c1f987b906c6) (w 0x34009803107b2 0x400183db03a6 0xc2401981948027 0x13400586ef0faa)) (q (w 0xb04014403182ee 0x4009800d0062 0x45401440318006 0x400180130062) (w 0x162000c8730af2 0x6840648127007a 0x6b407281088007 0x32009c1910572))) (q (q (w 0xacc005403180b6 0x32c06280008093 0x26004805a809b 0x2400083c30571) (w 0x107202ac00d0002 0x20741b1840d0f26 0x222400f8767095e 0xf41d584d102e6)) (q (w 0xae4093800d0192 0xe0a02cc001000e 0xecc06c88e710da 0x160c06283df0caa) (w 0x16602a800100b2 0x32401e80b50039 0x134400382b9024e 0x21b40fb401d8756)))) (q (q (q (w 0xd9c062405b8b06 0x742c1805b00c3 0x3402c83df0caa 0x3400980550002) (w 0x7602a8007000a 0xaf43b086910d35 0x14c00580a5039a 0x2a02ac0c5012a)) (q (w 0x3402a8177046a 0x7a4184803280ab 0x32402a801f0a66 0xeca019c01d0002) (w 0x160c20683fd044e 0x7c010881d07de 0x161c0088580803f 0xf7c32a801f0b06))) (q (q (w 0x1a6406482a3007a 0xcc0798031000e 0x942008c01d0002 0x87c0f5820301a6) (w 0xfa4110840503ce 0x1b1c0a282b5006e 0x14c0d282cd0382 0x7e00080290192)) (q (w 0x1954018c0610931 0x7c019c58307be 0x7e008801d0002 0x195401880c30be5) (w 0x32401081c107be 0x1004008801f000e 0x118420e40118002 0x2dc0c685970ada))))))) (q (q (q (q (q (q (w 0xe3c0d782210612 0xdc01a81cd0722 0x7e4064800b018a 0xa6408e86de803f) (w 0x18541bd82070de6 0x294442809904ea 0x3240628247063e 0x1434a83c50322)) (q (w 0x400681f9003e 0x160200ec011003a 0x2414183db0032 0xcc00e8001001a) (w 0x9a2004c01d0002 0x17a42f985f50b4e 0x126401885890ad2 0x70440e83df0caa))) (q (q (w 0x1c064803d0042 0x441ec801d0012 0x87401340098002 0x8e412d837901c6) (w 0x1a4405b80dd075e 0xcac193806d018a 0x167415b87970452 0x9340c680228023)) (q (w 0x18cc11080030352 0xe1d584e509ee 0x12400880c30b09 0x1b6c20080090002) (w 0x15f2008c0090002 0x340aa80038006 0x441ec80090002 0xc085800c8033)))) (q (q (q (w 0x4c0a3839105e2 0x24ac00883d9001a 0xe00080090192 0x2742a8814d0321) (w 0x642c180031256 0x440048001001a 0x1400380128007 0xe00680110006)) (q (w 0x39c0dc871f0051 0xb340e181af027a 0x4495800b0526 0x14495801a800b) (w 0x240018001001a 0x13400080090db6 0xdfa001c15d0003 0x439640058002))) (q (q (w 0x76403d80b88013 0x60c2c380ef03ba 0x7cc21281fb00ee 0x13940868001001a) (w 0x3bc00a40118756 0x442b6859b0462 0x43400680050023 0x1d1a009c0010afa)) (q (w 0x126200ac1a10e56 0x541cd852b021a 0x434000856d0442 0x1872009c8e70026) (w 0x14ac2b683a908de 0x160c47380a10736 0x4e001801310da 0x15f200ac02b0755))))) (q (q (q (q (w 0xbc00940198072 0xa24147401b8002 0x12f40fd836d0ada 0x1fc01c859110d6) (w 0x239c006801b0b06 0x6e1ed800102ba 0x148c14d832106f5 0x574006826d0f72)) (q (w 0xd0c138401d8002 0x574006816d0216 0x31c338401f8002 0x9ec19886170db2) (w 0x172003c01f000e 0x13bc25184b3007e 0xeac1ab859110d6 0x160c03f823f0736))) (q (q (w 0x239c006801b003a 0x15e4000801302ba 0x4c00086928037 0x15ac0378356803b) (w 0x10a00fc00d0756 0x7c2eb835703b6 0x574473800d003a 0x57409d401d8002)) (q (w 0x1b2a00ec001003a 0x7742c885d706e6 0x342b5835702d6 0x40ae83ab09ca) (w 0x20c05c80248043 0x842be8001001a 0x15ac2b68183030a 0x3400e83d505b2)))) (q (q (q (w 0x40ae801b11ce 0x6c00c85828037 0x15e4000815d11ce 0x11bc1ad4019819e) (w 0x15ac0c2810500a2 0xf6c006839b0ada 0x40ae857d11ce 0x239c00840138026)) (q (w 0x34000815d0026 0x3e4000815d0afa 0xac2f640118032 0x3400083ab0492) (w 0x400a800c8027 0x6600084ba802b 0x6e2c1808b0025 0x118c131851f05a9))) (q (q (w 0x22c0fa83690d72 0x160c2bc800107a6 0x3fa00cc57d0032 0x6c2e985d90cd6) (w 0x6400080090b06 0xadc38940098af2 0x8da004c0010012 0x7ac10080e70076)) (q (w 0xb1c00582110e52 0x440008009050a 0x2e0b285d68013 0x22c12482e50bd5) (w 0x2400680050b06 0x11740c2828a800b 0x1b2c1dd809108c2 0x174c43a865700ae)))))) (q (q (q (q (q (w 0x100400680050bae 0xb400340058012 0xafc002804b0efe 0x24000800d07a6) (w 0x17b402280a6800b 0x3bc05c8644800f 0x60c0c280070033 0x15b432a848f0106)) (q (w 0x17c404e801308be 0x1e000800d03ea 0x17c40228655014d 0x1400680070ba6) (w 0x5b40078172800f 0xc540938279007a 0x108425b80810082 0x7c02f811b0606))) (q (q (w 0x341e5849103ea 0x19a007c0010022 0x116405680a90086 0x176402b807d0756) (w 0x1004006800f0bae 0x1e00380050012 0x22c00a82e50bf5 0x1c2c1800b001f)) (q (w 0xc2bc8009000a 0x13c22f400590e6 0x123c1248357121e 0x400b8007813a) (w 0x3441bb4009801a 0x4400080090f72 0x2e0fa823e8013 0x400680090b06)))) (q (q (q (w 0x1f6c25e40098afa 0x24439086ff0c72 0x7d41cd852b09de 0x4e22f81850306) (w 0x17ac2fb87e30375 0xe6c27780c10026 0x2ba009c45f010e 0x1c0098047017a)) (q (w 0x6f42f8866f0962 0x4e00483db001a 0x4c3dc83630e1d 0xda404740098012) (w 0x160c04580070116 0x1e2be800d0012 0x2600680010015 0x1f9412582651129))) (q (q (w 0x10c1c6823b0612 0x13bc04283930dfe 0x2341d5835b0a3a 0x176433583df0736) (w 0x416c85830012 0x1c002800d07aa 0x260278356800b 0x13bc2fd806b012d)) (q (w 0x64006400b8736 0x21c005848f0002 0x60c0c280090106 0x160c0fa845f0c26) (w 0x123c1cd84ef001e 0x1c0068005013a 0x21cc00185790afa 0x18cc2b482328007))))) (q (w 0x44006839b09de 0x57400180f90006 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h8 h55 h56 h59 h61 h72 h75 h77 h95 h96 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u32 := (R (R (R Z3903 u8 8) u72 72) u96 96)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u120 := (R (R (R Z3914 u8 8) u56 56) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u60 := (R (R (R Z3916 u8 8) u72 72) u124 124)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1423,Z2700,Z4153⟩,⟨Z522,(R Z1795 u97 97),Z3319,Z522⟩,⟨Z952,(R (R Z2034 u8 8) u56 56),Z3639,Z952⟩,⟨Z1182,(R Z2299 u61 61),(R (R Z3906 u8 8) u72 72),Z1182⟩⟩,⟨⟨(R u65 Z127 65),Z1500,(R u120 Z2782 120),(R u65 Z127 65)⟩,⟨(R Z616 u75 75),(R u98 Z1840 98),Z3424,(R Z616 u75 75)⟩,⟨(R u82 Z1000 82),Z2093,Z3733,(R u82 Z1000 82)⟩,⟨Z1267,(R u62 (R u48 Z2343 48) 62),Z3944,Z1267⟩⟩,⟨⟨Z315,(R u63 (R u32 Z1563 32) 63),(R (R Z2935 u59 59) u61 61),Z315⟩,⟨Z748,(R Z1901 u97 97),Z3498,Z748⟩,⟨Z1064,(R u98 Z2148 98),Z3803,Z1064⟩,⟨(R u82 Z1316 82),(R u63 Z2401 63),Z4017,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z417 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u60 Z3087 60),(R u1 Z417 1)⟩,⟨(R u82 Z906 82),Z1962,Z3575,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3873,(R u82 Z1113 82)⟩,⟨Z1369,(R (R Z2616 u55 55) u59 59),Z4055,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1447,(R (R Z2726 u55 55) u61 61),(R u65 Z28 65)⟩,⟨Z530,(R u34 Z1802 34),Z3325,Z530⟩,⟨Z963,Z2064,Z3651,Z963⟩,⟨(R u120 Z1212 120),(R (R Z2323 u111 111) u125 125),(R (R Z3913 u8 8) u72 72),(R u120 Z1212 120)⟩⟩,⟨⟨Z194,(R u62 (R u32 Z1504 32) 62),(R (R Z2804 u114 114) u126 126),Z194⟩,⟨Z631,Z1866,Z3445,Z631⟩,⟨Z1027,Z2102,Z3756,Z1027⟩,⟨Z1277,(R (R Z2376 u112 112) u126 126),Z3955,Z1277⟩⟩,⟨⟨(R Z323 u8 8),(R u63 Z1573 63),(R (R Z2960 u123 123) u125 125),(R Z323 u8 8)⟩,⟨(R (R (R (R Z776 u75 75) u77 77) u95 95) u111 111),(R u34 Z1906 34),Z3521,(R (R (R (R Z776 u75 75) u77 77) u95 95) u111 111)⟩,⟨(R Z1072 u81 81),(R u98 Z2158 98),Z3823,(R Z1072 u81 81)⟩,⟨(R u82 Z1325 82),(R (R u48 Z2459 48) u64 64),Z4024,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1765,(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u1 Z424 1)⟩,⟨Z917,(R Z1983 u55 55),Z3595,Z917⟩,⟨Z1132,(R u60 (R u48 Z2229 48) 60),Z3881,Z1132⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2636,Z4103,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1470 u61 61),(R (R Z2748 u119 119) u125 125),(R u1 Z91 1)⟩,⟨Z588,(R u34 Z1813 34),Z3335,Z588⟩,⟨Z970,Z2076,Z3686,Z970⟩,⟨Z1248,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3923,Z1248⟩⟩,⟨⟨(R u1 Z211 1),(R u62 (R u32 Z1515 32) 62),(R u128 (R u120 Z2902 120) 128),(R u1 Z211 1)⟩,⟨Z637,Z1881,Z3465,Z637⟩,⟨(R Z1046 u17 17),(R Z2112 u97 97),Z3762,(R Z1046 u17 17)⟩,⟨Z1288,(R u63 (R u48 Z2385 48) 63),Z3964,Z1288⟩⟩,⟨⟨Z343,(R (R u32 Z1629 32) u64 64),(R u62 (R u60 Z2966 60) 62),Z343⟩,⟨(R u48 Z784 48),(R u34 Z1922 34),Z3543,(R u48 Z784 48)⟩,⟨(R u18 Z1081 18),Z2174,Z3837,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4034,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z1778,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R Z455 u75 75) u77 77)⟩,⟨Z936,Z1997,Z3615,Z936⟩,⟨(R Z1154 u55 55),(R u60 (R u48 Z2240 48) 60),Z3885,(R Z1154 u55 55)⟩,⟨(R u32 Z1399 32),(R (R Z2646 u119 119) u123 123),Z4111,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1495 u95 95) u125 125),Z2753,(R u1 Z102 1)⟩,⟨Z610,(R u98 Z1828 98),Z3382,Z610⟩,⟨(R u18 Z983 18),(R Z2086 u33 33),Z3716,(R u18 Z983 18)⟩,⟨(R Z1259 u17 17),(R u62 (R u48 Z2332 48) 62),Z3930,(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1552 u96 96) u126 126),Z2912,(R u65 Z239 65)⟩,⟨Z716,Z1893,Z3491,Z716⟩,⟨Z1053,(R u34 Z2122 34),Z3787,Z1053⟩,⟨(R u18 Z1299 18),(R u63 Z2394 63),Z3971,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z348 u72 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 (R u60 Z2978 60) 62),(R Z348 u72 72)⟩,⟨Z804,(R u98 Z1942 98),Z3560,Z804⟩,⟨(R u18 Z1094 18),(R Z2196 u59 59),Z3861,(R u18 Z1094 18)⟩,⟨(R Z1363 u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4044,(R Z1363 u59 59)⟩⟩,⟨⟨Z513,Z1790,(R u63 Z3246 63),Z513⟩,⟨Z948,(R (R Z2010 u111 111) u119 119),Z3620,Z948⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2270 u112 112) u124 124),(R (R Z3897 u8 8) u72 72),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z2670 u50 50) u56 56),Z4121,(R u60 (R u32 Z1407 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1428,Z2719,Z4155⟩,⟨Z524,(R Z1796 u97 97),Z3321,Z524⟩,⟨Z960,(R u120 Z2040 120),Z3641,Z960⟩,⟨(R u32 Z1184 32),(R Z2300 u61 61),(R (R Z3907 u8 8) u72 72),(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1501 32),(R u120 Z2783 120),(R u65 Z130 65)⟩,⟨Z622,Z1852,Z3432,Z622⟩,⟨(R u82 Z1007 82),Z2094,Z3735,(R u82 Z1007 82)⟩,⟨Z1268,(R u62 (R u48 Z2345 48) 62),Z3949,Z1268⟩⟩,⟨⟨Z317,(R u63 Z1569 63),(R (R Z2938 u59 59) u61 61),Z317⟩,⟨Z749,(R Z1903 u97 97),Z3500,Z749⟩,⟨Z1065,(R u98 Z2151 98),Z3806,Z1065⟩,⟨(R u82 Z1319 82),(R u63 Z2402 63),Z4018,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1746,(R u60 Z3091 60),(R u1 Z420 1)⟩,⟨(R u82 Z907 82),Z1965,Z3578,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2223,Z3874,(R u82 Z1120 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z4059,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1455,Z2733,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z531,(R u34 Z1810 34),Z3327,Z531⟩,⟨(R Z964 u81 81),Z2065,Z3668,(R Z964 u81 81)⟩,⟨(R u120 Z1215 120),(R (R Z2324 u77 77) u111 111),(R (R Z3915 u8 8) u72 72),(R u120 Z1215 120)⟩⟩,⟨⟨(R u1 Z205 1),(R u62 Z1509 62),(R u128 (R u120 Z2896 120) 128),(R u1 Z205 1)⟩,⟨Z632,Z1867,Z3460,Z632⟩,⟨Z1038,Z2103,Z3758,Z1038⟩,⟨Z1280,(R (R Z2378 u112 112) u126 126),Z3956,Z1280⟩⟩,⟨⟨Z340,(R u32 Z1607 32),(R (R Z2961 u123 123) u125 125),Z340⟩,⟨Z777,(R u34 Z1910 34),Z3524,Z777⟩,⟨(R Z1074 u81 81),(R u98 Z2160 98),Z3830,(R Z1074 u81 81)⟩,⟨(R u82 Z1328 82),(R (R u48 Z2460 48) u64 64),Z4028,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1766,(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u1 Z426 1)⟩,⟨Z924,(R Z1984 u55 55),Z3596,Z924⟩,⟨Z1135,(R u48 Z2230 48),Z3882,Z1135⟩,⟨Z1394,(R (R Z2641 u119 119) u123 123),Z4104,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1471 u61 61),(R Z2749 u119 119),(R u1 Z99 1)⟩,⟨Z590,(R u34 Z1815 34),Z3337,Z590⟩,⟨(R u18 Z971 18),Z2077,Z3692,(R u18 Z971 18)⟩,⟨Z1251,Z2329,Z3924,Z1251⟩⟩,⟨⟨(R u1 Z212 1),(R u62 (R u32 Z1516 32) 62),(R u128 (R u120 Z2903 120) 128),(R u1 Z212 1)⟩,⟨Z643,Z1882,Z3467,Z643⟩,⟨(R Z1048 u17 17),(R Z2114 u97 97),Z3763,(R Z1048 u17 17)⟩,⟨(R u18 Z1290 18),(R u63 (R u48 Z2388 48) 63),Z3965,(R u18 Z1290 18)⟩⟩,⟨⟨Z344,(R (R u32 Z1630 32) u64 64),(R u60 Z2968 60),Z344⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1932 98),Z3546,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u18 Z1083 18),(R Z2191 u59 59),Z3854,(R u18 Z1083 18)⟩,⟨Z1341,Z2525,Z4038,Z1341⟩⟩,⟨⟨(R Z484 u2 2),Z1779,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z484 u2 2)⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),Z3616,Z937⟩,⟨(R Z1155 u55 55),(R u60 (R u48 Z2242 48) 60),Z3886,(R Z1155 u55 55)⟩,⟨(R u32 Z1400 32),Z2647,Z4114,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1496 u77 77) u95 95) u125 125),(R u62 Z2761 62),(R u1 Z103 1)⟩,⟨(R Z612 u75 75),(R u98 Z1836 98),Z3385,(R Z612 u75 75)⟩,⟨(R u18 Z985 18),(R Z2088 u33 33),Z3719,(R u18 Z985 18)⟩,⟨(R Z1260 u17 17),(R u48 Z2333 48),Z3934,(R Z1260 u17 17)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u63 (R u32 Z1557 32) 63),Z2922,(R (R Z294 u66 66) u72 72)⟩,⟨Z724,Z1894,Z3493,Z724⟩,⟨Z1057,(R u34 Z2135 34),Z3789,Z1057⟩,⟨(R u18 Z1303 18),(R u63 Z2396 63),Z3975,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1735 98),(R (R (R Z3017 u114 114) u124 124) u126 126),(R Z349 u72 72)⟩,⟨(R (R (R Z827 u72 72) u96 96) u112 112),(R u98 Z1948 98),Z3561,(R (R (R Z827 u72 72) u96 96) u112 112)⟩,⟨(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3863,(R u82 Z1103 82)⟩,⟨(R Z1364 u59 59),Z2594,Z4045,(R Z1364 u59 59)⟩⟩,⟨⟨Z515,Z1791,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z515⟩,⟨Z949,Z2011,Z3632,Z949⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2275 u112 112) u124 124),(R (R Z3900 u8 8) u72 72),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1411 32),(R u120 Z2679 120),Z4127,(R u32 Z1411 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1442 u96 96) u124 124),(R (R Z2721 u55 55) u61 61),Z4159⟩,⟨Z525,(R u34 Z1800 34),Z3323,Z525⟩,⟨Z961,(R u120 Z2043 120),Z3642,Z961⟩,⟨(R u32 Z1187 32),(R Z2302 u61 61),(R (R Z3908 u8 8) u72 72),(R u32 Z1187 32)⟩⟩,⟨⟨Z175,(R u32 Z1502 32),Z2789,Z175⟩,⟨Z628,Z1854,Z3437,Z628⟩,⟨(R u82 Z1011 82),Z2096,Z3739,(R u82 Z1011 82)⟩,⟨Z1273,Z2362,Z3950,Z1273⟩⟩,⟨⟨Z318,(R u63 Z1571 63),Z2958,Z318⟩,⟨(R (R (R (R Z773 u75 75) u77 77) u95 95) u111 111),(R Z1904 u97 97),Z3505,(R (R (R (R Z773 u75 75) u77 77) u95 95) u111 111)⟩,⟨Z1069,(R u98 Z2154 98),Z3813,Z1069⟩,⟨(R u82 Z1322 82),(R (R u48 Z2456 48) u64 64),Z4022,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1754,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u1 Z421 1)⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),Z3579,(R u82 Z910 82)⟩,⟨Z1129,(R u48 Z2224 48),Z3875,Z1129⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z4060,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1464,Z2745,Z88⟩,⟨Z536,(R u34 Z1811 34),Z3328,Z536⟩,⟨(R Z966 u81 81),Z2067,Z3670,(R Z966 u81 81)⟩,⟨Z1235,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3919,Z1235⟩⟩,⟨⟨(R u1 Z206 1),(R u62 Z1510 62),(R u128 (R u120 Z2900 120) 128),(R u1 Z206 1)⟩,⟨Z633,(R Z1877 u33 33),Z3462,Z633⟩,⟨Z1039,Z2106,Z3759,Z1039⟩,⟨(R Z1285 u81 81),(R (R Z2379 u112 112) u126 126),Z3958,(R Z1285 u81 81)⟩⟩,⟨⟨Z341,(R u32 Z1617 32),(R (R Z2964 u123 123) u125 125),Z341⟩,⟨(R u48 Z781 48),(R u34 Z1916 34),Z3525,(R u48 Z781 48)⟩,⟨Z1076,(R u98 Z2161 98),Z3833,Z1076⟩,⟨(R u82 Z1329 82),Z2488,Z4029,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1769 u33 33),(R u62 Z3194 62),(R u65 Z441 65)⟩,⟨Z926,Z1988,Z3613,Z926⟩,⟨(R Z1151 u55 55),(R u60 Z2233 60),Z3883,(R Z1151 u55 55)⟩,⟨(R u32 Z1395 32),(R (R Z2642 u119 119) u123 123),Z4108,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1478,(R (R Z2750 u119 119) u125 125),(R u1 Z100 1)⟩,⟨Z604,(R u98 Z1826 98),Z3339,Z604⟩,⟨(R u18 Z972 18),Z2080,Z3697,(R u18 Z972 18)⟩,⟨Z1254,(R u48 Z2330 48),Z3928,Z1254⟩⟩,⟨⟨(R u65 Z232 65),Z1532,(R u128 (R u120 Z2905 120) 128),(R u65 Z232 65)⟩,⟨Z709,Z1886,Z3488,Z709⟩,⟨Z1051,(R Z2115 u97 97),Z3764,Z1051⟩,⟨(R u18 Z1293 18),(R u63 (R u48 Z2390 48) 63),Z3969,(R u18 Z1293 18)⟩⟩,⟨⟨Z345,(R (R u32 Z1631 32) u64 64),(R u60 Z2969 60),Z345⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1936 98),Z3553,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u18 Z1087 18),(R Z2193 u59 59),Z3858,(R u18 Z1087 18)⟩,⟨Z1344,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4039,Z1344⟩⟩,⟨⟨(R Z510 u66 66),Z1780,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z510 u66 66)⟩,⟨(R Z940 u17 17),(R (R Z2008 u111 111) u119 119),Z3618,(R Z940 u17 17)⟩,⟨Z1156,Z2253,(R (R Z3895 u8 8) u72 72),Z1156⟩,⟨(R u60 (R u32 Z1401 32) 60),(R u60 Z2655 60),Z4118,(R u60 (R u32 Z1401 32) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1497 u77 77) u95 95) u125 125),(R u62 Z2762 62),(R u65 Z118 65)⟩,⟨(R Z614 u75 75),(R u98 Z1837 98),Z3412,(R Z614 u75 75)⟩,⟨(R u82 Z997 82),(R Z2089 u33 33),Z3722,(R u82 Z997 82)⟩,⟨Z1262,(R u62 Z2339 62),Z3935,Z1262⟩⟩,⟨⟨Z300,(R u63 (R u32 Z1560 32) 63),(R (R Z2933 u59 59) u61 61),Z300⟩,⟨Z735,Z1898,Z3495,Z735⟩,⟨Z1058,(R u34 Z2137 34),Z3794,Z1058⟩,⟨(R u18 Z1305 18),(R u63 Z2398 63),Z3976,(R u18 Z1305 18)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1736 98),(R u60 Z3085 60),(R u1 Z411 1)⟩,⟨(R (R (R Z829 u72 72) u96 96) u112 112),Z1955,Z3572,(R (R (R Z829 u72 72) u96 96) u112 112)⟩,⟨(R u82 Z1107 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3866,(R u82 Z1107 82)⟩,⟨(R Z1366 u59 59),Z2598,Z4053,(R Z1366 u59 59)⟩⟩,⟨⟨Z518,Z1792,Z3317,Z518⟩,⟨Z950,(R u48 Z2013 48),Z3633,Z950⟩,⟨(R (R Z1180 u95 95) u119 119),Z2276,(R (R Z3901 u8 8) u72 72),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R u120 Z2680 120),Z4128,(R u60 (R u32 Z1412 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1446 u96 96) u124 124),(R (R Z2724 u55 55) u61 61),(R u65 Z25 65)⟩,⟨Z529,(R u34 Z1801 34),Z3324,Z529⟩,⟨Z962,(R (R Z2059 u72 72) u112 112),Z3644,Z962⟩,⟨(R (R Z1205 u8 8) u56 56),Z2307,(R (R Z3912 u8 8) u72 72),(R (R Z1205 u8 8) u56 56)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u32 Z1503 32),(R u120 Z2795 120),(R (R Z190 u66 66) u72 72)⟩,⟨Z630,Z1860,Z3439,Z630⟩,⟨Z1023,Z2097,Z3741,Z1023⟩,⟨Z1274,Z2364,Z3951,Z1274⟩⟩,⟨⟨Z320,(R u63 Z1572 63),(R (R Z2959 u123 123) u125 125),Z320⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1905,Z3517,(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨(R Z1070 u81 81),(R u98 Z2157 98),Z3816,(R Z1070 u81 81)⟩,⟨(R u82 Z1323 82),(R (R u48 Z2458 48) u64 64),Z4023,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1763,(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u1 Z423 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1982 u55 55),Z3589,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1130,(R u48 Z2228 48),Z3880,Z1130⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2630,Z4062,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1469 u61 61),(R (R Z2747 u119 119) u125 125),(R u1 Z89 1)⟩,⟨Z565,(R u34 Z1812 34),Z3333,Z565⟩,⟨(R Z967 u81 81),Z2070,Z3684,(R Z967 u81 81)⟩,⟨Z1239,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3922,Z1239⟩⟩,⟨⟨(R u1 Z207 1),(R u62 (R u32 Z1513 32) 62),(R u120 Z2901 120),(R u1 Z207 1)⟩,⟨Z634,Z1880,Z3463,Z634⟩,⟨(R Z1044 u17 17),Z2109,Z3760,(R Z1044 u17 17)⟩,⟨(R Z1286 u81 81),(R (R Z2381 u112 112) u126 126),Z3963,(R Z1286 u81 81)⟩⟩,⟨⟨Z342,(R (R u32 Z1628 32) u64 64),Z2965,Z342⟩,⟨(R u32 Z783 32),(R u34 Z1917 34),Z3540,(R u32 Z783 32)⟩,⟨(R u18 Z1077 18),Z2170,Z3835,(R u18 Z1077 18)⟩,⟨(R u82 Z1331 82),Z2499,Z4031,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z452 65),Z1777,(R u62 Z3196 62),(R u65 Z452 65)⟩,⟨Z935,Z1991,Z3614,Z935⟩,⟨(R Z1153 u55 55),(R u60 (R u48 Z2235 48) 60),Z3884,(R Z1153 u55 55)⟩,⟨(R u60 Z1398 60),(R (R Z2645 u119 119) u123 123),Z4109,(R u60 Z1398 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1494 u77 77) u95 95),(R (R Z2752 u119 119) u125 125),(R u1 Z101 1)⟩,⟨Z607,(R u98 Z1827 98),Z3341,Z607⟩,⟨(R u18 Z982 18),Z2083,Z3704,(R u18 Z982 18)⟩,⟨(R Z1256 u17 17),(R u48 Z2331 48),Z3929,(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),Z1534,(R u120 (R Z2908 u119 119) 120),(R u65 Z233 65)⟩,⟨Z713,Z1892,Z3489,Z713⟩,⟨Z1052,Z2117,Z3773,Z1052⟩,⟨(R u18 Z1297 18),(R u63 (R u48 Z2392 48) 63),Z3970,(R u18 Z1297 18)⟩⟩,⟨⟨Z346,(R u34 Z1723 34),(R u62 (R u60 Z2977 60) 62),Z346⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1937 98),Z3559,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u18 Z1089 18),(R Z2195 u59 59),Z3860,(R u18 Z1089 18)⟩,⟨Z1349,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4040,Z1349⟩⟩,⟨⟨(R Z511 u66 66),Z1789,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z511 u66 66)⟩,⟨(R Z941 u17 17),(R (R Z2009 u111 111) u119 119),Z3619,(R Z941 u17 17)⟩,⟨Z1167,Z2258,(R (R Z3896 u8 8) u72 72),Z1167⟩,⟨(R u60 Z1404 60),(R u60 Z2656 60),Z4119,(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R Z2776 u50 50) u56 56),(R u65 Z126 65)⟩,⟨(R Z615 u75 75),(R u98 Z1839 98),Z3417,(R Z615 u75 75)⟩,⟨(R u82 Z998 82),Z2091,Z3724,(R u82 Z998 82)⟩,⟨Z1265,(R u62 (R u48 Z2341 48) 62),Z3943,Z1265⟩⟩,⟨⟨Z314,(R u63 (R u32 Z1562 32) 63),(R (R Z2934 u59 59) u61 61),Z314⟩,⟨Z747,(R Z1900 u97 97),Z3496,Z747⟩,⟨Z1063,(R u98 Z2145 98),Z3800,Z1063⟩,⟨(R u18 Z1306 18),(R u63 Z2399 63),Z3978,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1739 98),(R u60 Z3086 60),(R u1 Z414 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1958,Z3574,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3868,(R u82 Z1109 82)⟩,⟨(R Z1367 u59 59),(R (R Z2615 u55 55) u59 59),Z4054,(R Z1367 u59 59)⟩⟩,⟨⟨Z519,(R Z1794 u97 97),Z3318,Z519⟩,⟨Z951,(R u48 Z2016 48),Z3637,Z951⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2297 u61 61),(R (R Z3902 u8 8) u72 72),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z2697 u114 114) u124 124),Z4130,(R u60 (R u32 Z1413 32) 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
