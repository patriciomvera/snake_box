import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686315) (lf 123709085573265) (lf 3490073)) (node (lf 87420906365067) (lf 12081062034) (lf 66526426865689) (lf 3408225)) (node (lf 84022336846697872777953286) (lf 9150449853405299277976) (lf 1892455) (lf 126453501706256)) (node (lf 15100780697) (lf 14027399305) (lf 203417436569682) (lf 136352327729216))) (node (node (lf 11208417415) (lf 11142112669538808283150) (lf 14430150867) (lf 3359023)) (node (lf 7600842263877932630150) (lf 1499191) (lf 136903762026649) (lf 3359083)) (node (lf 1253401) (lf 4228309039) (lf 66527500755017) (lf 95667980976156)) (node (lf 1482925) (lf 7315628109) (lf 13872528070710125068344) (lf 1482925))) (node (node (lf 9597722763) (lf 62126769446957) (lf 16443416725) (lf 3326265)) (node (lf 3422773267) (lf 101167352037526) (lf 1663131) (lf 3375481)) (node (lf 10537361555) (lf 1745097) (lf 1117020816129196200) (lf 123155906297886)) (node (lf 1035923583082487942) (lf 12322848423588720623630) (lf 1056831) (lf 1035923583082487942))) (node (node (lf 1171471) (lf 106114751766673) (lf 118761685926086) (lf 3408207)) (node (lf 117110136348821) (lf 106115288719541) (lf 6510338127) (lf 3383707)) (node (lf 10671579287) (lf 963883583378350214) (lf 16108069036) (lf 117659958689846)) (node (lf 15637881001) (lf 53331750412305) (lf 3227907) (lf 15637881001)))) (node (node (node (lf 9799024774) (lf 12685025453) (lf 132506252353737) (lf 3359007)) (node (lf 96217938927759) (lf 4094074931) (lf 66526426767385) (lf 3514795)) (node (lf 100615582834823) (lf 4362575901) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 12953264273) (lf 8560262142083443769480) (lf 2007157) (lf 131955220676686))) (node (node (lf 22541666230281) (lf 792729753094504590) (lf 117661972979858) (lf 3522863)) (node (lf 10035389090457605750792) (lf 30239992635415) (lf 8265118743802991411352) (lf 3375473)) (node (lf 10330573028832560988168) (lf 35738356260921) (lf 13282160193960348811304) (lf 113260167282716)) (node (lf 56628540203047) (lf 13758980237) (lf 136905574121688) (lf 56628540203047))) (node (node (lf 13624270987) (lf 62125695639569) (lf 52232775721031) (lf 3440961)) (node (lf 12013707411) (lf 35737953558569) (lf 53332555767837) (lf 3473785)) (node (lf 711654513434574986) (lf 56630687948871) (lf 199018852991018) (lf 100067235512366)) (node (lf 3825541159) (lf 114912858300559) (lf 1056881) (lf 3825541159))) (node (node (lf 25839664226311) (lf 132504104607913) (lf 118211594469526) (lf 3539279)) (node (lf 17044108140563) (lf 106115288719513) (lf 6375989279) (lf 3506559)) (node (lf 10671595673) (lf 5436416071) (lf 13577380161132188991568) (lf 1572928)) (node (lf 3154468875) (lf 62128917192777) (lf 3350935) (lf 3154468875)))) (node (node (node (lf 4764852231) (lf 15906349229) (lf 8855446076609906966728) (lf 3522847)) (node (lf 113810124955787) (lf 12416622771) (lf 119311441764505) (lf 3424615)) (node (lf 118209782145171) (lf 106115557073053) (lf 15571148966) (lf 105563317338136)) (node (lf 864778000343957648) (lf 13893214411) (lf 136905641074869) (lf 131955757547606))) (node (node (lf 900812294652502150) (lf 96218677297294) (lf 6241853525) (lf 3277107)) (node (lf 14026940559) (lf 11437260579116744491030) (lf 9150593986187708924056) (lf 3482023)) (node (lf 7969822186296669536392) (lf 11806492703664705568816) (lf 132506789404873) (lf 131951865233436)) (node (lf 127005338443943) (lf 15906611405) (lf 1121530463204868280) (lf 127005338443943))) (node (node (lf 7453250302387237781643) (lf 106114751783085) (lf 12617996333166656897046) (lf 3547567)) (node (lf 12013756563) (lf 66524279136281) (lf 6241820701) (lf 3219847)) (node (lf 33537050976269) (lf 127007486189767) (lf 7584194605) (lf 117659421818926)) (node (lf 7046832169) (lf 936862535504150670) (lf 8658034785) (lf 7046832169))) (node (node (lf 43433863553039) (lf 8855301943827497320592) (lf 53332287348809) (lf 3359063)) (node (lf 47830836387863) (lf 136901614297241) (lf 12987084341976450662480) (lf 86871082516496)) (node (lf 10671562897) (lf 7047094345) (lf 132507057856721) (lf 1884262)) (node (lf 11544125578) (lf 101553901283135817486237712) (lf 3514795) (lf 11544125578)))) (node (node (node (lf 13355786375) (lf 26941189316623) (lf 1728595) (lf 3309861)) (node (lf 113811198697607) (lf 12685090997) (lf 136903762043081) (lf 3178857)) (node (lf 118209782145159) (lf 103915929829532) (lf 1908841) (lf 126454038577176)) (node (lf 1008911880117485712) (lf 5436448843) (lf 66528305946681) (lf 136354475212896))) (node (node (lf 5033287691) (lf 35737416622097) (lf 14832836821) (lf 3408183)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 1810635) (lf 3391859)) (node (lf 1270030489893355530) (lf 12953526449) (lf 136905372803273) (lf 1294366)) (node (lf 127005875364007) (lf 44535523106831) (lf 1711438234930479164) (lf 127005875364007))) (node (node (lf 112709673787531) (lf 132503030849705) (lf 119311441748167) (lf 3342661)) (node (lf 15944596496403) (lf 66524816023593) (lf 15101304989) (lf 3441021)) (node (lf 10551816850382935736334) (lf 127008023109831) (lf 7584194637) (lf 136351119769646)) (node (lf 12416524455) (lf 1712209) (lf 8657838145) (lf 12416524455))) (node (node (lf 43432789794823) (lf 3691421747) (lf 48934106505241) (lf 3539287)) (node (lf 47830836371475) (lf 136902151184553) (lf 15101305041) (lf 105562780467216)) (node (lf 15100797073) (lf 15638012103) (lf 132506990739632) (lf 117660629778496)) (node (lf 4094009387) (lf 123709085573321) (lf 3457297) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 12684992683) (lf 132505178595473) (lf 3522841)) (node (lf 96216999387275) (lf 12215279762) (lf 66526963769417) (lf 3440993)) (node (lf 100615582834835) (lf 1548349) (lf 57731273252903) (lf 131951059927056)) (node (lf 12953297041) (lf 15638143177) (lf 203417436569650) (lf 117661569302606))) (node (node (lf 13355901063) (lf 97318524510375) (lf 118211795902611) (lf 3408175)) (node (lf 7600842271574514024582) (lf 31339772796967) (lf 136904298930377) (lf 3391851)) (node (lf 48932092846089) (lf 4228309023) (lf 66527500754985) (lf 100066027552796)) (node (lf 12081004712) (lf 14027432139) (lf 13872528070709319761976) (lf 12081004712))) (node (node (lf 11476770955) (lf 62125695672337) (lf 9003002018649834406036) (lf 3350935)) (node (lf 5570256915) (lf 100617260679318) (lf 120960373571738) (lf 3408249)) (node (lf 10537361547) (lf 1745101) (lf 1117024664621220008) (lf 126454441230366)) (node (lf 1035927981128999046) (lf 12322848423588720590862) (lf 778303) (lf 1035927981128999046))) (node (node (lf 17043571204107) (lf 132504104607917) (lf 972895731106496662) (lf 3440975)) (node (lf 954862087250813074) (lf 101717107974297) (lf 6510338079) (lf 3408255)) (node (lf 10671579279) (lf 1035941177416278150) (lf 15906472108) (lf 123157516910646)) (node (lf 15637749897) (lf 62127843434513) (lf 3260675) (lf 15637749897)))) (node (node (node (lf 1006706695) (lf 11879686285) (lf 123709085524113) (lf 3440927)) (node (lf 113810124972175) (lf 4094107701) (lf 103972048106303450790821912) (lf 3539297)) (node (lf 118209782161559) (lf 4094074909) (lf 1612345298024710182) (lf 95667712540696)) (node (lf 15100747921) (lf 1663051) (lf 991349) (lf 136353267253326))) (node (node (lf 40133852274697) (lf 96768768688294) (lf 5973385299) (lf 3178801)) (node (lf 10035389090457605734408) (lf 11437260579666835947542) (lf 9150593986187843240088) (lf 3408241)) (node (lf 12416393367) (lf 35738222010417) (lf 13282196222757367775272) (lf 117658213859356)) (node (lf 56628540137479) (lf 14832771277) (lf 136905574121656) (lf 56628540137479))) (node (node (lf 11476885643) (lf 62126769446929) (lf 48934106488855) (lf 3473729)) (node (lf 10403111059) (lf 35737953558553) (lf 6510321741) (lf 3506553)) (node (lf 1286173) (lf 56630151012359) (lf 199018181902378) (lf 1425454)) (node (lf 7046766631) (lf 114912858267791) (lf 1056865) (lf 7046766631))) (node (node (lf 43431850270727) (lf 132504104607889) (lf 1777753) (lf 3260753)) (node (lf 30238247673875) (lf 136902151184567) (lf 1843297) (lf 3539327)) (node (lf 10671595665) (lf 5973286983) (lf 13577380161132188991536) (lf 1687630)) (node (lf 1342097980676988938) (lf 53331750363153) (lf 3416479) (lf 1342097980676988938)))) (node (node (node (lf 2617434119) (lf 8707709976289488486540) (lf 8265082710607389065360) (lf 3178789)) (node (lf 113811198697611) (lf 12685058227) (lf 123709622509769) (lf 3457383)) (node (lf 100615985488007) (lf 105565801316524) (lf 127558852591782) (lf 113259898847256)) (node (lf 1008893188419813520) (lf 13758980235) (lf 16645005492) (lf 136353804124246))) (node (node (lf 1138699) (lf 1450033) (lf 14564368595) (lf 3309875)) (node (lf 114910844559501) (lf 101717107957927) (lf 14832787659) (lf 3506545)) (node (lf 1269787) (lf 11806492703664571351088) (lf 132506789404841) (lf 136349911810076)) (node (lf 100616656707719) (lf 14832738445) (lf 7852499005) (lf 100616656707719))) (node (node (lf 1155085) (lf 97318524526737) (lf 12617969311018801217558) (lf 3178821)) (node (lf 14161240211) (lf 35737953542169) (lf 6241755165) (lf 3375485)) (node (lf 8117414155484147122316) (lf 113812943986823) (lf 893005) (lf 123156980039726)) (node (lf 7046897705) (lf 114363102478478) (lf 8658034753) (lf 7046897705))) (node (node (lf 25840603750411) (lf 8855301943827497287824) (lf 66526963769431) (lf 3424599)) (node (lf 30238247673863) (lf 106115288703129) (lf 12987084341976316444752) (lf 95667175669776)) (node (lf 12953313433) (lf 7047159881) (lf 132507057856689) (lf 1966192)) (node (lf 11678343306) (lf 123709085573325) (lf 3547567) (lf 11678343306)))) (node (node (node (lf 10134610055) (lf 11142112670088899674150) (lf 5839167571) (lf 3326245)) (node (lf 113811198828687) (lf 16443187381) (lf 119311441666201) (lf 3211625)) (node (lf 6715326495144419672198) (lf 4362592311) (lf 66528037642343) (lf 131951596797976)) (node (lf 160532187676712) (lf 6241755211) (lf 66527500640313) (lf 131956831289446))) (node (node (lf 2885902347) (lf 62126769446959) (lf 16443449557) (lf 3424567)) (node (lf 1204243) (lf 828762948696850582) (lf 1728715) (lf 3424627)) (node (lf 87421711769747) (lf 106115490054320) (lf 136905372803241) (lf 105563719991326)) (node (lf 127005338427527) (lf 52232104534087) (lf 1711438234930348092) (lf 127005338427527))) (node (node (lf 95118293049483) (lf 106114751783057) (lf 119311441748119) (lf 3211591)) (node (lf 46731190542357) (lf 66524816023577) (lf 14832803997) (lf 3506557)) (node (lf 10551960982613777399830) (lf 118211393151111) (lf 7584194605) (lf 1490998)) (node (lf 15637749927) (lf 53331750412365) (lf 3162371) (lf 15637749927))) (node (node (lf 43433863667727) (lf 3691405331) (lf 66526426882073) (lf 3211609)) (node (lf 30238650327047) (lf 136902151184537) (lf 15101272273) (lf 113259361976336)) (node (lf 15101075615) (lf 13490512009) (lf 132506990543024) (lf 123158187999296)) (node (lf 4094042157) (lf 132505178595529) (lf 3522833) (lf 4094042157))))) (node (node (node (node (lf 1204359) (lf 11611234445) (lf 132506252353741) (lf 3244315)) (node (lf 113809185431691) (lf 1482805) (lf 53332287234073) (lf 3473761)) (node (lf 100615985504407) (lf 4362575925) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 15100780689) (lf 14564270217) (lf 203417436438578) (lf 123159127523406))) (node (node (lf 13356032135) (lf 97318524477583) (lf 14295916691) (lf 3457327)) (node (lf 1187857) (lf 31339772796951) (lf 136904298930329) (lf 3457387)) (node (lf 10330573011789929414664) (lf 4228243487) (lf 66528037642313) (lf 1277980)) (node (lf 1368103) (lf 14832738507) (lf 136905641238745) (lf 1368103))) (node (node (lf 10403045515) (lf 35737416572945) (lf 1761367) (lf 3375425)) (node (lf 5570453523) (lf 1515577) (lf 1810525) (lf 3424633)) (node (lf 10671579283) (lf 14228750536) (lf 199018853187658) (lf 131951999451166)) (node (lf 1035927981531652230) (lf 12322848423038629232654) (lf 210015311609918) (lf 1035927981531652230))) (node (node (lf 43431850270731) (lf 132503030833297) (lf 118761685926038) (lf 3457359)) (node (lf 954862087519248530) (lf 136901614297269) (lf 6376054863) (lf 3441023)) (node (lf 10671546511) (lf 1035945575462789254) (lf 1974385) (lf 131953610063926)) (node (lf 1400875) (lf 62128917192781) (lf 3293443) (lf 1400875)))) (node (node (node (lf 1543626759) (lf 15906250925) (lf 132505178546321) (lf 3473695)) (node (lf 113811198713999) (lf 7852204085) (lf 123709622509781) (lf 3359079)) (node (lf 100615985488019) (lf 4094009373) (lf 128108608413863) (lf 100065759117336)) (node (lf 15101075609) (lf 5302231115) (lf 8121131093) (lf 123159664394326))) (node (node (lf 756688309946753158) (lf 96768768688270) (lf 6241820755) (lf 3211569)) (node (lf 114908697059465) (lf 11437233557518980268054) (lf 9150562459341049888920) (lf 3441009)) (node (lf 14563877015) (lf 11806492703664705601592) (lf 13282196226605859799080) (lf 123155772080156)) (node (lf 10846928735012546469894) (lf 15906513101) (lf 136905573990584) (lf 10846928735012546469894))) (node (node (lf 13624369291) (lf 91880723694654925561987088) (lf 52232641470535) (lf 3506497)) (node (lf 12013723795) (lf 66524816023607) (lf 53332555702301) (lf 3539321)) (node (lf 33537051025421) (lf 12027664488512367419398) (lf 1941613) (lf 105564793733166)) (node (lf 3825606697) (lf 113813078204559) (lf 1056833) (lf 3825606697))) (node (node (lf 25840603766799) (lf 7084346957107568115856) (lf 53332287348821) (lf 3162451)) (node (lf 17044108140551) (lf 101717107875993) (lf 12987084341976450695256) (lf 83572547584016)) (node (lf 12953313437) (lf 7047028807) (lf 13577380161132188794928) (lf 1753174)) (node (lf 96218878664843) (lf 62127843385361) (lf 3449251) (lf 96218878664843)))) (node (node (node (lf 9597689991) (lf 1433647) (lf 8855378520966094717072) (lf 3195173)) (node (lf 96217938911367) (lf 12148170901) (lf 136904298930391) (lf 3506535)) (node (lf 118208171532423) (lf 105565801316508) (lf 127558852591782) (lf 117657945423896)) (node (lf 1008911880251736216) (lf 13893197963) (lf 16443408564) (lf 126458870415456))) (node (node (lf 1812045835) (lf 35737416622125) (lf 16443416787) (lf 3326259)) (node (lf 14026940553) (lf 101717107957911) (lf 1810643) (lf 3539313)) (node (lf 17044376608787) (lf 12953559225) (lf 136904835915977) (lf 95668115193886)) (node (lf 127005875314855) (lf 8707854109071898132620) (lf 7315628093) (lf 127005875314855))) (node (node (lf 86321394720907) (lf 132503030849709) (lf 12617996333166656798742) (lf 3195205)) (node (lf 14161436819) (lf 66524816023605) (lf 15101305045) (lf 3391869)) (node (lf 1302559) (lf 127008023060679) (lf 892973) (lf 126455514972206)) (node (lf 7046766601) (lf 114363102445710) (lf 8657969249) (lf 7046766601))) (node (node (lf 43432789794827) (lf 8855301943827363070096) (lf 53332287348761) (lf 3473751)) (node (lf 47832447000599) (lf 136902151184565) (lf 123709890961617) (lf 100065222246416)) (node (lf 15100797081) (lf 14027399367) (lf 132506789224625) (lf 2031736)) (node (lf 1417261) (lf 132505178595533) (lf 3383707) (lf 1417261)))) (node (node (node (lf 11208351879) (lf 11142112670088899674126) (lf 5839151123) (lf 3162407)) (node (lf 6420178585566483398790) (lf 16443220149) (lf 136903762043033) (lf 3309929)) (node (lf 7895918115861830975622) (lf 4362592303) (lf 62129454243913) (lf 136349643374616)) (node (lf 1417385) (lf 6241787981) (lf 13872528070710125199448) (lf 136354877866086))) (node (node (lf 5033385995) (lf 62125695688721) (lf 16443482325) (lf 3473719)) (node (lf 1812111379) (lf 101167352135846) (lf 14161633435) (lf 3506547)) (node (lf 87421711769739) (lf 178126521466952) (lf 136904835670185) (lf 113260301500446)) (node (lf 127005875298439) (lf 43435743043599) (lf 1711438234393477180) (lf 127005875298439))) (node (node (lf 918820095555379338) (lf 132504104607919) (lf 119311441649815) (lf 3342663)) (node (lf 117108257235091) (lf 66524279021593) (lf 14832738461) (lf 3539325)) (node (lf 10551960982613777399822) (lf 127007486173319) (lf 132507057627309) (lf 105565330604086)) (node (lf 12416589993) (lf 53331750412361) (lf 3187075) (lf 12416589993))) (node (node (lf 81604190059559036492267526) (lf 1378131176279400466) (lf 66526963769429) (lf 3318163)) (node (lf 47830836371463) (lf 7084382990303170461848) (lf 123709823844560) (lf 117657408552976)) (node (lf 10537345169) (lf 14564335817) (lf 132506722107568) (lf 126456722931776)) (node (lf 7315267629) (lf 114912858284177) (lf 3277079) (lf 7315267629))))) (node (node (node (node (lf 1204363) (lf 15906218155) (lf 132505178579089) (lf 3326235)) (node (lf 113809185431687) (lf 3825639475) (lf 66526963769369) (lf 3490145)) (node (lf 118208171548823) (lf 4362575917) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 15101075613) (lf 15638012041) (lf 203416228479026) (lf 126457662455886))) (node (node (lf 13745036271623) (lf 96218744414351) (lf 14430134419) (lf 3506479)) (node (lf 10035389090457605750796) (lf 34638441930791) (lf 136903761928345) (lf 3285391)) (node (lf 10330573028832560988180) (lf 1581121) (lf 66528037642281) (lf 105563585773596)) (node (lf 56628540153895) (lf 15906480331) (lf 136904835801273) (lf 56628540153895))) (node (node (lf 11476787339) (lf 62126769446953) (lf 52232775721043) (lf 3408193)) (node (lf 10134659219) (lf 35737953558581) (lf 6510321749) (lf 3449251)) (node (lf 10671579275) (lf 1630279) (lf 199018853187626) (lf 136350046027806)) (node (lf 3288670247) (lf 114912858300615) (lf 1056889) (lf 3288670247))) (node (node (lf 17043571204103) (lf 106114751733905) (lf 118761685827734) (lf 3490127)) (node (lf 1237015) (lf 106115288719529) (lf 6376054815) (lf 3473791)) (node (lf 87421510402190) (lf 1646665) (lf 62129454063665) (lf 136351656640566)) (node (lf 3154485291) (lf 53331750395921) (lf 3326211) (lf 3154485291)))) (node (node (node (lf 2617368583) (lf 12684992653) (lf 132506252353681) (lf 3490079)) (node (lf 96217938911371) (lf 4094074901) (lf 136903762043093) (lf 3408231)) (node (lf 118208171532435) (lf 106115557138589) (lf 15571148998) (lf 1245208)) (node (lf 15101075601) (lf 5302214667) (lf 8121131061) (lf 126458199326806))) (node (node (lf 900812294115631238) (lf 96768768655502) (lf 7852433491) (lf 3162419)) (node (lf 11879456911) (lf 11437260579666835849238) (lf 9150593986187843141784) (lf 3457393)) (node (lf 14564139161) (lf 11806492703664705601584) (lf 136905372803303) (lf 126454307012636)) (node (lf 100617059377319) (lf 14027432077) (lf 136904768684216) (lf 100617059377319))) (node (node (lf 13624500363) (lf 91882494649641645356941328) (lf 12617996333166656897094) (lf 3522881)) (node (lf 14161207443) (lf 31339772715033) (lf 6510321693) (lf 3187075)) (node (lf 51131384569883) (lf 118211393167559) (lf 925805) (lf 113261375242286)) (node (lf 3288670217) (lf 114363102478534) (lf 8658034801) (lf 3288670217))) (node (node (lf 43432789811215) (lf 8855234388183685070992) (lf 66526426882133) (lf 3277139)) (node (lf 30238650343447) (lf 136901614297257) (lf 12987084341976450695248) (lf 85771570872336)) (node (lf 15100797085) (lf 5973352521) (lf 13577380161131920359472) (lf 1835104)) (node (lf 11678351531) (lf 62128917192721) (lf 3482023) (lf 11678351531)))) (node (node (node (lf 11208302727) (lf 26941189349415) (lf 8855446076609772716176) (lf 3260709)) (node (lf 113810124955783) (lf 16443154611) (lf 123709622509721) (lf 3539303)) (node (lf 118209782210711) (lf 105565801250972) (lf 15503769766) (lf 123155503644696)) (node (lf 1008911880251703440) (lf 113263389532298) (lf 2039929) (lf 131956428636256))) (node (node (lf 1812062219) (lf 35737416622121) (lf 14295916693) (lf 3359031)) (node (lf 14027202705) (lf 101717107859607) (lf 14832787611) (lf 3359091)) (node (lf 17044376608779) (lf 12953559217) (lf 136904835915945) (lf 100066161770526)) (node (lf 100617059360903) (lf 1695823) (lf 1711438234930479196) (lf 100617059360903))) (node (node (lf 95117487743115) (lf 106114751783081) (lf 12617996332616565440534) (lf 3293509)) (node (lf 7748434236364146507923) (lf 66524279119897) (lf 15101305037) (lf 3416479)) (node (lf 17044242358287) (lf 118210990497927) (lf 7315497005) (lf 131953073193006)) (node (lf 11879653543) (lf 113813011087502) (lf 8657969217) (lf 11879653543))) (node (node (lf 25840603750407) (lf 1466419) (lf 66526426882121) (lf 3490135)) (node (lf 30238650327059) (lf 106115288604825) (lf 15101305049) (lf 1179664)) (node (lf 12953313425) (lf 14564270279) (lf 132506990739664) (lf 113262583201856)) (node (lf 3288703019) (lf 114912858316945) (lf 3244303) (lf 3288703019)))) (node (node (node (lf 13355835527) (lf 11142112670088899641358) (lf 1522263958689046546) (lf 3162411)) (node (lf 7600770206283894702214) (lf 9002857885867424759956) (lf 136904298930389) (lf 3342697)) (node (lf 7896026205551422750854) (lf 4362592287) (lf 62129454243881) (lf 86871887822876)) (node (lf 1482921) (lf 7315529805) (lf 13872528070710125199416) (lf 136355548954736))) (node (node (lf 5033517067) (lf 35737416605713) (lf 14832803989) (lf 3522871)) (node (lf 1812127763) (lf 101167352135830) (lf 1728667) (lf 3252619)) (node (lf 10671595675) (lf 1679561) (lf 1080992019110232232) (lf 117658348077086)) (node (lf 819750800968704134) (lf 12322848423588720623686) (lf 1056863) (lf 819750800968704134))) (node (node (lf 918828892453732493) (lf 132503030849681) (lf 118211661586583) (lf 3359055)) (node (lf 117110136316053) (lf 94300641405253634983526424) (lf 6510338135) (lf 3359103)) (node (lf 10551960982613777367054) (lf 127008023044231) (lf 16108069068) (lf 113261912113206)) (node (lf 15637815465) (lf 62128917192783) (lf 3195139) (lf 15637815465))) (node (node (lf 81605370723237347941498886) (lf 100617462112403) (lf 53332287332377) (lf 3375457)) (node (lf 47832447049751) (lf 9150418326558640242840) (lf 843875) (lf 123154966773776)) (node (lf 12953297049) (lf 15638077641) (lf 7852417075) (lf 131954281152576)) (node (lf 7315365933) (lf 132506252353743) (lf 3424537) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8637f823d0ea5 0x1e8e11e824b0e99 0x1e8c379823b0df1 0xf7c27083be8f47) (w 0x1e9e1be83448f4b 0x1ea61eb837507a5 0x1a323d5c06d0439 0x1b8430447ad8dc2)) (q (w 0x1e5428d87988c13 0x1ec624387188f5f 0x1c6a3d9c6e10c89 0x1ed63cf8797090e) (w 0x1ede04683f707a5 0x1e52327c5f30c9d 0x19323d8c79d0f62 0x1ee630783310be2))) (q (q (w 0x19243ddc6c70d89 0x1b1436386ac8f7b 0xcc23e0c56f0f7f 0x17cc36647c38496) (w 0xd123e2c6110b42 0x1b84310449b8936 0x1b1436386828c43 0x16843e4c4f10f8f)) (q (w 0x1f3627184f08f97 0x19fa3e7c51b0b39 0x1f4e0af87d18c12 0x1f562fa86df0b89) (w 0x1b7a3ebc6e10d81 0x171433f87d98dc2 0x1b023eec4f10fb7 0x1f3c28287df8f5a)))) (q (q (q (w 0xfbc38047e18a36 0xfbc37847e38f36 0x17bc34947e58e8a 0x1b243f3c50b0d27) (w 0x1f663ec86c08fd3 0x1f5c31b47eb8b8a 0x1fb60ed85428faf 0x1e9a3f7c01b07a9)) (q (w 0x1fce1ea87f18746 0x1b7c3fac6e10d51 0xfdc1fe83448fef 0xff62f9861087ef) (w 0x1f3a10dc1a90435 0x146c12583ef0f82 0x1fe611d83308f83 0x1baa3fdc6e90b89))) (q (q (w 0x184630885c50be6 0x1ff631286b10c19 0x13c23ffc34707a9 0xc6c3ad480187de) (w 0x1d2c04d87389007 0xf5a402c31d063e 0xc743a547f38fe6 0x1dd423987dc900f)) (q (w 0x15ba404c76d0ede 0xcc4278880b8b36 0x2036322867f0d52 0x18ba407c40107a9) (w 0x45c0b3462f8d9e 0xde428685409023 0x15f41d685789027 0xdd41be8466902b))))) (q (q (q (q (w 0x941aa81c0902f 0x1a363fa868c9033 0x153c28d85090ad2 0xfd41a2481b8b8e) (w 0x57a40ec37506c6 0x15e240fc32301de 0x10cc3f848218a5e 0x208e0dc85108fe3)) (q (w 0x1d343ae877d0a5e 0x16ba3a6c7810efe 0x1b5c3404825893a 0x17d436948278daa) (w 0x20ae34486869053 0x199a332c6b10cc9 0x17b431d46678d12 0x1b5436b86468c77))) (q (q (w 0x5040a18008905b 0xcf42f48658905f 0xfe41a248318c36 0x20d61ac83ce9067) (w 0x1712419c4d71065 0x124424d46e58dca 0x126e0dc822a8923 0x87c41bc5ef0c49)) (q (w 0xb1415748398c96 0x20f61f983449077 0x20fe39e84e70f05 0x20fc27484e50e7d) (w 0x5140a38008907f 0x18de37086369083 0x1912421c7bd0b41 0x562422c2af0c6e)))) (q (q (q (w 0x1b1c33941598f8a 0x1f1622a860b0ce7 0x1b04423c6e10ce1 0x1ad2424c5a108aa) (w 0x1b9a425c56f0be6 0x18962e286250d62 0x17cc314484d843e 0x213e33986628be7)) (q (w 0xb0a428c1ed0459 0x211c33f48538372 0x215e36b86d490ab 0x16b2307c5f10c1d) (w 0x1ecc3384859893a 0x216e04d81668ce3 0x17c62f8868709dd 0x186a42ec09b0459))) (q (q (w 0xf5a2f4c19b0bd2 0x137c3b6461b88be 0x109c232485f8ede 0x218e048800890c3) (w 0xcea432c08f02cd 0x514004486784ba 0x21ae370865e90d3 0x21be1e1886d8cfe)) (q (w 0x1422438c35907a9 0x199430648738d22 0x21ca43bc3c310eb 0x171c3cc48738bda) (w 0x17543cc48798b96 0x1a4c33a487b8b9e 0x27243ec4550a12 0x21fe1ea83cf0092)))))) (q (q (q (q (q (w 0x1d563ab881b0ea9 0x1d623e2c7c502bd 0xc9439c47558eaa 0x1cd2441c74b1103) (w 0x8c239ac74f09d2 0xd9402788858372 0x221e04983d507a6 0x171419787b30dbd)) (q (w 0x1c823d9c3090dbf 0x81c11547218612 0x22261ff82550af6 0x1e2a445c51b0a11) (w 0x1e4a446c74709d2 0x57a447c74709ce 0x3923dcc31f0f72 0x1ff40af40e5852a))) (q (q (w 0x15f23fec325043e 0x108c2324891903a 0x15e41bf85409127 0xa5c14048958af6) (w 0x6bc12b822e912f 0x1ba634486e89133 0x1e7a44dc61102bd 0x21ee43d87970ba2)) (q (w 0x22761be83830af9 0xf5c1be83a3082d 0x17bc357489f87aa 0xfec29883889143) (w 0xd041a184168713 0x1a8637086a09147 0xd741ea48a58d82 0x6740d082fe914f)))) (q (q (q (w 0x22ae11c83309153 0x16fc11c88390661 0x1b1c35d48398b86 0x1b8637086b68d77) (w 0x158a456c54d0af1 0x22be2be8579075a 0x162c2dd48b183c2 0x17ae2f586d51167)) (q (w 0xcb245ac1dd04d9 0x22e62dd88b7905a 0x1aa245dc1a91071 0x1b5c31c48bd8dc2) (w 0x20a435b46398d72 0x22fe3e384f29053 0x1b62460c6c10b45 0x17b636285bb0bda))) (q (q (w 0x1b1608a810f0011 0x1b0a461c3d907a9 0x1b3c2ed46c390ae 0x66c0008613118b) (w 0x7a60f381e9118f 0x1dac39c808b0ded 0x232e24385a09193 0x1ae2466c58b0e8d)) (q (w 0x1b8436048cf8dae 0x1b5c34748d18b06 0xe2c2a246b98d72 0xaee13b82ba91a7) (w 0x176e2ee85db0001 0x222eec37506c9 0x13ca46ac113021a 0x215c35548d7890e))))) (q (q (q (q (w 0x236601183d48d57 0x168a46dc58b0b09 0xf4a3ebc2af0fae 0xe542eec3d70bba) (w 0x237e10081f091bb 0x238616582cd0e39 0x9a4471c3190675 0x239e0ce819f11cb)) (q (w 0xd12474c39107ad 0xb4446548eb87f6 0x22fe24388bf1197 0x16da476c1a90a15) (w 0x8f42b748ef899e 0x146c2d148f187de 0x197e3fa865e91e7 0x17be35785ef0c95))) (q (q (w 0x1a92357c2cd0e75 0x82411646a58d62 0x75c11647f58406 0x1a8e36b86a291eb) (w 0xcea47bc4350851 0xfec1ea48f985ce 0x1dac270876e91f7 0x23fe2a6854491fb)) (q (w 0x19b632986cf0cd9 0x20ca480c5190a09 0xffc27e483389aa 0x241604b80089207) (w 0x241e2be85190b45 0x1f0e2e185bf0f85 0x1d5e3ab82390e05 0x1d5a484c2150476)))) (q (q (q (w 0x16fc47947578f46 0x242e2a785bc91e7 0x59a486c2d10f01 0xd12487c0970042) (w 0x123424989118722 0x24561ca80089227 0x119448bc37706c5 0x12fc0b3491988d2)) (q (w 0x24762a7856c9237 0xf5a348c6c70d21 0xd3c1a2491f86b2 0x248e26b83449243) (w 0x2496261882f0321 0x249e010802508d1 0xf4a494c4390689 0x941e8492b8136))) (q (q (w 0xd3c1e7492d803a 0x24c60a28166925f 0x9d2362c0090d8a 0x1fc423349338342) (w 0x15ec0ef85408fe3 0x124c1a249358aee 0xb043ae4937891a 0x11a249cc2c505a2)) (q (w 0x128c1a2493b86b6 0x24fe0ce8300927b 0x13fc2fa86b70b01 0x1ade26b89368beb) (w 0x16a42d7829b0b29 0x250e26a89229283 0x16824a2c4b508c9 0x674138494788f6))))))) (q (q (q (q (q (q (w 0x13fc282427184e6 0x186c26142738a36 0x252627f877c8c37 0x252e28c85890b51) (w 0x16a42d681e10a7d 0x15bc3468508929b 0x77c2d7494f8b7e 0x8c40f6827503ba)) (q (w 0xfe441e4951845e 0x254e04d83d6907b 0x18a24aac3ff079d 0x7640e046299096) (w 0x255e16182bf1097 0xcf400088c50ca5 0x36401580270ca7 0x36e093812901b6))) (q (q (w 0x66a462c4090689 0x139437d48319062 0x13943a849598dfa 0x13943c4474f8e9e) (w 0xddc1b047518f22 0x1ace34486b292b7 0x1d263a4806d0de9 0xece1d583b30171)) (q (w 0x16824aec27f057d 0x162c3ecc5c50fb2 0x25863ed84ec92bf 0xa601482dd0251) (w 0xcb24b1c49508c9 0xcb24b2c5cd0612 0x158a421c5d31086 0x153c2a249678762)))) (q (q (q (w 0x641bd803092d3 0xdee297857c8033 0x25ae22a885509e1 0x168c11985190af9) (w 0x24f24b6c2db0662 0x1014462493d893e 0x15dc1068966918b 0x7b40d1496f8afa)) (q (w 0x25c60dd81b10012 0x22742bc855d0689 0x1f463e884f092e7 0x146c24387c90b45) (w 0x25d61ac84688f93 0x21fa47ac8f50461 0xf4a4bbc3d5003a 0x1a1a4bcc04d008a))) (q (q (w 0x21b41df46878d66 0x1f440ad46b389e2 0x25ee1ef85688fa3 0x25f60da85330a21) (w 0x13b24bfc3dd09e1 0x1ba433b4981890e 0x1712374c4550b8a 0x133c4b049838dc6)) (q (w 0x1b5436b86e2930b 0x1b5e2db86d58b8a 0x16e232cc6590679 0xb442d146e38da6) (w 0x15a43468504930f 0x19de34486769313 0x1ba607f83230dd1 0x1bac31fc6510c7d))))) (q (q (q (q (w 0x15a24c5c5c50556 0x62c04e498d87b2 0x11840118464931f 0xf4c00f83ce9323) (w 0x11824cac3ff1327 0x11824cbc99106c6 0x264c1b2499988d6 0x12544a6499b879e)) (q (w 0x267e24a84fc933b 0x7024d0c7eb0f9d 0x268e15e82bf0042 0x17124d2c0ff02b5) (w 0x146c28247f78fee 0x26a606782be934f 0x14dc28881d90b5d 0x26b60da85109357))) (q (q (w 0x1aac2db49af8a6e 0x941b049b18ad2 0x145a4d9c50f0a22 0x1fb428b435d86ba) (w 0x14bc2d447ed8a1e 0x26de00e83d4936b 0xb024dcc38b1335 0x76c29f49bb85d6)) (q (w 0x195e32b833c937b 0x16724dfc1210201 0x72c29649c18f8e 0x265a4e1c5050a16) (w 0x19b419e49c5892a 0x21be43784f08cdb 0x1e924e3c0ff0555 0x14642ce47a58692)))) (q (q (q (w 0x272e1ac84609393 0x141a4e6c52f0aed 0xb6c42149cf834a 0x274e037815c93a3) (w 0x21de037887702b9 0x3924eac2eb0b59 0xc9c3ab40e58192 0x241604889048eaf)) (q (w 0x1f323e7c5cf0f9d 0x138c40f47cd8bb2 0xe261a88388903f 0x2002465c5d11195) (w 0x173c3f048018baa 0x269619189a48fc3 0x24e23e0c5d30f81 0x174445f493985b6))) (q (q (w 0x25ae26f896a917f 0x1f42359c4e10d65 0x13a443b47d189c6 0x1ece2e687b290ef) (w 0x20323e4c5d10f91 0x23c4a8480d8ba6 0x275e1f784f292a3 0x22f2c5e50001)) (q (w 0x177c00045e78bce 0x17862f080008bbf 0x66a000c5e30001 0x18540cd45e38c26) (w 0x185630b819a8c27 0xcf20cdc6190335 0x1bac2e2433d8caa 0x171637385c48c2f)))))) (q (q (q (q (q (w 0x17e22ffc6c70bfd 0x1a2430045f98d62 0x17ee32885fa8c03 0x1872301c6510c05) (w 0x1b3c30f46198d9e 0x177e36885de8c3b 0xcf2309c6d10c25 0x1afc2f0433d8da2)) (q (w 0x187e353866a8bc3 0x1852000c6a70001 0x19f42f246158d4e 0x194633e86568bcb) (w 0x18d2303c6430c0d 0x190c32046358c86 0x179e32185e68c83 0x2692321c1db1025))) (q (q (w 0xc443465589ce 0x19ae27386e88caf 0x194233ec85f1011 0x15f2237c47708de) (w 0x158c106819d0a82 0x167a344c93508ef 0x1b042b585b90656 0x260c3ea88a110ae)) (q (w 0xec42bd432b8b8a 0xdbe1b788308d4f 0x1ac629085231061 0x1afe00280cf12ad) (w 0x15b2363c7d50c89 0xe444cd46cf8fee 0x15f410685628da3 0xc1c2f446e78aee)))) (q (q (q (w 0x1b1e36383308dd3 0x1bae2b686ab0b71 0x202619887bd0b45 0xaf2367c54f0d9d) (w 0xe441e9481383ae 0x1fec307815a910f 0x1ac1a583c2934b 0xd2e42b868e80d7)) (q (w 0x1a3e17a82f90345 0x11424ecc0e708cd 0x7400449db81ea 0x17b62f685a093bb) (w 0x14a24efc5890b01 0x22309c6130d36 0x22944b449e18092 0x22962c584ff0f9e))) (q (q (w 0x1ffa4f1c421132d 0x274a3ffc45500c2 0x156441849e58c22 0x13fc4c448318ab6) (w 0x274618489d093cf 0x15a24f4c7f70ad1 0x3c444d49eb8a9e 0x27be29789b293db)) (q (w 0xcc42f7c5ef0add 0x17be2f7832e93e3 0x1afa4f9c2eb0b5d 0xd1c23446bf81aa) (w 0x27de03c865293eb 0x16da4fcc1d30a51 0x14c428749fb8a9e 0xd5428749fd86aa))))) (q (q (q (q (w 0xde41ba857693ff 0x15ec1bf85789403 0x2816135857c9407 0xefa503c10b08cd) (w 0x24d21dfc39d0736 0xe9c1cb4a0987b2 0x16744fc85a09417 0x28361ef87dc93f3)) (q (w 0x160c2c080c5083d 0x284618781a2941f 0x119a509c4270011 0xe6c2a24a15868e) (w 0x1942f3439b8742 0x28662f4869e942f 0x286e2dd882709d9 0x27ea336c66d141d))) (q (q (w 0x39409849fb8b16 0x145c1bc851081cb 0x28761af8466941f 0xcc250fc3570689) (w 0x34415f4a218c8a 0x28961c186e69447 0x289e19f85310dcd 0x136e26e84db0689)) (q (w 0x119a26ec5890b55 0xde44a04a29822a 0x28b63ed84ee9457 0x16f2517c2eb0675) (w 0x940df4827904e 0xa02518c5110a1e 0x28ce16182c10522 0x119a51ac113037a)))) (q (q (q (w 0x115a51bc3550932 0xd1207cc41d01f2 0x123c1a24a398a72 0x14d42874a3b8932) (w 0x27fe29a89fe947b 0x26ca50ec1191439 0xd1251fc50f06ee 0x2502253c4a70942)) (q (w 0x14bc4da8a41887a 0x10e41d587a69487 0xd0429c89408f4f 0x291e16282ba948b) (w 0x29261a0837f1281 0x7ae2f1861d03d5 0x187637286bb0b01 0x15a2525c5190a1d))) (q (q (w 0x1a1445085b71296 0x16524a5c68110ae 0xbbc2d74a4d853a 0xe8c1d2899e949f) (w 0x14fc0cf8594874b 0x294e4d58a3094a3 0x16b252ac37d144d 0xf7c4f54a5785e2)) (q (w 0x296e1ac850e94b3 0x29761e783771335 0x119a52fc5910b59 0xd123f7c35b0fde) (w 0x14bc0e04a61886a 0x11d44ed4a638a76 0x16bc1788a5293b7 0x29961f784ee94a7)))))))) (q (q (q (q (q (q (q (w 0x1fbe3f789e107a9 0x15b22d8c5890b61 0x11c1e949e18d0e 0x1f1e3e384ec94cf) (w 0x17a2534c33d0cb5 0x141a535c241048e 0x57a291c523034e 0x8cc2b54a6d81fe)) (q (w 0x29be2d5833b0a32 0x15da538c379079d 0xfd44754a73874e 0xfec29c86e691d7) (w 0xfec4974a75868a 0x11de1d38476925f 0x24d2539ca730dcd 0x41415f447788ee))) (q (q (w 0x29e623984f094ef 0x141453dc5190dcd 0xf541e983470722 0x11a41e684c294fb) (w 0x2a0644386e694ff 0x2a0e26183cd02cd 0x1fb2542c1bd06b9 0x13c2543c50f0706)) (q (w 0xd4451e49c19382 0x2a261ec87dc947b 0x13c42d185670661 0x1f5441587bb0c8a) (w 0x15ba2b3c7fb0dca 0x2a2e1f788010d0e 0xf3a546c58b1085 0xddc2874a8f8972)))) (q (q (q (w 0x10a42614a918706 0x2a561a88a8e9527 0x15da54bc2770579 0x143a54cc3450762) (w 0xfcc49e4a9b8a5e 0x2a7e17c85ae953b 0xcea526c43d1499 0x209c2764aa18466)) (q (w 0x17ac3404827899e 0x1652551c4ed0bd7 0x2a9e2d58aa58876 0x27861f789e11001) (w 0x286a554c29d0b55 0x17043754a1b899e 0x17042c585ec8dd7 0x163c2c688308bdb))) (q (q (w 0x215c2e089fa8b1f 0xb742d14aab8d02 0x15ba293c5c10a4e 0x14962e083e90a4a) (w 0xab2185c30b0b75 0x33c00442ad8afe 0xd6c2334aad8042 0x2ac616d8766955f)) (q (w 0xf5a559c86b0785 0x2ad649d835b097a 0xd6c23384330fe5 0x162c3b34ab79276) (w 0xb54182832c9573 0xcb414685ba9577 0x8dc0cd4abd860a 0x162c4e44abf846a))))) (q (q (q (q (w 0x2b0612f822c9393 0xf5a561c2550459 0x70c1184ac58126 0x10e44914ac791ea) (w 0x8bc46f82309247 0x1f1607887c49593 0xf52565c25f045d 0x211c4604acd8136)) (q (w 0x12ac1a084ae9183 0xc7c2ec87fa8957 0x8ec28d8808895f 0x168c3ef85089013) (w 0x2b3e0ed81c28fbf 0x2b461ad808707a1 0x11da569c1a5043d 0x1142614a25944a))) (q (q (w 0xe541e783d70f4e 0x290652085a895ab 0x29464a08a511299 0x2b5e04980990011) (w 0x2b4a56cc6b90b01 0x18e41574ad38be6 0x16bc2c482c50b02 0x2ab423346398b52)) (q (w 0xd6428b4adb88c2 0x14640d287d695bb 0x1dba3ebc50f0a2e 0x168256fc73909c6) (w 0x95444a4ae18b16 0x1ae42c14ae3833a 0x2b962ba822c8d73 0x16fc314c629043d)))) (q (q (q (w 0xe8c2094ae78b86 0x24c6087893095d3 0x22575c8450661 0x845644aed819a) (w 0x6740f84aef8006 0x2b245638af18386 0x94260895295e7 0x51c0a280091592)) (q (w 0x2b1c0258af295eb 0x1fc63f883d495e7 0x2462422c8450659 0x7e44634af7884e) (w 0x2bee4208ade95f3 0x2b2257ec3970985 0x6e41604aff836e 0x10a41d584c29603))) (q (q (w 0x14442ba88a3082e 0xd940dc822f016e 0xe544a9892b06ea 0x45c08681130012) (w 0x2b7c47e809b02ce 0x2c1626d81989607 0x130c1d5841704ba 0x2dc42f810708be)) (q (w 0xdd404d8167045e 0x23f41ca89531256 0x23844224b0795be 0x1dca422c5c30b7e) (w 0x15e43b887751036 0x7b411189671482 0x11745638acf0986 0x26c0b3835908be)))))) (q (q (q (q (q (w 0x254c49583d9068e 0x2c1c42f81a5072a 0x206e5818adf11fa 0x26c40d86c510bd) (w 0x59c5778adf11fa 0x2bd447e8adf0136 0x1b1656f88fd0136 0x13c0e1835912a5)) (q (w 0x26c117822d03b2 0x2bae1658aea9037 0x143c28b81db037d 0x24ec219846695df) (w 0x25c4534af586b6 0xd7e1af8516914f 0xb0c16082e10501 0x2bbe1ac8aee9607))) (q (q (w 0x67c0ec8281057d 0x13ca583ca330382 0x1602279c91d0d0e 0x8f437b4b0989fe) (w 0x58455a8afa9617 0xd3c5284ab595be 0x18f4450891c95f7 0xfbc2e185bf055e)) (q (w 0x29a41a6463d8352 0x253c2ac806914d3 0x162428c89b115ce 0x121423f85ad0b5e) (w 0x13cc1f785bf08d6 0x16fc0d4863d058a 0xedc222874b07de 0x1a411e874a80d3)))) (q (q (q (w 0x1bda034c0e70d8a 0x8ec57544f382ee 0x6a427987690c7b 0x1a43a585c30b7e) (w 0x1c3c56f80e70d8a 0x186a034cadf020e 0x1dbc03484c5122a 0x2ad40b38115021e)) (q (w 0xeac20b406995be 0xf5c1e9834f129f 0x18f43b4817715cf 0x1d641ca81a90c36) (w 0x170c2df80090e3a 0x43c07385650d8a 0x2ad40b38115020e 0x186a575c06915be))) (q (q (w 0x15940bb891515ce 0x2ad40b38115021e 0x18f43874ae795be 0x18f62e185bf0352) (w 0x121c4fd86c311e5 0x186c262863d0e16 0x1da44708009072a 0x4540348aeb15ce)) (q (w 0x59c073810f020e 0x2ad43628adf0b7e 0x2ad4408875b0ede 0x2bbc3b8406995be) (w 0x59c08a86c51022 0x1a655a8adf00d2 0xd6448f87f112e9 0x10cc22c87f28c7b))))) (q (q (q (q (w 0x1a603487728fe3 0x235c16285ad0ee9 0x1a5431f882b055e 0x1dc427f850b0d2e) (w 0x16fc40e843d0ede 0xf641a384c50b86 0x41c07380690e1e 0x1b14408811515de)) (q (w 0xf5c1e9845d15be 0x20443ad8ab50c36 0x1dc2034cab515be 0x1a43ad874b0352) (w 0x1b14408811515de 0x45448a8ab515be 0x2ad40b38adf021e 0xde4233406995be))) (q (q (w 0x1a447e41078706 0x119400f891680d3 0x74519461b88d2 0x285246bcb07103b) (w 0x7c28b491788d6 0x162c2cf401f803a 0x1a448288fc942b 0x15ec3b9490595be)) (q (w 0x87c119823d156b 0xec428586970be6 0x6a4464834509fe 0x1a403081550b86) (w 0x1d2c47e83b715be 0x29fc21c87710d8a 0xf2c1a7834702c6 0x109c23288fd08d2)))) (q (q (q (w 0x2b7c0348165120a 0xbac5824ae78eb6 0x2b9c160812f0962 0x11a42328439069e) (w 0x5940b1842714fe 0x2b7c03488fd0116 0x10e42324905920a 0x2b7448244238846)) (q (w 0x275c464490591fa 0x16fc313882b0ede 0x11ac26283b702aa 0x108c448877308ca) (w 0x76c23481d714fe 0x2421389750382 0x58c04b8091120a 0x1a456f88fd02ca))) (q (q (w 0xfbc3aa49d78d8a 0x275c10f87530de6 0xcec3b487570ee6 0x165426d85ab0632) (w 0x7640ed81d71122 0xd3c4ab827f033a 0x7140e08423068e 0x109c4ba8a7f08d2)) (q (w 0x25c48281a50012 0x59447e80910116 0x170c034806102c6 0x2bb2034c6c515be) (w 0x108e16082bd0226 0x217a361c6c30b71 0xc24546406980d2 0xd4e1a988fa8d8b))))))) (q (q (q (q (q (q (w 0xfec373837907a9 0x1bce297851087f7 0x67c0ce81d711c5 0xafc15e81130382) (w 0x1d561bc83648ea7 0xd9242fc2930501 0x1ef4479489186ee 0x16fc16d847b0662)) (q (w 0x13fc2c148e38b86 0x1c403d86f091f7 0x1cf403686fa91fb 0x125441f48fd91fa) (w 0xd241e1490580d2 0x2b7e1f1856e93af 0x13b2573c07b1135 0x17242b44aeb899e))) (q (q (w 0x25ee2ea897a960b 0x1dba439c8730cc5 0x2c363878769031a 0x2c3e12b82510345) (w 0x2ad2588c3210e95 0x1af255ac3d907c6 0x1144ee46bd9056 0x1d6a4eec22d0456)) (q (w 0x5cc39c4b138646 0x2c5e1748b159626 0x1ce22f5c5eb09dd 0x23442cf4b199626) (w 0x1704361859e91a3 0x1da258dc54f0a36 0x2c5c58ec739063e 0x2c8604a8008963f)))) (q (q (q (w 0x2c8258bcb170ed1 0x1f1c2d04b21811e 0x7404d81c08f8f 0xd8650783609647) (w 0x1de22f8c5f10d95 0x141a365c77d0692 0x145a3bcc4ff0f5a 0x344161436186c2)) (q (w 0x2c9e4038b16964b 0x170418484cf0bd5 0x17ae3ba83e10b86 0x2c7a402c80502cd) (w 0x17ac3b74b2982ce 0x1bdc0b481750e4a 0x20143b58b290112 0xbc458b8b1f164e))) (q (q (w 0x201604a81668bd7 0x2c5c18d85eb0eb5 0x200c58b45eb8256 0xf841f78788964f) (w 0x2c9c0db82309653 0x2cae58f85eb1082 0x2458f81450bd5 0x2c7c5958095011e)) (q (w 0x28ca595cb17100e 0x144038b2d836e 0x2c7c58b8b27020a 0x17ac0258868962f) (w 0x17ae58b8b2b163e 0x2c5e0cc84950601 0x170c2e0823d13c1 0x1ccc2438706963f))))) (q (q (q (q (w 0x2cae4038768964f 0x2404d84270c35 0x21044088117011e 0x2cbe08385408c37) (w 0x2b82598c8c50af9 0xf0c3318ae18f76 0x1dac2e185c107c6 0x2cce3ba846b0dee)) (q (w 0xc040ee81e11661 0x21ba59ac17b091a 0x21be2e185c107c2 0x125459a8b330ee5) (w 0x11ac1a3886f0ede 0xa4406a846508d2 0x17ac16281b90586 0x26c3b5811700c2))) (q (q (w 0x186c40880890dee 0x2104408808f0012 0x2cce43080088c37 0x1dd43b7848710dd) (w 0x2cd6387876b0dee 0x2cd259bc0d50501 0xd1c59b895706b2 0x18408b846508ce)) (q (w 0x2cee21389749673 0x11a259ec3ef0f91 0x15f406a8b3f8796 0x2d0608b80910012) (w 0x2d04050800711ad 0x2cbc3b88b3d0ee6 0x1bdc08b85c312ae 0xd1c59a4b418eea)))) (q (q (q (w 0x163a59ac46912ea 0x1eec2d085278a4e 0x1dcc4008b1f0d06 0x10cc2588367113a) (w 0x1dd43b78b41166a 0x11ac387874b0dee 0x5ec19c81771672 0x2cac17582e105ce)) (q (w 0x210440880610c36 0x17ac16285c30b82 0x1451a458f822e 0x6dc14882c28c37) (w 0x28d62f58b2b0602 0x7645958095045d 0x2c0a58fc2e703ba 0x163c58f8a35000a))) (q (q (w 0x246c4934a35822e 0x45c51a801d1607 0x2cb45954a358b1e 0x163c0028a3505d6) (w 0x200c3b4458f822e 0x28d419c822e946b 0x2b2258fc58f1642 0x169c2884b35800e)) (q (w 0x109c00284651232 0x2c7c0878b350136 0x11ac1a3886e963f 0x109c59ac46508d2) (w 0x240108b029673 0x24c40d1822d03da 0xce458f82f905ea 0x1daa498c58f146a)))))) (q (q (q (q (q (w 0x26c59081651672 0x1bdc3b7893100c2 0x163c51a817702f6 0x2c0e588875a9263) (w 0x2cd2498c58f1262 0x7c258fc22d00c2 0x2ce65888b35811e 0x7640e1800303e1)) (q (w 0x2d0459c822e9683 0x1d6c58885eb1152 0x15242ab88c69673 0x4a41c680d9004e) (w 0x1a8406d81270052 0x13c4345867f0c06 0x59c3b580e707c2 0x7c4019804b1036))) (q (q (w 0xbfc142816d0e4a 0x2cd411781d90376 0x170c2e081e51672 0x2c444548a35058a) (w 0x1dd4243858f0eb6 0x9e2f5870f1262 0x1dac0878427163d 0x9c116809b1642)) (q (w 0x9e2c7875b1622 0x1eec29285271195 0x278434286831142 0x8cc12e87731002) (w 0x28d42e185c1004e 0x121c2c7875b1622 0x17ac38789310eea 0x163c0bd8a34804f)))) (q (q (q (w 0x28d427980270ede 0x45440240278b1e 0xf8426788be81b3 0x7660db82c2822b) (w 0x1f1a17fc0a102cd 0x21ba279c5c30b82 0x264408d45258692 0x84117452788ca)) (q (w 0xe0c4de45498036 0x16ba2abc5ab0b5a 0x165421d8341137a 0xe741b7458f8aae) (w 0x15a40fd81cd0516 0x17242b585b90b6e 0x1f1e1a1841286df 0x7c2402c3df09dd))) (q (q (w 0x15aa40dc22f008e 0x231451348a98a36 0x231427e48bf8682 0x103620683449263) (w 0xb04049809915d9 0x20f2588c22f057a 0x2b642824b1f886a 0x17242a789e895b3)) (q (w 0x33c15f8ace93d3 0x2341e94b21800a 0x16bc3a34b358802 0xc5a59cc46b08e6) (w 0xaf218ac3150342 0x1f9c2e2431785d6 0x11ec38747e789fe 0x9456d4b418eea))))) (q (q (q (q (w 0xdfc2a14b438006 0x2d1e25a8460968b 0x1c5e239847b0e2d 0x1c5c38e84750f31) (w 0x1e3424387148e2f 0x2d2e14b8b369693 0x14fa5a6c43d0b29 0x1052572c37f15ca)) (q (w 0x1e4a5a7c3410686 0x1e0a5a4c7171692 0xaf25a8c71308ea 0x2d2c15f4b53852e) (w 0x2d5617589d508ca 0x16e25abc1110011 0xe4c2614b599052 0xde44cb4b5b89ae))) (q (q (w 0x23c5094b5d88c2 0x284e40880d908ca 0x284a1a5c34b0a0d 0x11c1154a13822e) (w 0x2d86066828096bf 0x1cfa5b1c2c1057a 0xc445084b658216 0x2d7e5af822e9423)) (q (w 0x2d9e1ff840f11f9 0x2da60ef81db045d 0x2dae3aa8ae507a9 0x22ba1fdc33f07f5) (w 0xde42d74b6d8a76 0xd244b54b6f88c2 0x11ac2d78b4896e3 0x24762e4891c96e7)))) (q (q (q (w 0x242a5bac5c71165 0x4640ec490b8b92 0x274e27489d283b3 0x2aea07cc4e701f1) (w 0x139c5364abb8b8e 0x12be27184ae94db 0xcb2271c5d51009 0x12645b748058bb2)) (q (w 0x29662ea8a5896df 0x26825b6c19d16d9 0x171c4af49a18b9e 0x26c62e489b092bf) (w 0x22e2368c33f0da1 0x17544f048b98b9a 0x2af62e68abc93c3 0x27023e2c4e70f89))) (q (q (w 0x4bc58b49c18ba2 0x202618e8808962f 0xcaa33ec87b0cf9 0x17244a5432b8b8e) (w 0x252e2e9896c90f7 0x29b24b6c4df13b5 0x138427149db8646 0x27ee2e789fa89c7)) (q (w 0x2daa404c5d71011 0x17dc03f4a6d91ea 0x2cb458c407f8bc2 0xc002814896d7) (w 0x2dde18488b88293 0x237a5bcc4ff0a0d 0x2b3a46fc231009e 0x68a5bdc0250a1a))))))))) (q (q (q (q (q (q (q (q (w 0x209a5bec57b0422 0x1512413c5c30b82 0xf8439449b99372 0x81c0f84b7f8dde) (w 0x2e025c1c04f1703 0xcea5c2c22b16be 0x1d541e74b8785c2 0xb9c17081a29713)) (q (w 0x2e3649e89d49717 0x14225c7c33f0ac5 0x4344ae4b918692 0x1de628c87789727) (w 0x68c19d8293057d 0x28bc44a4b959716 0x226411682070fea 0x21025cbc22f0372))) (q (q (w 0x140e04b99836e 0x2e765b18b9b8502 0x5941604b9f8526 0x15ec1e585169743) (w 0x2e8e0dc822b040e 0x24dc204836308cd 0x2dae0028b6a974b 0x844101849b15c5)) (q (w 0x6e40d788948937 0x206e40d822a974f 0x286a5c7cb8f0a81 0x242a50dc5c30b82) (w 0x6e42ab4ba990ae 0x2e865d0822e9757 0x217a5d6c04f0bb9 0x217e16082bd019a)))) (q (q (q (w 0x27725d7cbab0581 0x170c43e4bb18096 0x1444507854290fb 0x146c46084548a87) (w 0x23062e185c10692 0xf7c5b8c5c116e1 0x2ed65c981a29767 0x2bda5dbc8411021)) (q (w 0x2341ea4af78222 0x2eee0da8b629773 0x14aa5dec1a516f1 0x14bc2d54a199432) (w 0x108c0db8008977f 0x1bfc1f187849783 0x2f1604980089787 0xaf25e3c09911b1))) (q (q (w 0xa5c15f4bc984fe 0x6c5644bcb8b56 0x2f3e0dc8542979b 0x288a5e8c1131465) (w 0x2f0446a885b021a 0x2f4e4d782749447 0x25aa5eac10d02cd 0x228c2544bd7868e)) (q (w 0xd842ba892a97b3 0x9c15f4bdb8a22 0x2f7e2a6882697bb 0x8bc5af801b013d) (w 0xaf40d781a297c3 0x2f8e19a830f0622 0xf6426285f10b45 0x15e42bd81530a32))))) (q (q (q (q (w 0xadc1158b85040a 0x219c3ba82c51716 0x170c2e08be3145e 0x31c06680cb04ba) (w 0x1c3c088876d08ea 0x2dc43b842058206 0x100c117876b0372 0x209a2f8c3d90162)) (q (w 0x153415b88670606 0x219a5b8c25d0af6 0x2dc45c24be38606 0x1c940c985f10af6) (w 0x9743b78475040a 0x39c088870f0eda 0x2e142bd42058206 0x158a5b8c25d0be3))) (q (q (w 0xd243b58955074e 0x1d54433887d0422 0x6940dc82b70ee2 0x15f42bd851916e2) (w 0x1db412e854901ce 0x68c14e886697cb 0x110c5cb88991716 0x13e427d88c5013e)) (q (w 0x2f9e0c7825d07fe 0x219c2d6829d16f9 0x6bc15b846b1682 0x8145f38b7117ca) (w 0x152408881030eda 0x31c067800704ba 0x2d7c00442059632 0x2dc612e8549056e)))) (q (q (q (w 0x1db433f83491565 0x64c267810b09de 0x1c942e185c10ede 0x2e3421a8b5c9567) (w 0x101427d88c5023a 0x1dac3b88ab3031a 0xf6405880930372 0x24030822b0af2)) (q (w 0x80c108831116fa 0x6840ce8b970936 0x2dc4433825d0a92 0x10842304ab3840a) (w 0xffc27d88c506c6 0x12544ea4b8d8812 0x2e342be857b171e 0xa740dc818d023a))) (q (q (w 0x245af81af0346 0x219c559825d0a92 0xc25c6c20516e2 0x123c4ea4be5870e) (w 0xdfc2038541068a 0x10c4578be50172 0x4740c98083045a 0x2d7c0dc81af0a92)) (q (w 0x11cc5ef4be584ba 0x1db42d68775174e 0x1dbc5f2810b025a 0xa741878725171a) (w 0x245af81af0346 0x219c181825d0a92 0x2c64559820516e2 0x100c1ff8192840b)))))) (q (q (q (q (q (w 0x81412e8b949567 0x1daa5b8cb19035e 0x12743b6834911d6 0x16ec2c489d50942) (w 0x1a043d688570a12 0x2c3426784ef0cfe 0xc9c2e185c10242 0xf640dc8771034a)) (q (w 0x16b400388968943 0x64c55984fb013e 0x2c415f85190942 0xc445be85790e4a) (w 0x6845cb849b0422 0x974433830316e2 0x2c640db81af040a 0xf3c25c89028937))) (q (q (w 0x1a24321889d0943 0x2acc0c985bb8afa 0x3c443e4b71811a 0x21f638783491682) (w 0x146443e8b2f0ed9 0x213c229487d8ee2 0xd245a080f10786 0x2e94261876d0832)) (q (w 0x27c27c80450092 0x15f41ec80b10326 0x1c3c3b885c310fa 0x6945b8876b00c2) (w 0x1de42be484f8bd6 0x1f2c2d083d90d82 0x61c3b784870b16 0x2b8c3ba855d109e)))) (q (q (q (w 0x2e2c175870f172e 0x1dc424d82c50bd6 0x6940d781b70372 0x1ce412e85c30b82) (w 0x2b8a24dcb19040a 0x9745c58ba3040e 0x974117822b0582 0x2c6424d82c08ef3)) (q (w 0x2dac04f484f840a 0x2e2c103857b0162 0x2c641028779109e 0x126c5af822f0456) (w 0x2c6424d89bb04ba 0x2a9c4f94205840a 0x1de613488f88937 0x1c22427c10b057d))) (q (q (w 0x133c279487d96ca 0x81444148f9890e 0x13fc1a585b8840b 0x84a1a5c5c10a9e) (w 0x165202ec55f00ba 0x22f42b5455f886a 0x170427f851b0b06 0x7e60fc81ea917b)) (q (w 0x26ee21b8435053d 0x29c629f837f14e1 0x167a5b2c4fb14b9 0x941ea4b6b8a36) (w 0x4dc09a85e696e3 0x3b607685e6826b 0x29962e185c114c9 0x1aae48586ab1239))))) (q (q (q (q (w 0x13b25bec8a11239 0x8c1604b8b9556 0x2e56343891c971b 0x23425cbc45d0239) (w 0x17044c048d18b82 0xddc49449818b86 0x2d5a494c46508d2 0x6c16041d983b2)) (q (w 0xdf42d74b57803a 0x129408e4ba386fe 0x146c1a54ba5892a 0x8f4378434b8b16) (w 0x2e3e5c788ae97bf 0xaf25f2c111057d 0x1b545ba4be78372 0x146c28346d58b8e))) (q (q (w 0xd2439e4be989fe 0x2a9655285ae97d7 0x45c5804bed8b56 0x2b240278bda97df) (w 0xd8404d8885045e 0xf3a5edc61b0372 0x119c23080cf0fde 0x2d665ac85828fdf)) (q (w 0x1c6a5f8ca950689 0x16f42a685770a9e 0x8e4197864710ae 0x1bb40bd87110612) (w 0xf4c38583790116 0x131425c892b079e 0x136438385c30b7e 0x1a426b84d5068a)))) (q (q (q (w 0x2fce38a84e70e12 0x2fd623084b3079d 0x2fcc1a789370fdd 0x1a426b84d5068a) (w 0xc2412585ee8fdf 0x1fba2f7c5c30b7e 0x22e23f7c0691066 0x2dd25f9c30911c2)) (q (w 0x8e438e832f105a 0x1bb43858a410612 0x5ec040808f0e22 0xde422f800902ce) (w 0x170c2df84c506ae 0x136438384e90e12 0x135c49b84d5068a 0x1c5421384b700d2))) (q (q (w 0x2063f7871309ca 0x162c0bd8bf30e21 0x12de03485c30e3a 0x5ec1f185ef0e21) (w 0x250452285190e36 0x1c340bc86ed096e 0x1c1c0408467022e 0x24dc26a834509b2)) (q (w 0x1c2438a806909ae 0x1fbc38984e509d2 0x2ddc3884081898a 0x16bc2c482c502f6) (w 0x45c38684b70b52 0x204230846506f2 0x1c243838345126e 0x136426a84d70e2a))))))) (q (q (q (q (q (q (w 0x1fbc38984e509d2 0x20626285c300d2 0x1c5225bc52f1461 0x28b2385c0ff01de) (w 0x17443ee47ef8ba2 0x740f8822c905b 0x3c43b64a318006 0x1d825bac70f0e72)) (q (w 0x1c2e385870d01e2 0x3bc03681a90ff9 0x1c3c37b87710e72 0x2fde201857c97e7) (w 0xcba5fcc0ff055d 0xa340cd4bfb8476 0x14dc54f4bfd8392 0x300603d87fc97ff))) (q (q (w 0x300e11c806d0f71 0xba602c31f0e71 0x1dfa056c381015a 0x1b1a484c9090f46) (w 0x22456046c7859a 0x24fe0d0893e980f 0x30262e483e30d9d 0x167a605c06d0e7d)) (q (w 0x131c32847eb8fd6 0x201616d8804981b 0x1ba2607c58b0b71 0x162c4d046e9860a) (w 0x132c26386589823 0x305637485b89827 0x30324bfc48312fd 0x4241604c0d8996)))) (q (q (q (w 0x303e2a78c0e982f 0x150a1aec1bb06b9 0x2d8a5b4c51116d2 0x1a942a34bc99792) (w 0x306e049822c9833 0x8ba35ec6bd0b05 0xe545564c1d836e 0x19b6370866c955b)) (q (w 0x21460fc39507a5 0x29de2f58a769843 0x226a611c4a50b59 0x81c4574c2581ce) (w 0x14644564c279042 0x30a626a8a74915b 0x28b2615c24b15bd 0x30b639584cf07c2))) (q (q (w 0xdea617c3f30da1 0x133c5164c3187fe 0x1724034878d07de 0x30ce07d85da8f1b) (w 0x30d6149829110cd 0xe061c383810af9 0x13f261bc01d159d 0x18642f14c39907a)) (q (w 0x30ee29c8b308c33 0x253e3d4894f07a5 0x25ca61ec3ef1459 0x2efc45785af0876) (w 0x142c1b6852c987f 0xec41a2452d8a0e 0x2fda1d8c57b113a 0x3dc6194c4184d6))))) (q (q (q (q (w 0x310e119821e9867 0xec2622c70b0e7d 0xffc2be43b18872 0xcf433d848a988f) (w 0x15f42ae8a388917 0x101c206467b8af6 0x1a7251cc67b081b 0x15245764c49981a)) (q (w 0x6e458082bd16be 0x312e14b858e8a93 0x40c0044c4d8aae 0x7860f089ac989f) (w 0x2d8a4d6c1a50a11 0x1a7c2964c51835e 0xaf262ac5e918a7 0x192a62bc2930532))) (q (q (w 0x9744d14b7d96fa 0x1e2a62cc2eb0a5e 0x13b4277847307c2 0x1784302813898b7) (w 0x31761a487e68c0b 0x1d2a45cc58b1171 0x69410c8c5f845e 0xcc210cc23300c2)) (q (w 0x318e1648c61848a 0x1812632c34911d9 0x2082633c07500f2 0x226a104c2110412) (w 0x1b444d4c6980de 0x13b4239870498d7 0x2dfc53c4c5b98b6 0x29e662d84cf0e66)))) (q (q (q (w 0x1c0a1c3c387005d 0x2ca659486fb07be 0x13b41f784730f3d 0x2aac5324c5b89de) (w 0x19144554aab899e 0xe0c25448ab8faa 0x31b62d685ab0872 0x2ac64708ab10e19)) (q (w 0x2386470890d0e21 0x111438580f50e11 0x3c403d815e921b 0x31c611d86de98df) (w 0x1f72639c1a91099 0x13c5054c759652 0x1ddc03886f89417 0x317662e879c98ef))) (q (q (w 0x1a1e271868712f5 0x1cc24bdc3ab0825 0x132432c4c798612 0x2b4c16044c9899a) (w 0x2b4e573876a899b 0x226c30b80e70999 0x69416282c0899b 0x16ba63dc21f0662)) (q (w 0x1ba46094c7d8a5e 0x32060ed8b6298ff 0x1b1a110c6250441 0x31c2312c5d30476) (w 0x6a45c84c718bae 0x32161a4850a9907 0x241a480c9010b5d 0x106c329490787b2)))))) (q (q (q (q (q (w 0x321e10885788837 0x1e2a644c2010345 0x6a45bc4c5d98ba 0x30b661686fc9917) (w 0x1dd2412c2fb1049 0x2dae3b8877316d6 0x1e0a5efcbdf0e89 0x3944274c2d985a)) (q (w 0x68413740e58216 0x1ec39c4c8d833e 0x2c2c3b94c8f8ed6 0x1e2411e86fa9617) (w 0x1cac3c686fc9923 0x31ac37e478d8f22 0xcec13581929927 0x325e0788ae6992b))) (q (q (w 0x326638984870f15 0x1bb264dc4870ee9 0x32641f08705090e 0x1bda64ec4ed09de) (w 0x326c3874c9f80da 0x328e47e889a9943 0x1ca2652c4cf0e65 0x133c3984ca7899e)) (q (w 0x2d4465384ec9953 0x32b6559857a9957 0x13bc64c83df0f69 0x1bc2657c4eb09da) (w 0x1c7a658c881192e 0x32c40c18881192e 0x60c6514c9787c2 0x220439e8cab01e2)))) (q (q (q (w 0x13c464b8121088a 0x22043ea4c97899e 0x1ffa64bcc970cfe 0x2204372889b0ce6) (w 0x325c1ec873901e2 0x25823ffc8810fba 0x14a23ffc7ff1102 0xa427883711892)) (q (w 0x1eec2ff867f0b3a 0x1b40af860b0c12 0x17fe4408ad28053 0x1f123ffc4750ffd) (w 0x9448c47c58692 0x2832569c2c108d2 0x13ac3c187911692 0xcec13381929893))) (q (q (w 0x99e0ce819f0632 0x27542d584990a7d 0x82c0a94c9785d6 0xcea651c3110676) (w 0x83e13080b9041e 0x64c3fe83111541 0x16942874aa191fa 0x321c19d45a588c2)) (q (w 0x143440a4c8784c6 0x98c258834508ce 0x60c1334cab93fa 0x32c6543846684cf) (w 0x1f4a659c13302a5 0xc3c5c347d380c2 0x32d60d0826f0326 0x14bc54d845d13e5))))) (q (q (q (q (w 0x32d455081a2996f 0x30043b54aa1842a 0xf6409987d09803 0x13b23e8c3b50986) (w 0x1f4426283b30fa6 0x116c51d839300b2 0x2e1c14e89d508d6 0xe4e07381a10ac2)) (q (w 0x18344508a590ee5 0x14643b5807b02be 0x300411983930936 0xc465b80091542) (w 0x13ac3b68be513fe 0xbac10a89a31102 0x39c18b8021034a 0x275422d8ad48727))) (q (q (w 0x32d445185950012 0x247a1d9c02110fe 0xecc0048395010a 0x1db45f28cb706b2) (w 0xc5c4d180210726 0x1ffc09084eb042a 0xf8437b439385d6 0x19fc3b583b389e2)) (q (w 0x21fc47e815f0c12 0x145c64b826b0aea 0x11ac3b6811908ba 0xa5c51789d50b56) (w 0x33415c82810526 0x220410a82eb0726 0x32621c9c0e70ffe 0x17fa306c12115ce)))) (q (q (q (w 0xa44b047d181ce 0x1e4c5a486fd0b16 0x32b2014c12109d6 0x15d42b8833b1422) (w 0xa41ac8a5b10fe 0x1ffc0908881042a 0x1594280802101ce 0x158c1c883ce8ae3)) (q (w 0x15ec19d850d0422 0x15c4201826b1882 0x20d22b8c3930fa2 0x2a1c2308b450976) (w 0x1f443b6835914b6 0x85415e89a30ae2 0xa22b8c3930ffe 0x1c12014c50115ba))) (q (q (w 0x1f460af806d12be 0x1f4e2438c6b0e09 0x220464d86110fa1 0x6405c461181ce) (w 0x15c3ee83d907a2 0x9840048395010a 0x17fc65088810346 0x18443b681110232)) (q (w 0x4842b882c505c2 0x15e1c980e70ffe 0x329c27883df1951 0x15c61c584c284c3) (w 0x19fc3b5860d0765 0x220447e815f0c12 0x50c26143b381ce 0x117c00484770c1b)))))))) (q (q (q (q (q (q (q (w 0x13141ec887f069e 0x1f4c06684ed09e2 0xa464981190fb6 0x159464a826b0766) (w 0x48444084eb042a 0x2e1c15a80e70ffe 0x33414082b918ae 0x2460f85fe8053)) (q (w 0x1db405b80af0232 0x315c5c38029196a 0x15c06682b90502 0x13ac10a80e70726) (w 0x31b2014c7ff0242 0x3546518469169a 0xa0428680d10192 0x32d40c9849b0346))) (q (q (w 0xbac16082bf189a 0xbac5e5849a80af 0x25dc47e884c856b 0x28bc119826b0aea) (w 0x1401282810526 0x694440821514c6 0x28bc05b83b48727 0x1640d082930ac2)) (q (w 0x12d451d82810012 0x11a423380d50976 0x14343b682eb057e 0xe4c6268057037a) (w 0xbac15f82c1056a 0x213202bc4eb042a 0x22041498b870466 0x23f416081a5057e)))) (q (q (q (w 0x143464381a280b3 0x1421381c108d2 0x85402c82810eda 0xa416082bf0ffe) (w 0x20d42ba8a5a80b3 0xece0de8009072a 0xecc0e088d7156d 0xa4c13f8b870eda)) (q (w 0x25d40e043b3842a 0xa043b68005084e 0xafc16082150766 0x11a42868578876b) (w 0x1406a82110382 0xa4c140876d0632 0x16413581830676 0x85415f82c1076a))) (q (q (w 0x23aa02cc7ff0052 0xd644bb84670866 0x2d244af43b592ea 0x2b7457e46118f26) (w 0x15f41e384c28fa3 0x98c3e88919165e 0x12c421c83430346 0x354234846506ee)) (q (w 0xb0c002800701a2 0x14342be47d19466 0xd0c210841308d2 0xed40d182631956) (w 0x27f409084eb042a 0x11ac5448a04876b 0x108423484650a1a 0x220427581a31956))))) (q (q (q (q (w 0xb843e883b50242 0x25ca1dac4eb0242 0x249c13184670866 0x70459781a3004a) (w 0xb8430887d1076a 0x13ac10a8059058a 0x1ffc01480571102 0x104410740598242)) (q (w 0x206425883430346 0x28c23484650032 0xafc140800701aa 0x2204647821e8033) (w 0x20ac13084ec8147 0x60c11980a30c4e 0x32d415f82930676 0x28e275821505c2))) (q (q (w 0x83e276895f1949 0x15c02c8c9b18e9 0x220409087ff0052 0x6464d80a284c3) (w 0x13ac16081a5037a 0x15c02c82151892 0x220409087ff0052 0x83c2438ca48033)) (q (w 0xb140c187db195e 0xa402b88810032 0x98402c81210ffe 0x28e1ac8cb08033) (w 0x15c02c876d0032 0x6609087ff0052 0xafc1608cb51735 0xb144af877484c3)))) (q (q (q (w 0x22042758c9b04c2 0x4843ff802900ae 0x98600c821500b2 0x133c2c587cf0e5d) (w 0x13b437287bb0ee6 0x11ac0c187db0eea 0xb040e0802508ce 0x328410743b5842a)) (q (w 0xed416281830fb6 0x1643b6801904c2 0x484440802900ae 0x2ab441a40198ffe) (w 0x296c5438b451396 0x2c1a014c54306b2 0x15e51988d716e2 0x1afc5198025160d))) (q (q (w 0x986232805988ce 0x15f21dac19f1775 0x22045b181db1512 0x641738269033e) (w 0x1bdc40087728823 0x13ac13387fb1056 0xb9c20881211102 0x1afc23244118032)) (q (w 0x1b444d80e7160e 0x76c5b989f30e0a 0x67c10a8b630366 0x99c23582e7076a) (w 0x104424382e71102 0x6609084eb0032 0x1f3a133cc430675 0x1c143f187030b16)))))) (q (q (q (q (q (w 0x12c617383b48823 0x1bda308c35908cd 0x1dd43b88773167a 0x268c0eb833a8c4f) (w 0x14cc45747d3857a 0x6600c87388a67 0x242c2c4830314dd 0x1a0445088570b6e)) (q (w 0x278437b47db8d0a 0x8c22e895a8fc7 0x258426787248fff 0x2204387817f1033) (w 0x40c4ae484d8032 0x257629789f292b7 0x3924b9c0190e1d 0x27f4232802f0842))) (q (q (w 0x1db24ffc10b143a 0x27fc502c77508e6 0xed44b9818902fe 0x27fe426846b12ba) (w 0x29be646829d145d 0x1e7c6528c3d0e09 0xbc14a81309513 0x23f461242958502)) (q (w 0x228c01789770262 0x16540de850d0882 0x8542758a6f16c6 0x1c3c4f985350b5a) (w 0x27fc426846b17fe 0x1c3c0c488810032 0x35414a49ff8032 0x2874233846506aa)))) (q (q (q (w 0x11cc3b6810b109e 0xed423587750e1e 0xa540c4870e852b 0xa5600c884d13fe) (w 0x1fde11e87f715bd 0x23c2426c58f16c5 0x35458348f18a36 0x119c23282c1004a)) (q (w 0x7024ffc10b109e 0x2e744d14aa1804a 0x1c0c2a788a8955b 0x1f5444d86a900da) (w 0x39c09689f30eea 0x77c0eb87710582 0xc6419d823304d2 0x23ea134c19f033a))) (q (q (w 0x303c3cd4ad58b16 0x2d360bf8972967b 0x4b413783930581 0xa4c4ea85ab170e) (w 0x268c55682970342 0xa54440821504d2 0x2812134cb4d12e6 0x9a440c846b13fe)) (q (w 0x25cc14a8881042a 0x9a64b98189169a 0x1ce2137c3ef1239 0xba4387426984d2) (w 0x2a2a00cc01904d2 0x6243824269847a 0xe4e6548960852b 0x13324b9c54f0dad))))) (q (q (q (q (w 0x162c3f549ff80da 0x6d40ef85108fd7 0x19fc53c8c2c83bf 0xfbc6544a798faa) (w 0x1b044b087dd0822 0x11cc3c644118faa 0x1e362cb84eb0822 0x12a2472c19d11c9)) (q (w 0x295415a843b08ba 0x25742978bbf1536 0x245443183d2856b 0x110c48884c294ab) (w 0xafc2c980c901aa 0x29540a2810d1726 0x25841c483d9098a 0x2d242558a790fba))) (q (q (w 0x12c40b6861b005a 0xb627582b50032 0x99e2f9829304cd 0x3274003868b0502) (w 0xe2603082150142 0x25d41d984270501 0x185a1d9c4450962 0x284003828104ce)) (q (w 0x21040b380610766 0x45c15f82c1034a 0x6430d8215005a 0x59c0738124805b) (w 0x2a4055806102a2 0x27e401583eb1082 0x17a419d869f0466 0xc342fd86030f76)))) (q (q (q (w 0x1a0c16e82d70606 0x260447c8a1b0d16 0x1dd465084cf0b16 0xb438786f70e4a) (w 0x140430d816d056a 0xae2b2801909d6 0x2952016c4cf16fd 0x1f72055c0570226)) (q (w 0x246a092c961005a 0x54608b8ad311ae 0x1db43b580710a49 0x54409286f70ee2) (w 0x16ac23585750156 0xcec14b8b9313aa 0x1d4c4738aad0526 0x54600c821502da))) (q (q (w 0x3274133c4cf164d 0x4963ea867f024a 0xf6451682670fb9 0x2602055c1250156) (w 0x13fc267858b0d7a 0x1c3c3b887250eea 0x2ab45c981510156 0x5b43a988e704ee)) (q (w 0xae0158019042a 0x2ae37783ef0e61 0x54638784750ed9 0x99e38384750e55) (w 0xcea15ac16d0031 0x21343a98c8d0526 0x121c47886ec85af 0x2a243d887b51142))))))) (q (q (q (q (q (q (w 0x16aa16ec4110b8a 0x1dd2186c49b14de 0x15bc28c830d1556 0x8f453286851142) (w 0x1c943b984cf07de 0x1cc21d9c2150dee 0x9a64c286ef04d2 0x143421a85a502a1)) (q (w 0x16b45378b630b2a 0xc3428c826908d6 0xac15a83b3042a 0x1f7426780aa84d3) (w 0xe245db40ab92c2 0xb0423381a506b2 0x2d242678117057e 0x9a4055846b164e))) (q (q (w 0xecc00c84eb0c36 0xb72134c02b056a 0xad41d9826905ae 0x6427582150056) (w 0x9a605181248057 0x5cc00c81770055 0x189c387402b8032 0x1b044838ca4856b)) (q (w 0xb5e3ea89610fba 0x1dd4392858b11f1 0x2d2416b43898e1e 0x5b41c4833909d6) (w 0xb1417482eb0032 0x12405042d78056 0x108449489750986 0x32ac0d143b38686)))) (q (q (q (w 0x1f4442081670766 0x85416b81170c36 0xbac17482e109d6 0xece00c802b05ce) (w 0x2ae2758b490155 0xecc055811704d1 0xbac0b682c50712 0x2ae00c802b05d2)) (q (w 0x249c59187f11685 0x8543e881251096 0x45c17382e109d6 0xb141c480ab05ae) (w 0xba4175801902da 0xe2405582dd0056 0xb1400c84eb02da 0x5dc01582eb05d2))) (q (q (w 0x2440b340198032 0x5600a80ac8057 0x2422055c11717b9 0xa8448640ad842a) (w 0x9a627289d6824b 0x2f2a16bc5d71855 0x175c3fc42dd85ca 0x1046270897e8767)) (q (w 0x3162221c5cb11dd 0x173c45444ab8a76 0x149618d8c6289c3 0x30ea2c9c5cf11e1) (w 0x139463745a58682 0x189e1908c728b9f 0x1f2a312c3210c49 0x175454546bd8ba2))))) (q (q (q (q (w 0x1b1e18d86c68ea7 0x316a3e5c4e915cd 0xbac24d44df89be 0x1fe627489e48937) (w 0xeca425c32317f1 0x174420843b3863a 0x22a619189c68823 0x2c82477c37d1491)) (q (w 0xc942e748f181aa 0x1b1e2e986c68b9f 0x28e2367c5c90d9d 0xc943e5426584ca) (w 0x1f2e1f08268864b 0x251a3e3c3410f8d 0x1c6c3cf87910b16 0x241e10381a291f3))) (q (q (w 0x32023f1c7e30ee5 0x2426597819f05ce 0x243615f8b3715a5 0x5ec48dc0190edd) (w 0x251e0bd876e9253 0x9a24bac5510335 0x53c2dc497f8cbe 0x1d0a0a7c54f13f6)) (q (w 0x11ec376498197d6 0xd243b549c78e0a 0x25fe4bf8ade93af 0x22045ba8c6b0ded) (w 0x5ec0c6818f0e72 0x2d043b649e59236 0x28e621984c29437 0x9a2524c0490985)))) (q (q (q (w 0xf8c4bf4a5587c6 0x1dc43b5851b00e2 0x1db43ba87730dee 0x67c628874a92ff) (w 0x2d6253cc2e713ca 0x153c27f81a5152e 0x1f3a1a5c34b0b16 0x1f3a544c4e10f7e)) (q (w 0xfbc5ca46c38d86 0x1e4c3cf870509be 0x162c54444df8f32 0x1e5c3ca8a8b8a9e) (w 0x1f8c2a78772952f 0x8cc54bca970fc7 0x1f8a555c25b1692 0x1f8e19d825b0466))) (q (q (w 0x146c26783ef1361 0x1e3c39586fd0a9e 0x1f8c239858b0f22 0x1dbc0bf833b04b6) (w 0x1d2c19d8aab0e96 0x5fc38b47e393ca 0x137c2a78ca513c2 0x1e643c9879f0e0a)) (q (w 0xcec119825b0fc6 0xad226fc9e50e96 0xb141c442b5858a 0x19fc10747e385d2) (w 0xad40c187e30faa 0x1dbc1748b49058a 0x1d2c53c8bcf09be 0x11cc3b7420f93ca)))))) (q (q (q (q (q (w 0x137e54b82b58eda 0x1f8e3c7847b0e31 0x1f8c4d8c51b1429 0x2a2a3f1c8f912be) (w 0x1db43b9877108f6 0x26341e748f98e1e 0xe2c36483471142 0x22943e788490ed6)) (q (w 0x153c2c5851b1182 0x1dcc3b88b751682 0x1b043f148498eda 0xcec16288490faa) (w 0x6343ba88f90466 0x1d2a107c20f02f6 0x29e44f2820f179e 0x11cc2a78826841f))) (q (q (w 0x1db43b9876f0e4a 0x30441c987968fc7 0x1f543698b3d1692 0xdbc2cf43938fc6) (w 0x162c2a784d11342 0x1e5c39687af0daa 0x2cf41c981890f1a 0x1f5435486c10da6)) (q (w 0xe4e1818a110fc6 0x209c53282950e2d 0x1b4c36d87d51056 0x1e6465287330b7a) (w 0x1e4c3cf854f1422 0x217a14ac3030726 0x1d2c14a83938372 0x83c19a8a7913ca)))) (q (q (q (w 0x2d042c586c2852b 0x1db43b987710a9e 0x1d2a268c7750606 0x63426886c38a92) (w 0x83c19a8337052a 0x219c3a5420f93ca 0xe243b7429585d2 0x1b6e62e879289a3)) (q (w 0x5b459184d112be 0x1d1a268c1a51692 0x257c3c9871d13da 0x8b403084d1040a) (w 0x22540d182070456 0x219c12e82c505c2 0xa545a487790e96 0xd8214ac9e5041e))) (q (q (w 0x7c2bd85170796 0x8ac11781a3040e 0x219c0dc825d05c2 0x27943bc82950e96) (w 0x2e3c44a4295841e 0x1c7644a821109a3 0xa5419a88e7066e 0x31440d1472d841e)) (q (w 0xe4c396830f0622 0xa5419a89e50e96 0xe061c0802e852b 0x2b8a38ec8e70e39) (w 0x2224103809f003e 0x1cb6115822f16be 0x257a2ddcab30b75 0x15742dd86db1436))))) (q (q (q (q (w 0x1cb40d28ba70372 0x219c5c382c50346 0x63c0c681870ef2 0x5ec102874b04ba) (w 0x1b6e107829513ca 0x1b6c19a83930e39 0xa540c3874b04ba 0x219a107c9e5041e)) (q (w 0x206a14ac25d0e3a 0xcd645784d103b6 0x220438089ff0e85 0x1eb44e782bc8727) (w 0x167236dc6a904ee 0x1eec054859f0246 0x2b7c35a86ad0bf6 0x1a34285412387c6))) (q (q (w 0xf5c1ec8347123a 0x2fa43a1468d87a6 0xd1c4ec46ad8e8a 0x22f436d84e08e3b) (w 0x162c27f851b0a9e 0x138236dc7730ee2 0x1aa43b8872d8a9e 0x19741a647798faa)) (q (w 0x1b6c3bc87728cbb 0x1dc236dc7750466 0x14221a5c7730696 0x69415c80d513ea) (w 0x1de61498b630502 0xee41b4858d14d1 0x242c4f485b9073a 0x142444d80110a9e)))) (q (q (q (w 0x39c08b81a50d5a 0x146c3bc82bf057a 0x1a443ea86d3088a 0x1dcc181834b0dca) (w 0xd2c3ea86d3167a 0x83c19d87750606 0x9c441434b8db6 0x1dc44d887728b1b)) (q (w 0x83c2c687d50d82 0x7aa356c34b058a 0x151c27081c7007e 0x1a8445085070a8a) (w 0x1b0436482890f5a 0x2c6c0fa8b6b11a2 0x162c28d854f09fe 0x71e3b987710346))) (q (q (w 0x8540e3851b0fd5 0xb1417082e70d5a 0x1dd43b887730696 0x1d2c4948882838f) (w 0x121c1f789c083eb 0x1dbc37b858b0a36 0x3142144c7710e1e 0x94419d434b833e)) (q (w 0x20c41b743118622 0x28c0ed802889c3 0x1cf2014ca5b15ba 0x28e5ef86f11812) (w 0x53e2c5814f0ddd 0x23f40518b0b0999 0xa43b7817b031e 0x71c10781f50032)))))))))) (q (q (q (q (w 0x30240a741f58e96 0x1b4c0ae8b0b0ed6 0x185c3ea80a307fa 0x5ec0c7802911fa) (w 0x640fa858d0ede 0x2f3c0e3820f0e96 0x28e3b981c70962 0x28c0a7c1870edd)) (q (w 0x1522051c74b0032 0x2f3c0fac2e704ae 0x28e3ba80a3038e 0x1d2a0e3c4190ae1) (w 0x246c3a544b19252 0x260c4678ad48ae3 0xa4c19d82330726 0x239c4d18aad04ee))) (q (q (w 0x15f21c9c2050e96 0x9822c6c15f16ce 0x146439c858d01ce 0x162c4af859f08d6) (w 0x1fec30787d50d82 0xe4c16283390e96 0x15c40c78187040a 0x1dd4051820f0962)) (q (w 0x2d9c43888fc8727 0x5ec4bb458d80c2 0x11a42868c868d5b 0x161414984190632) (w 0xb0411982770676 0x260c46784cd057e 0x2cc2266c89b01ce 0x146423286c98842)))) (q (w 0xce43ec859f08d6 0x226c07384cd058a 0x63c2c6858b0e72 0x15c410287d50d82) (w 0x28c1c9820f0962 0x1d2c00c814f0e96 0x14f8eea 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,114910240563337),(12,7121267441558950232111),(15,15503319175),(19,118209916428351),(20,1117024664487125199),(21,932332544376094859),(22,7600761199081552584785),(43,69520909405721580576882834),(44,69521204589670950715637910),(46,4868283441238436891917220618305674),(52,1835103),(53,100949106390483070995275783),(63,23575750664013640577925126),(64,121506236194840),(81,9150666030585660571742),(85,968374537145278527),(86,1080969473349263407),(108,968370137823658119),(109,5679292589441038684265956960772106),(114,534855084556336815274632355976),(118,15089576277628300705802),(124,1540278906014392339),(131,128107534688406),(138,299616551934855015680385949713),(145,21270102391356940924473125724779323406),(146,711652309847171095),(154,1841989291971141638),(164,86871888846983),(167,9150454355905012039774),(168,117657945514073),(172,21270102391349383588470439963623866382),(205,222104838832168),(227,120956614500427),(236,7932924208295196156042),(239,127005875380393),(240,127006009647273),(244,1918673076490464280582),(245,1918668573440794230794),(250,1040437629077020841),(252,2250736989464842010634),(258,132504104452159),(260,1121528813870096557),(263,9150548936995348938846),(268,3288653839),(269,91277699689437103546294314),(272,38689094494803009225408526),(304,8486475169635688104086),(306,1121528812594897041),(307,7895909108658951888924),(308,12322888959833724805134),(311,1657386791789264913),(312,1080969475564880016),(313,1612355194636263494),(324,69521499453812515743342686),(330,74962293182684566352421020),(342,93696067932076568163434518),(346,123159664599129),(349,828762947891413043),(363,13577312602188029632529),(366,1121523862846480534),(383,510083890325488161882828259462),(389,14020102020549411512349),(390,616566683673454800746912792720),(392,869295894897729693),(394,12886450332),(395,1121502422369714342),(402,576504186167091222),(405,299616552525281457370682630206),(410,9150670554525783679148),(414,216059672625224),(421,101167352111273),(425,1085481323139809415),(430,127007485976711),(431,127008022773895),(432,1040449175492542598),(439,7708226808319567020413126003294265),(445,1121528813870252208),(448,8892123369431062618246),(451,1049431081818857606),(452,9150287705671201185848),(461,199018182058061),(466,1121520016703463627),(472,1085489020795486384),(473,1441214007528063023),(474,127005942538409),(479,12322848430735546228806),(507,116562259992721),(509,132505044328590),(510,3547423),(518,132505379938449),(520,1585333595798102089),(525,26297199078447575642226694),(529,828762947891486858),(545,1711431637323751453),(567,1824024375511933004),(571,9150670554527931392200),(581,36271058496239748084465688),(584,119311441690777),(589,1121523863517585588),(592,8892344072205378379974),(595,136903761952921),(597,75264524651099022461124785),(599,235301998436383),(603,9187564043223361241256),(612,1837521980522823709),(616,9150670554525783654568),(621,14832697501),(622,136904768422005),(623,594280740356715567644219785264),(624,517290344560671890502310452308502714417192),(625,1585329197751697487),(633,36574286124867380446748728),(657,13208413748962376736809),(658,11806492703664235683857),(659,65289927304997658451706002),(662,891425031574052344718489354278),(665,1085494515601866921),(673,1117024664486740134),(676,1040432681274704047),(683,9187577558973266985127),(687,16443400372),(691,2596448044912654372142095438168120),(711,9187559539074112323751),(713,111225640025575111036100625),(722,1121528813467541680),(728,1121523865061097589),(733,337600155644455320773339685756064943538328),(738,233105055793214),(743,10551929466763308425241),(749,213856219643910),(750,8486466158039661658246),(751,216055242899462),(752,218254266155014),(753,213308745809960),(754,222652312666118),(755,224851335921670),(756,224853617901608),(757,12416393279),(758,4464526445386169548856),(759,34155991754766555199807505),(760,1085481871218172070),(761,3547439),(762,227056936607826),(764,3481873),(765,3547409),(767,62265509457793127219978262),(768,3514649),(769,3547417),(770,126115634181390342),(771,3350811),(772,3383583),(774,990907380299702411),(775,3514655),(776,1040450275608486038),(777,33853797224871843798024232),(778,220455571390504),(779,237503102304318),(780,162181455118376),(781,127005875232903),(782,4722888954308798857278),(783,3285329),(784,3383599),(786,4464621024277013389359),(787,38689426680315922522431502),(788,2596428235151315378489095767769102),(791,3186995),(794,3350835),(795,3383607),(796,5050894460773104542368099266248726),(797,3449143),(798,1040449725315334286),(799,3547447),(800,3350841),(801,136355079839911),(807,3547457),(808,222656742391880),(809,3099395317538511470598),(810,1288077325875011610),(811,64685206127272410331078795),(812,224306009833544),(814,15052930516600733884422),(815,3023183),(818,3481935),(819,3514703),(821,4722762847470307696671),(822,124825870961235611024457800),(824,2810177),(825,3449175),(827,3514711),(829,9187564032779745624237),(830,9150666047630170783806),(835,4169450606599229636687),(836,9150670554527931400392),(838,512568232257422252904391508006),(839,136902151184556),(840,3449191),(841,3481959),(848,3383659),(849,3416427),(850,3481963),(851,1085489020191482032),(853,508957340796944432),(854,557135889458884949778214740112),(855,7084261359569871495198),(856,36573880323514957748928556),(857,38689205292379186219532358),(859,123709890961623),(860,197370122616882),(861,3449203),(862,36574286124868479958515768),(863,1035943925054292115),(865,1040432681274703918),(866,4464508418343209205789),(867,544987236320862256),(868,8892375602351042093232),(869,8486466149785069477952),(871,508958440308588592),(872,1035945575999725773),(874,544987238132858940),(875,4722888959806357078078),(879,4722789856972907184176),(880,3383667),(881,1855553423006335036),(882,230906032537662),(883,132506722107596),(884,224854490456104),(885,35063018219417648874618928),(889,136905372786854),(901,963870386016215063),(907,1117015863091470423),(910,118761684787223),(912,783712101432008750),(918,1657391190909968432),(922,927837191353917486),(932,6715398548333900587023),(934,58032867064539128332206126),(935,963883581632667694),(936,1080981572138434655),(937,34155991763781452579602449),(938,1049465171377447046),(939,1080959577744744497),(976,8264925050529462878257),(977,864786795631353905),(978,100949475365906288218857546),(979,14832836817),(980,113813011112078),(981,91276186993368266130579473),(982,3383655),(984,9150621011629736509529),(985,423374103261872157),(986,9150666047626010296409),(987,932357836364963985),(988,316941062212147251711515475982),(989,3449209),(990,3088705),(991,3088753),(992,299616552525258935523852427281),(993,11806425166163170754577),(994,255042247670909145754028417038),(995,1008923428546789520),(996,299615645461932319830211756057),(997,100949106403997718168084494),(998,12986944725439260139551),(999,13872496542763753201752),(1000,337600155522736100118628841719534342832278),(1001,69520355917831526730317998),(1002,227057741840446),(1003,4685726881389183614605502229962774),(1004,38690090862203211029659704),(1005,874060930489021429904558620764),(1006,4722803383716452892734),(1007,316949223900487379383126261798),(1008,36574286196931022469922886),(1010,8855148803293056737310),(1011,4722830405313009008678),(1012,1697913690944749606),(1014,1117024664487002310),(1015,4464548966684787605566),(1016,977399330801049742),(1017,977397681265098894),(1018,103915594293390),(1019,316946806048807612779791245329),(1020,4722722301327148531729),(1021,235304079048766),(1022,28411527860064937010446350),(1023,119310837670039),(1024,12987016787982040104977),(1025,12214345791),(1026,96718530118121073832067097),(1027,11677474879),(1028,36574175471422335386845231),(1029,911162559004888571988586995760),(1030,8356652372349728772538716756885552),(1031,1013423728900579470),(1032,968374535870169230),(1033,828762948696940713),(1034,132506722082992),(1035,118211527385238),(1036,5755960665082306428990),(1037,96768768704678),(1038,824241204979949703),(1039,10551974489564368805902),(1040,1121528814205984944),(1041,127558852468911),(1042,1121523864994062489),(1044,3121523),(1045,3514721),(1046,4464548966684519170110),(1047,10537361542),(1048,4169455099202062680104),(1049,123709890896079),(1050,1040449725382910154),(1051,3481903),(1052,28714386544804445347258382),(1053,11437814525719537303574),(1054,123709286916303),(1055,117661569892447),(1056,10671579270),(1057,36574286084320138648584248),(1058,614064202171868113228238471190),(1059,3383639),(1061,11437373169657520111647),(1062,9187559539074112348340),(1063,968375087236792473),(1064,792729753295634571),(1065,1040432131183337622),(1066,2892119),(1067,3416445),(1068,1121530462063755417),(1069,932341340804694166),(1070,932341891634380959),(1071,103916198355110),(1072,118761685434515),(1073,932332543839166598),(1074,788217356300238987),(1075,1085473625686343855),(1076,87421577412742),(1077,3383631),(1078,2892111),(1079,29319698108434588064948238),(1081,1508763056686546982),(1082,2744607),(1083,24181431293142290460262417),(1084,16644833409),(1085,106696891032379381192032336),(1086,6752219982737719935000),(1087,62871780463815627174445190),(1088,10603716655),(1089,11678236735),(1090,1040432130981970062),(1091,114363102503054),(1092,8892344067255361183910),(1093,13208413754460270542886),(1094,1117005967889727583),(1095,1117010365936238687),(1096,1035947225669755014),(1097,972895731307430035),(1098,9150670557827942449320),(1099,16443138194),(1100,869295345141883022),(1101,4722789855321559056398),(1102,132505715417264),(1103,72543814295617704243101838),(1104,3481969),(1105,1080987070167130256),(1106,544997684231733322),(1107,1040445877024710791),(1108,11437373169657520209951),(1109,38689094508322055384326161),(1110,132502963200105),(1111,132506721845420),(1112,1085469226834428073),(1113,1711438235265892412),(1114,7084382987553988771984),(1115,14056995480657270898744),(1116,4464526432741718720568),(1117,255044362479333145473217339406),(1119,132506655137993),(1120,2454451367623817491130021256298518),(1121,113812742193233),(1122,132506252378321),(1123,1918659564040838266886),(1124,78620316123152),(1125,13872496542762679066649),(1126,136350046003230),(1127,3416435),(1129,199025228611682),(1130,100615985488010),(1131,8486326528305781686415),(1132,936862532081139847),(1133,203417771982898),(1134,8486466158035635101830),(1135,914328042880680078),(1136,1116998270905163831),(1137,299615645461923308781659619353),(1138,8892199939423237120156),(1139,1085473625417785500),(1140,113813212414094),(1141,132505379938511),(1142,13208332681418425950255),(1143,16711819465),(1144,8597218682273772396691),(1145,113643491664804369251631160),(1146,96218677321870),(1147,134704537428114),(1149,203417436610610),(1150,927828394320977935),(1151,199027510231114),(1152,108208048306936699987705926),(1153,1085491220020134095),(1154,1121515618052587615),(1155,130304208887976),(1156,74961998034791482231546006),(1157,208914793332796),(1158,69521167655635563243274390),(1159,932336942758183047),(1160,116562125742280),(1161,1013429227600077003),(1162,113813077770374),(1163,118207567044679),(1164,8486470663288824971398),(1166,202317723467824),(1167,1040449725315760270),(1168,968390482010407111),(1169,123709890961608),(1170,544757093344446472766021042310),(1171,118211594215559),(1173,936862535503962271),(1174,936862535503896711),(1175,1085485721589465289),(1176,1085491220020134100),(1177,8855301946026721869968),(1178,9150670557827942711496),(1179,123709622509772),(1180,7084297404314104045593),(1181,968389382498336903),(1182,136904298930380),(1183,1116998273120706712),(1184,136904768684244),(1185,15101305032),(1186,121510532145302),(1187,12953313376),(1188,126456722907200),(1189,7626978365443625745080110658600985),(1190,9187577558973267247304),(1191,72543814313632103021019278),(1192,5050914267817201515230301978230923),(1193,932356186829086879),(1194,1085491219147604166),(1195,8486326530506415587462),(1196,963883579619401744),(1197,828762948898070675),(1198,9187564043225643098295),(1199,544987237864423480),(1200,4722803383716721393726),(1201,1121520016703504534),(1202,1441187619047669789),(1203,15906611372),(1204,199019188731978),(1205,38689205292383034577305622),(1206,12618009843415447429145),(1207,132506722214096),(1208,8523206506205483950226),(1209,4722888962555136147518),(1210,1819516379179941928),(1211,62871780463815627778539664),(1212,114363102093451),(1213,8265136755452319170704),(1214,132506654793897),(1215,5030631862445602009796291798106159),(1216,8486430102296889712670),(1217,228707009282110),(1218,4722803383716452745245),(1219,113643749955250747490099225),(1220,316946806196426614562297086022),(1221,38689094494807957900247062),(1223,68008497531913405362946182),(1224,118761685926023),(1225,114363102478471),(1226,1085491219147604103),(1227,8486475169637500305608),(1228,118211594469465),(1229,8486466158589753508040),(1230,75264635363109005894017224),(1231,1121520017039089872),(1232,36574286196931022201487422),(1233,8486331036855090659496),(1234,4722789855321559089174),(1235,13208413754460270772294),(1236,950360688727310483),(1237,136904701575337),(1238,1612380482799722566),(1239,136904701305001),(1240,13872528070709923864632),(1241,1044962121505947848),(1242,1121530463808970968),(1243,936862535235461255),(1244,896338109573386486287568830562),(1245,7859263338288086687922),(1246,1080992019110232231),(1247,84025989410114156860948486),(1249,891425031574052344718489616454),(1250,75264118786712700272099528),(1251,9150269686874108518416),(1252,1693481561586868312),(1253,1040450275608510671),(1254,1121528814205984976),(1256,36574286084320138648330265),(1257,10551893428619366842385),(1258,1121530462130938039),(1259,113256610586695),(1261,1288077325875011598),(1262,792729753094414482),(1263,203426093613138),(1264,34156139337734042256015377),(1265,8486475169637701632200),(1267,38689795678274733222789190),(1268,508963938806399038),(1269,1657395039200673872),(1271,9187564043225508987080),(1272,316946806048744554688426737712),(1273,1121523865061171383),(1275,207997805689110650529914150922),(1276,7627077366491404415415201427030088),(1277,208915330375772),(1278,132506655056073),(1280,132506990485703),(1281,132506990485680),(1282,136353803935833),(1283,972895730301067417),(1284,9150670557827942645841),(1285,130305953980587),(1286,38689795628729638756933694),(1287,15503794342),(1289,7969961814379470250138),(1290,1693423836756508728),(1291,15089792446561721114630),(1292,36271648864101102147436584),(1293,136353804386393),(1294,1040450275608289415),(1295,968390481809039495),(1296,15200693613227263066160),(1297,7637780809464249835658),(1298,74962293182697762102804683),(1299,132506654998729),(1300,972895730300870791),(1301,1121515068699779271),(1302,4722803383716721328190),(1303,1121502422705299632),(1304,792729753228730503),(1305,100616455241874),(1306,12886392895),(1307,1121523315238314134),(1308,990911229328965786),(1309,136903762043084),(1310,136904701501641),(1311,1044962121707339982),(1312,136904768725208),(1313,1121528813870358744),(1314,136905372664009),(1315,824250001340702771),(1316,990907377078362251),(1317,15503769705),(1318,16443482301),(1319,1121523865061089449),(1320,9187559539076260069576),(1321,9187523510828996608153),(1322,100949475365900790123339790),(1323,1121530462130856089),(1324,1657386792259428431),(1325,127558852731087),(1326,8486479672687237652682),(1327,1121515068766748853),(1328,134704336044232),(1329,9187564044322335940742),(1331,936862535503929483),(1333,1842034374364004401),(1334,576949579437753854169768378502),(1335,616568195125877223662843969680),(1336,8855486620551492485288),(1337,132506722107595),(1338,1121528812595175628),(1339,824256599015235647),(1341,132505111461993),(1342,108207753123015370616922210),(1343,66498853124626031253307535),(1344,1085495067505451150),(1345,66498668643670097564745878),(1346,127007486042247),(1347,1117024664487141574),(1348,36574286196933771584536624),(1350,4464508418343209238584),(1351,121509995208902),(1352,15503925449),(1353,8117531279314249793682),(1354,1040453023917793481),(1356,8892375600151817486536),(1357,136905372786886),(1358,1121520016837714127),(1359,1121523865061171369),(1360,1035937327380496551),(1361,38690090776634818378268732),(1362,1121531012960420020),(1363,1121523865128206516),(1364,1121523863249158325),(1366,8486331036855224877224),(1367,972895730904776839),(1368,1116992773347090489),(1369,8892272009660182266008),(1370,1062946274519146513),(1371,968387729405624455),(1372,136351656615990),(1373,1441218405574623285),(1374,14020966698481915248693),(1375,1819489987075645487),(1376,1085463728873414798),(1377,1085463729074946190),(1378,932356186829086859),(1379,8486322025257252274310),(1380,96218408665226),(1381,1085463728604979342),(1382,936862535235526815),(1383,1049465169229701254),(1384,7933036814230610911367),(1387,113811198722191),(1388,4280113056093288677446),(1389,972895730300936330),(1390,127008023109798),(1391,111225898279992691517685777),(1392,1896085819988049976),(1393,9150670557827942441133),(1394,70428415436174596618125454),(1396,8265082710607321956496),(1397,12987084341976450662429),(1398,98416425255046),(1399,8523364149785366216838),(1400,8486322023058027659398),(1401,8486322025256245641350),(1402,968391031765778567),(1403,8486470661088258187398),(1404,18438037404183536125165574),(1405,616566683599771424287880765639),(1406,8117513261617339646090),(1407,824254948606820487),(1408,1040432681274695830),(1409,12215238719),(1410,1657386792527921232),(1411,8486326528305781686406),(1412,203417436610642),(1413,131951059410991),(1414,6442975256),(1415,106114953126063),(1416,7637780809464317075622),(1417,12214329375),(1418,106115087147071),(1419,537330963897042314827213799568),(1420,12215107647),(1422,12886196287),(1423,1103505617925578959),(1426,824250001677009043),(1428,1080977169931051089),(1429,12886327359),(1430,824254949143756935),(1431,9150634525731381903510),(1432,1085495068646342832),(1433,972895727079473286),(1434,1013423729169260689),(1436,70124486651089690659840030),(1437,1040449725315334291),(1439,7933045822529712865423),(1440,136349643120727),(1442,1117024664621293736),(1443,121510532145350),(1444,1117015867252736089),(1445,16443400371),(1447,1080981022584717456),(1448,7896134288640320413774),(1449,1103483076057931942),(1450,9187451444437322227862),(1451,101167351849095),(1453,1013425378637856907),(1454,8597218685024632193230),(1455,96768768655499),(1456,12081062039),(1457,101167352152230),(1458,8486515703133926711498),(1459,8892344068353730928655),(1460,9150666051475844939918),(1462,136905372336297),(1463,1121514518809747640),(1466,117658348617751),(1467,4280058992004623171613),(1468,196819561537574),(1469,128106460790951),(1470,176479200215088),(1472,15906201738),(1473,15906463915),(1474,130303940485286),(1476,70428415458710739180142726),(1477,316949224232501754412145508415),(1478,896317493198766215),(1480,13208337187767973437478),(1481,828762948898119827),(1482,194071386259504),(1483,65591568229887283272237190),(1484,824254950284714139),(1487,69520208325863988520140968),(1488,6789226074625692450975),(1489,136903225057464),(1490,75263934283211826116313222),(1492,229255758446652),(1493,75264635363083714307678375),(1494,69521130766643865874161798),(1495,75264635363083714307678358),(1496,792729752087707787),(1497,279805582297415733729370300438),(1498,6789226072426199376019),(1500,936862535235526801),(1502,196823789404263),(1503,1121530463808970936),(1504,6789226074074862731402),(1505,8265069165717538734161),(1506,932341339932188806),(1507,936862533691826311),(1508,101167352037523),(1510,788221204389511303),(1511,9150666051476381884584),(1512,824250001945411719),(1513,616566683636556808449707835536),(1514,824246153319178382),(1515,60148782329208219292532758),(1516,594278926709731764407953981584),(1517,8892371092701952991391),(1519,8855148803289835233310),(1520,62266173752288553118916752),(1521,1085473625417834557),(1522,968375087236792467),(1523,1040432681274720431),(1524,1612355194636263462),(1526,136904768422068),(1527,8523364137141049614495),(1528,8523391174133654610124),(1529,569500176249608472740780965935),(1530,8154433776310594166982),(1531,1085495067438088337),(1533,96718788444595699803717679),(1534,1819518574713471015),(1537,316941062212147251161759662097),(1538,10603733055),(1539,1085463728873529489),(1541,7895918079570966880271),(1542,222657614946376),(1544,4464621029226762141758),(1545,224306882388040),(1546,123626685157616383599058984),(1547,828762947891437703),(1548,233653469462570),(1549,932341891634380939),(1550,824255500577259655),(1551,114363101986955),(1552,114363102011531),(1553,1121530462734844057),(1555,9187564043776405405867),(1556,9187564039927443873996),(1559,1035951623716331725),(1560,9187564043226247192752),(1561,1751930493697449994),(1562,1085473625216540847),(1563,1049465169229701263),(1564,1013430876934668495),(1567,9187564043776405471408),(1568,1085495067438227601),(1570,7896026205551489368087),(1571,1085495068646301872),(1573,75264672256597150561362087),(1574,9187559539074112315559),(1575,824242854582894726),(1577,1010267275345448851108805279782),(1578,7261399777570449922909246547361830),(1579,103916131229862),(1583,96768164479022),(1584,96718788228421268019683345),(1586,108202661326189092844003375),(1587,2914725190629532516367),(1588,38689094571372448489586705),(1592,4169387534761620635695),(1595,7600923328665922953231),(1596,1080949679992610877),(1597,53175245572228331539964294621739474958),(1598,1121528813870317752),(1599,3579087224651779645480),(1601,108202698242195238399959087),(1602,13208332681419566997542),(1603,1085495066498629805),(1604,98967926169768),(1605,1612345848115945519),(1606,1080963428250927248),(1607,113260301246479),(1608,8855364976073895190575),(1612,9150512885652569923662),(1615,79167991570447),(1616,136349643186265),(1618,1116978477548707933),(1619,927827291655610446),(1620,1080949679992873053),(1622,72846488427326089177825432),(1625,8117414155483744403483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135426b88bf0689 0x67c17388e48727 0x8b40258b808963 0x205c209885b0136) (w 0x5dc484857d102a 0x133612e811702f6 0x64c48480b10af9 0x81c17482b7045a)) (q (w 0x133419a8295170a 0x53c12e84b1112a 0x24622b8c0a3041e 0xadc2dd89090d92) (w 0xa545c2855d036e 0x12c444a84cd066a 0x53c2b8818d04ba 0x2cfa266c20f0146))) (q (q (w 0x205c1a284130842 0x8b415b89090afa 0xc44103855d170a 0x15c612e833515c6) (w 0x15c22c6c2e70695 0x83c26681870306 0x1f42266c0a3029e 0x7c04f811702f6)) (q (w 0x241c2bd80b115ba 0x7d42a482e105d2 0x6e4115822f16be 0x28c0a7825d099a) (w 0x204c4d140a3841e 0x7d615a8774829f 0x2e2a107c1a51591 0x30443b842b5899e)))) (q (q (q (w 0x6bc5af42e98ee6 0x1ed436089b0899b 0x15c64af87d50f62 0x20222ddc11110c1) (w 0x1540ca46c985b6 0x30443bf40558172 0x304438c46db8efa 0x1b6e36d82db0e36)) (q (w 0x1ce415a816b0e49 0x13ac36d8570856b 0x1ed42a7836e8db7 0x1b4c2cd859908fa) (w 0x1f542b886db0d52 0xad4144436f89d6 0x1da43b98ca1063e 0x28c1b784eb0146))) (q (q (w 0x1ba455f86de8513 0xad64b08c13181a 0x1e3c28d854f0655 0x29ac60989fa86df) (w 0x9dc42782c50662 0x42c23284190b0a 0x11ac55d858b06de 0x1b4c322848308e6)) (q (w 0xdbe4c188cf0faa 0xba215ac5210569 0x291a2b8c0a31656 0x162c2c2859f034a) (w 0x16163be851b1116 0x11cc3b6810b04c1 0x986144857108d6 0x137c420846b1425))))) (q (q (q (q (w 0x5c437b824b0f82 0x1dc418f858b0e72 0x137e27587690ee6 0x28c144826105d2) (w 0xb0c06a8a3285d3 0x1a441b785848ae3 0x260c37286c1119e 0x119c1a384190faa)) (q (w 0x1db4085846b08ca 0xa2426f80a308e6 0xdbe13080a305d2 0x6941b787e70f35) (w 0x119423383470ae2 0x11ac239876d0216 0x28c13084df05d2 0x2240cc42618512))) (q (q (w 0x11cc232876c8513 0x269443e42e988d6 0x23c408436f81ce 0x1616086885a89bf) (w 0x22aa130c2610ee9 0xfd402f4599863a 0x1b6e0278a6680bf 0xad239ec0831581)) (q (w 0x257c55d859d05b2 0x191437287bb0b16 0xb6463042b58faa 0x133612c84cc8ef3) (w 0x24d2279c32909e5 0xad43c7478d874e 0x16cc3ec42b588a2 0x19144b082db100a)))) (q (q (q (w 0x16ce085870f0faa 0x162c3d7cb090ee1 0x1ed637286bb0f63 0x2c1c07385b30569) (w 0x1d2c26184190d7e 0x258426287fb0cee 0xad44e48a72856b 0x9843b487dd07b2)) (q (w 0x28c59587d50d82 0x16ce0858ca0856b 0x11cc3b685bb160e 0x2a8a15ac2b508d6) (w 0x275a279c58b09e6 0x14643aa8505159a 0x130c0558a730eda 0x16042c1841904ee))) (q (q (w 0x1b041ec87ad0dc2 0x1c3c16d85a10d7a 0x1314267872502d2 0x1ce42c584f309fe) (w 0x13ce3b4831f0ee2 0x15dc609854d1829 0x167416c851906e2 0xf64369858b12be)) (q (w 0x1f744b087d50d82 0x1af606a89a88b03 0xad427985810ed1 0xba2279c0a304c2) (w 0x1db43d884190b66 0x13fc3b8458188e6 0x1b9435d85808b67 0x16ec00484df180a)))))) (q (q (q (q (q (w 0x13cc239876d08d6 0xad605182b50ed2 0xe5a279c6bf160d 0x1dda2c0c86510b6) (w 0x23ac1e746cb8d96 0x1c9e26787268f63 0x51c0a18b1d1031 0x1f464348b1c8f83)) (q (w 0x1f4400481411031 0x10643da41418f82 0x121c099836f05d2 0x51c0518b1d08e6) (w 0x11cc3b685bb0012 0xad4051814108d6 0x13402285dc8283 0xad620e841a809b))) (q (q (w 0x28ca1b7c4031841 0x106e0028003179a 0x1ed603484951439 0xf5a20dc1b70835) (w 0xc5402e47c18982 0x28cc01287c080bb 0x44c04b87c1800a 0x1ce4273876c8fa3)) (q (w 0x1daa3e8c7d10fb3 0x1f443f1c76d09ca 0x1fae0028a328fa3 0x1254402c4bf08c9) (w 0x1f4603487d10232 0x14089881d02cd 0xe4449e47d18fa2 0x1f463e887d89013)))) (q (q (q (w 0xd1426b893114a1 0x1194233842106ae 0x1f4408c84950f6a 0x238c387435780d2) (w 0x1ed63ba87730ee2 0x1f8c04b87c102cd 0x2b623e0c7d90226 0x2a22223c4470892)) (q (w 0x235c1e844498a9e 0x24dc03447d18722 0x204c1f987d09027 0xd6c2338069000a) (w 0x2b223e8c7c10232 0xc3e881b70132 0x119c2108a1e8fa3 0x204e03489371322))) (q (q (w 0x205e3a286c90e11 0x162c2a7823b1511 0x205e40b84e90f12 0x20663a184e90f0d) (w 0x1a424b846b102d 0x162c6488448902f 0x63c39c84e90f12 0x1a423588170ed2)) (q (w 0x112402c89908893 0x20641ab888d0232 0x143e88b2d0e6a 0x23ea02cc7c10232) (w 0x13a43c44449919a 0x1459647d18e8a 0x204240ec119102f 0x235c25fc927097e))))) (q (q (q (q (w 0x209e08c80051466 0x16602c87c1103a 0x46449d84bb1329 0x1c4a424c0690f82) (w 0x1daa384c70909d2 0x188c467844909d2 0x23f415f821f04ee 0x1a42e1818f0672)) (q (w 0x2b8432444498466 0x11243b482db0662 0x6cc59788150466 0x170c2df8a33034a) (w 0x11ac40c888d000a 0x24c424b870906ae 0x46440984d70686 0x212439a87c100d2))) (q (q (w 0xc24392405980b2 0x11262e18a8d06af 0x162311c7211519 0x1663e0841b104e) (w 0x1641afc1bd06bd 0x19c422940598f82 0x16fc16d847b0662 0x51c01546718b86)) (q (w 0x117441e83ce8057 0x68a390c069091a 0x54a39acb0f10a2 0x1f0c37b40e381c6) (w 0x1e3c273874282a7 0x1e4427387448f83 0x1b0422685f48f23 0x233422387cf0fc2)))) (q (q (q (w 0x223c273851b09fe 0x113602c8008888f 0x16741a384191331 0x1b843dd89a71612) (w 0x16fc36986d90f5a 0x139e4fd851b09fe 0x29422fac4191611 0x162c27347cf93c6)) (q (w 0x16dc4148b0889cf 0x17d423045b78b7e 0x1e44223876c8beb 0x6943ef44478f82) (w 0x34415f82c3058a 0x116426180450012 0xf4c39083cf068e 0x1a42df89370722))) (q (q (w 0x20f428d846b00b2 0x248c3ba8069091a 0x16823c8c0690926 0xb0c16281a50fd2) (w 0x11400480d1057e 0x1c841a3845914fe 0x24dc1c883d3079e 0x11ac02c80690b7e)) (q (w 0x162c27f8923107a 0x124c24687910f3e 0x1e46223877100d2 0x279a3e0c22d0e95) (w 0x1dcc28d85bf0a9e 0x111c2108461068e 0x1e4403484fd07b2 0x1e4403484fd107a))))))) (q (q (q (q (q (q (w 0x12d449084608fbf 0x1fa603484d709aa 0x1e443f487df0ee9 0x1daa3c8c771088e) (w 0x11ac3f088a50776 0x17d21ddc58b09fe 0x262435483470dc2 0xeec27e83d90ad2)) (q (w 0x162c273854f098a 0x1f44446851b09fe 0x16fc22387911032 0xbac49243bb80d2) (w 0x1184426810b078e 0x2674210859108ca 0x267c20083f9107a 0x16403487d9092a))) (q (q (w 0x2e244a044478776 0x17d6034883d127a 0x17d424a8afb08c1 0x135c26a84b50972) (w 0xeec02c8069088e 0x17d625a8b5c888f 0xd04477894109fa 0x111c41f89050f9e)) (q (w 0x1c4a1ddc0690776 0x13943c3844791c6 0x1f7e27287128f23 0x1ed23f4c4e50f15) (w 0x5e43b4876d0eae 0x5142c2817b02ea 0x23723dac3bb00d2 0x1ed400488138122)))) (q (q (q (w 0x29fa3dac3bb00b2 0x2435f85bb09ee 0x2104015885b02ce 0x16403487b5022e) (w 0x92c3c847b58776 0x5ec08287690eda 0x1db23c8c06902ce 0x1e2a3c8c7910fd2)) (q (w 0x111e2728787088e 0x1c5428d858b0245 0x111c3c787930f06 0x1843b489590496) (w 0x59c0bd817502f2 0x1a42df810d028a 0x48e3da87510776 0x5e44ac87910ea1))) (q (q (w 0x2403483bb028e 0x111e3da80590246 0x23c3a7823d12fd 0x240bc8959088e) (w 0x1a42df87510246 0x48e3da83bb00b2 0x109c00484df160d 0x111e08b88411232)) (q (w 0xeec02c87b50246 0x164409844c8247 0x1740d1444d8776 0x9fc42682ef185e) (w 0x5bc0bc81f304e2 0x5142c2895702f6 0x1642268007021a 0x17603481230776))))) (q (q (q (q (w 0x45c24a802b1665 0xeec02c806900ba 0x7ce3f1805d8246 0x119c2108a2b06c5) (w 0x7cc08b84951232 0x164034812300ba 0x28945b2405d8776 0x1a41ff86d1127a)) (q (w 0x1b4437387550942 0x17403483ff00b2 0xb0c11283348247 0x11400480d112ae) (w 0x24d422c855d14fe 0x135c4aa83d30e42 0x1254249868908ee 0x17403483ff00b2))) (q (q (w 0x24bc1a241f38246 0x240c26b84d50972 0x48c02e806903e6 0x39617880e480bb) (w 0x297423b838314e5 0x7ce18488428247 0x1c4c394858b13a1 0x1da43b684e50f16)) (q (w 0x170c0ba816f02f6 0x1fa2138c83f00d2 0x9c6138876d08f6 0x1f7a19ac4fb00d1) (w 0x20fc0ba876d04e2 0x1743f1427180d2 0xeee112805086c7 0x11363b584e90e71)))) (q (q (q (w 0x2d744b7447780ba 0x111c23b447b896a 0x17602e836300b2 0x10a4256812f0d79) (w 0x25e426143638866 0x7845e74447872a 0x1c214844688ef 0x2a0a250c823013a)) (q (w 0x111c004810d028a 0x2a1c1b1c35106c6 0x161610f874a896b 0x69419886450c42) (w 0x10a435e8571058a 0x1840b281630986 0x202449583d30eae 0x1da40bc85c30b7e))) (q (q (w 0x13f40bd84b5093e 0x1743ec805900d2 0x1c3c16d8838896b 0x1840d287750dee) (w 0xd8c1ea85170e96 0x2f6c0bc890300b2 0x5ec3b4817500ba 0xd8e03487d9096a)) (q (w 0x14bc2be820d04d9 0x5ec4be8363139a 0x1a425a817917b6 0x1721b1c05d0fb2) (w 0x1a426a84d717e2 0x2b721b1c7e306c6 0x124489835915b6 0x1a441a835907aa)))))) (q (q (q (q (q (w 0x113425ac36300ba 0x1a261aa8b468c43 0x124050847717dd 0x13f454384590986) (w 0x2104408806902f2 0x17425a83630c42 0x13dc4a2447780b2 0x1a4310811708ee)) (q (w 0x14d4520447786c6 0x267c26b84d5068a 0x1740348477092a 0x2594377447786c6) (w 0x188c36688390c9e 0x1c562e185bf0b46 0x1dd438a82db0e1d 0x11640d2850f0a32))) (q (q (w 0x1c5ad808f1466 0x5bc0bc899f022e 0x13f449b846b02ea 0x1a402e817b0ed2) (w 0x164420881100c2 0xa4458b471586c6 0x2840dc8bef0586 0x2104408897d0e2a)) (q (w 0x5e427e816f02f6 0xd8c08b84b500b2 0xe4c23b806900ba 0x188402e847700d2) (w 0x1a41ff844c8143 0x108441e42c38142 0xa424a89cb06c7 0x17416180a100d2)))) (q (q (q (w 0x1a2161c7d9089a 0x24c403444779066 0x170c2f98584896b 0x188435a891c8c43) (w 0x69425a87730eae 0x2421084df1466 0x13e43b485bb08ca 0x5ec03080b109f6)) (q (w 0x16403488411022 0xb0c08b80a107b2 0xcd619a80a0896b 0x13943a885ef0e51) (w 0x1da43b685190a5e 0x5ec47789b312b2 0x1a4138816f02f2 0xb0c05083d900ba))) (q (q (w 0x19c438745ef896a 0x7841da46218eea 0xffc3ab862083c3 0xed605080690802) (w 0x146416289f10ee5 0x1d5c1da85a90b5a 0xffc1ec85c30b7e 0x17bc03480a10802)) (q (w 0x25445e743b58832 0xd1c47b83b50372 0xe5407383d70986 0xffc048802b028e) (w 0x1da40ba80a10802 0x1a419a817b0eda 0xb0c2f781e1096a 0x16602c800900ba))))) (q (q (q (q (w 0xf2426184251079 0x164086814502ce 0x17bc16180a100d2 0x16603480a109f2) (w 0x16439b84e90ebd 0x1c0658afc80bb 0x14640d285128143 0x16fc45b85b88587)) (q (w 0x6343b443358b86 0x1a416882cd0e12 0xa5404e43b580ba 0xb144708187031e) (w 0x162c0778158852b 0x1ce43ba870f052a 0x1a42e185bf0eb6 0x130c099806100b2))) (q (q (w 0xf4c0348995088e 0x20d41e78459089a 0x1254235844d1226 0x1f820acc069092e) (w 0x13fc2c583cf068e 0x1dc43ba87731226 0x1254226802908d6 0x5663ec806902b2)) (q (w 0x1a4246883d00d1 0x56622681590fb2 0x1a3214ac0cb0985 0x1dc43b981a909fe) (w 0x1d2c0c680ad0eb6 0x130c0658af30a4e 0x119423083cb078e 0x20f421089911396)))) (q (q (q (w 0x13f4200890300b2 0x1f640348159089a 0x4960928c4482b3 0x14d42a785b71031) (w 0x16bc3e884190b12 0x22345228b6f0b5a 0xb140ac84c5076a 0xabc161859e876b)) (q (w 0x1b7436c863f0f76 0x1f4423389fb01ce 0x170c2df88bf06aa 0x1740ac84c500d2) (w 0x2d74373405d8b16 0x1a40ac84d7126e 0x1b0453d859e8587 0xb0c20c8b090dc2))) (q (q (w 0x13142df84e70fa2 0x564034858b09ae 0x13541a2805d1032 0x1a40ac84d7126e) (w 0xb0e29a85f480bb 0xed402e888d1282 0x135c49b84d5068a 0x2fd202ec15900d2)) (q (w 0x5621dac345069e 0xed2212c0690d6e 0x17421284d509ae 0x2d1a02ec06902b2) (w 0x135c1a2837509ea 0x174034815909aa 0x12e4538405d8fb2 0x12cc1e841598a7a)))))))) (q (q (q (q (q (q (q (w 0x17442084c2876b 0x111e02c875a884b 0x1da40b784490ee9 0x1126034805d02f6) (w 0x1122226c6230eb1 0x125c235844711c2 0x1126034805d02f6 0x2ae418489391085)) (q (w 0x170c3b387230e1a 0x5ec3b4816f00b2 0x1bba25ac06900ba 0x1dc445d858b03e6) (w 0x1da40bc816f0b86 0x7ce034805d02f6 0x7cc3ce88bb0e09 0x1740bd876902f2))) (q (q (w 0x210a0f9c44d00d2 0x5bc2e1858b18f2 0x1a402e817b0ed2 0x23cc3de8152889b) (w 0x5ec3b48179089a 0x1a2273c06900ba 0x1b12274c05d02f6 0xf8c5be44f58b86)) (q (w 0x1ca4377824b0f86 0x13f403444f98e62 0x162c19a44498892 0x1a44a18448866b) (w 0x144e12588e28893 0x259229ec44904e1 0x1a42e181751562 0x1bba2dbc05d00b2)))) (q (q (q (w 0x17be2e1858b16ee 0x1a4310c94309f9 0x1b3432785b68c47 0x16fc53985190b46) (w 0x1da4558862308d6 0x1a402e817502f6 0xabc55c467180b2 0x168c28c8511034a)) (q (w 0x39c31b87bb0b42 0x54c0b386450c92 0x19c43f6844d079a 0x170c2df84c10e4a) (w 0x1da4558817902de 0x229c212805902f6 0x5d422484ad0866 0x1a402e853d1286))) (q (q (w 0x1dc20a9c62308d6 0x11ac0a9812309ce 0x1da455886230892 0x16402e817502f6) (w 0x48e3ba80690a7a 0x54e03484930d11 0x22ca1e6c24b0d55 0x2284396842598f2)) (q (w 0xcc4323864b10ae 0x1aaa224c5c30b7e 0x11243c583e30612 0x5e40b784f90496) (w 0x1a402e81751562 0x17bc382444980b2 0x11ec3b887730892 0x1da4558817902de))))) (q (q (q (q (w 0x5d4262805909d2 0x124c27e815300ba 0x54e138812300d2 0x9c639584e50e51) (w 0x1d44224cba90c8d 0x118c25984fc889b 0x1741e783d502ca 0x54c1a780690926)) (q (w 0x144c39744638246 0x5bc1848c790e56 0x1a402e817b0ed2 0x5e40b783090dde) (w 0x1a402e817b0ed2 0x124e184890a88f7 0x12ce0a98a950245 0x48c4b78379151d))) (q (q (w 0x11ec45c44e782a6 0x5ec3b48ab10b86 0x164034805d02ea 0xc2422485b688f7) (w 0x139c23d87330f3e 0x118c26280810966 0x5ec3b4817502de 0x12d2224c06900ba)) (q (w 0x59454881c503e6 0x2b343f98061012e 0x112427e846b06ee 0x54c09183410b86) (w 0x5ec3b48ab102de 0x164034805d02ea 0x1d84272875e8247 0xd6c514415380b2)))) (q (q (q (w 0x2904161894283e7 0xcb2161c06909ee 0xc241658a45089a 0xb0c13881531286) (w 0x1da40b785c30b7e 0x5ec04084f7098a 0x48c034805d02ea 0x54e2978a3e8103)) (q (w 0x48c040899f0fc5 0x14d40ac408180d2 0x29d427b8a411286 0x20403484d709aa) (w 0x75c5b641598246 0x9c625b852f0a22 0x211c22980f50e1d 0xd06165870e8587))) (q (q (w 0x1d5c16186450662 0x111c261841904e2 0xf4c3b6834702c6 0x2024495899b079e) (w 0x5d402c85c30b7e 0x1740bd876902f2 0x128c235899f0102 0x1a4091815909fa)) (q (w 0x48e2e18b768103 0x56602e817500d1 0x14bc2c882fd0b5d 0x1c1a161c9b51356) (w 0x1f0c19782cb0612 0x16fc48e86b50c9e 0x92c04083d90b86 0x146450a877486ef)))))) (q (q (q (q (q (w 0x19240d287bb0a22 0x16fc18485b7108a 0x16402e81751562 0x1740b7872500d2) (w 0x1194073844700d2 0x20427d88c50842 0x3cc50b444980d2 0x75442280a901d6)) (q (w 0x1a7429481cb048a 0x167c26986510cb2 0x162c21284890902 0x215c3dd85f909ea) (w 0x16dc32386490c96 0x1e7c3988c790e36 0x16fc22487890eca 0x5d4558816f07b2))) (q (q (w 0x204280805900ba 0x1740bc86f700d2 0x278c46240a980d2 0x1a427d80eb8812) (w 0x134c33640f38102 0x122424081230c8a 0x13d42c585b709fe 0x1e7c398871b0f36)) (q (w 0x5bc22280a901e6 0x1a402e81751562 0x13a43b440a980b2 0xcd2054c0a901e7) (w 0x5bc27c83090a9e 0x1594034805d02f2 0x48c1bb87048247 0x5bc02c8ab10eb6)))) (q (q (q (w 0x1a402e817902ea 0x202054c0f30152 0x58426140f388ee 0x10842328461078e) (w 0xfcc02e8345126e 0x3cc040806907f2 0x250a054c0a901e7 0x48e034808111de)) (q (w 0xe9420a82c30689 0x271423281610986 0x564079808100b2 0x1254091817909d2) (w 0x1dca079c06900ba 0x23bc0798421118a 0x2a603480a90102 0x111c079c3770ded))) (q (q (w 0x5bc274876902b2 0x2a4034805d02f2 0x48e18483cc8153 0x3ca054c0a90fc5) (w 0x1d6c034805d02de 0x10041ff877300b2 0x16604080690152 0x17402c817b0ed1)) (q (w 0x174034817500d2 0x17604b816680b3 0x1d72034c0590fa9 0x82c13a408191c2) (w 0x1640d482208153 0x5661d586a681e7 0x213a0e5c53b149d 0x153c3cb41d585e2))))) (q (q (q (q (w 0x91618e8bfa8443 0xcd638081a90de9 0x9321bbc19d0a65 0x6a43b2424d8c5a) (w 0x10f44a643a58f36 0xf3603786f68757 0x56a144c28902cd 0x1640af415b80b2)) (q (w 0x102602c844e82bf 0x13b220ac05909e1 0x1640ae442580b2 0x111e02c880082bb) (w 0x1152224c05909dd 0x16422b444d80b2 0x114602c8450889f 0xf02229c0591019))) (q (q (w 0x1641e143c180b2 0xf1602c83c48787 0x1ff222ac0591135 0x1643dc445780b2) (w 0x11de02c87b288c7 0x257a23dc05912c1 0x1643e4448180b2 0x12ce02c898a8947)) (q (w 0x185a195c0590655 0x16437244b580b2 0x134e02c8982896f 0x171226bc0590ff5) (w 0x1644d244e580b2 0x1ae02c806a89cf 0x27821dfc059077d 0x1643ee44e980b2)))) (q (q (q (w 0x13be02c89e889db 0x1872278c0590fcd 0x16451644f580b2 0x144e02c89a089f3) (w 0x2fca299c0590dad 0x16436a453580b2 0x16de02c87528a7b 0x20b22dfc0590d8d)) (q (w 0x1643f745c380b2 0x17be02c86ce8b8b 0x189a30bc0590dbd 0x164601461d80b2) (w 0x189e02c8c688c47 0x31c2312c0590c49 0x16400c462d80b2 0x18de02c89728033))) (q (q (w 0x2baa323c0590fed 0x1642ff464980b2 0x192e02c89848bff 0x2a8a051c0590145) (w 0x1640a0466d80b2 0x166602c85988283 0x2832130c05904c1 0x1642b3467180b2)) (q (w 0x2efc2978aa480b3 0x1a2629d8a9e8acf 0x1a2217ac2f514bd 0x67c29d82f9154e) (w 0x1a3633b844c8d13 0x49638581250e6d 0x12541ff880914b9 0x13ec108857a8d4f))))))) (q (q (q (q (q (q (w 0x1d6a355c263145e 0x945c645358a6a 0x1b16131867a8d6f 0x317a363c419089d) (w 0x14240308b67034a 0xf64332869304d2 0x2e7c4d146cf8692 0xd2433a844e8dab)) (q (w 0x740e146cf8d9e 0x14d60bd85348daf 0x14d2310ca450c41 0x14d61358233031a) (w 0x3192310c6a70c41 0x1a440af873709fe 0x9a4334866307fa 0x1db4092876b0ee2))) (q (q (w 0xf6447e89e30b82 0x240c27e817b031e 0x1cda36ec9431262 0xff4349815f1906) (w 0xd2422686790cea 0x4943b587710b82 0x63c28c817b11fa 0x1254353876d1662)) (q (w 0x169436e846b093e 0x1d2c0c682710a6a 0x1ce43e2870e8a6b 0x1dc43b585c10eda) (w 0x28bc135817b11fa 0x1a2423581530daa 0x14d4175874b031a 0x268c14b8aac8dbb)))) (q (q (q (w 0x1b7e175895d13aa 0xf4c135817b0941 0x14bc2888393037a 0xffc35388091862) (w 0x1b7c24f84950dba 0x240a1c9c6890a6a 0x169461886a71286 0x27c0228a488943)) (q (w 0x2d8c3fa8435036e 0x14d61758a2f13aa 0x70c5af809f045d 0x1dac36787708dbb) (w 0x146421081250eda 0x130c20c84350b52 0x1b740018149072e 0xd0c17a81a30a6a))) (q (q (w 0x13f40bd8187031e 0x63434489431262 0xe4c12e84a10b4a 0xe9c478829485eb) (w 0x15ec15f8563023a 0x13ec0bd84f70526 0x217c0d188af1462 0x1a241758a2f0d56)) (q (w 0xa5624a825d031a 0xe9e12e84fb0be1 0x70c51888c50d89 0xbd424f8295074e) (w 0x70e1c9825d0d12 0x11940bd80a10a4d 0x250c598893d0842 0x14440dc88151366))))) (q (q (q (q (w 0x169425081c30a5e 0x2860c6839304ba 0x70e1158c370459 0x57a14acc0b0df9) (w 0xe4441a42f580de 0xe9e38e83c28727 0x26d463e829b0abd 0x11fc242865889ef)) (q (w 0xbf614d82fc88ff 0x149e16282330d85 0x14d6119823d0d85 0xcbc12285270659) (w 0x8061008bd2848b 0x16b2293c0e705e9 0xb02355c2e516a6 0x1ad40d283fd0a4e))) (q (q (w 0x149e03d8adf0c52 0x6e45af82011109 0x18a604283d48403 0x224a361c27f17c9) (w 0xe842b646c58222 0xf9433f86a90892 0xf9608c8aae8743 0x16bc2d6853914c1)) (q (w 0x1b7603d83c28d9f 0x16ba059c0b304e9 0x41c29f46df88ba 0x1b860ee834a820f) (w 0x1b961728b53177d 0x1bbe00180070239 0x30e21680c30ca5 0xec00981c915f1)))) (q (q (q (w 0x57410f821d017e 0xa2c1fe85f302be 0x2734106837a8027 0x1435f8918841b) (w 0x10b60e98a18843b 0x193c1988013065d 0x49c05e815a8027 0x17cc63d40bd81d2)) (q (w 0xff425a46538c9e 0x1c1e4f980a28d7f 0x2ec2384c08f1585 0x193c25a470b800e) (w 0x18b618e862c8e2b 0xf0a1c2c3850061 0x1c6e1ef841510da 0x554440823d0f55))) (q (q (w 0x1c8632f83c28e3b 0x17e1e9805f00a1 0xf02396c3430851 0x215422643c18cbe) (w 0x197e2e084750c92 0x832398c1b90a2d 0x17343b4473387fe 0xc0498bac8b9b)) (q (w 0x2023a7c1ef03e2 0x1a451040819562 0x1d4e036815c8ea3 0x1d563b8861d0eb5) (w 0xcb23acc091183d 0x145e847158e2a 0x15bc03486a88ec3 0x26cc1ba850e8f07)))))) (q (q (q (q (q (w 0x1e3e125856c86eb 0x13943a888a11015 0x1e4e33b844e8f23 0x27a3cdc23b0ea1) (w 0x1e7644c81af16be 0x15ea28ac3470a29 0xa6455447ab8806 0x1ece235887a8533)) (q (w 0xbf62d482fd0b5d 0x1b8a3dac6a509c9 0x1b8e2a785c900d2 0x1b5e11686d70455) (w 0x1e6a3dcc3ef0891 0xf7c20a479b8bae 0x9be125826e8f7b 0x1812309c1d10c25))) (q (q (w 0x3ec09a4035806a 0x4e209ac15d02be 0x2c2c10f41398182 0x11b423886588f87) (w 0x1afe35f815c8f8b 0x1f262e584cf09f1 0xd24346c68d09ad 0x7ec14788c68fa3)) (q (w 0x2f409381cf0016 0x49e0af81290662 0x267a0e7c58b0a65 0xc5c05141fb9286) (w 0x49e093832c851f 0x134a299c46b1201 0x152a3eac5cd163a 0xb343b447b58f6a)))) (q (q (q (w 0x1d4439d47d98eea 0x12d23eecb1d0b9a 0x1f7e0d2821f0be6 0x26c4bc804b15c9) (w 0x20443a78a6c8fc3 0xb9451180030fc2 0x1f860d0819f0136 0x10921bec37d082d)) (q (w 0x1f6e2a785d50fb6 0x67c3f1c3830a7d 0x15b23f3c84d0b56 0x42462743c18782) (w 0x128e1ef84a28fd3 0x2f5a3f6c06d08ad 0x1e9c1d847ef87b2 0x1254611811c8763))) (q (q (w 0x1fee12a81a28fef 0x1e523fec3df0bdd 0x11d4376480189fe 0x203611d891c9017) (w 0x1da2109c55d0425 0x1f4437e455d863a 0x13ec44f46fd8e02 0x157426b481387aa)) (q (w 0x18b43a248158b9a 0x1fde3fb85ac9033 0x209e5948bc30f2d 0x1152414c45d06c9) (w 0x2ecc3b6482d81ce 0x20ce27687730ed6 0xf0a41cc5cd13d5 0xdc4216483f87c6))))) (q (q (q (q (w 0xbc425285ae9087 0x197e07a865e908b 0xa9c28c85af0711 0x216c285850508ba) (w 0x1eb43b88af309fe 0x19fc013835906b6 0x133c32f84490eda 0x5ec0b9876f0e1e)) (q (w 0x254c1a382a10b82 0x5b4392892b07b2 0x1ce404d831b0ed2 0x24260890e854f) (w 0x2232fc3950713 0x197c46f48498042 0x16bc3ba465f8136 0x146440987bb1196))) (q (q (w 0x10542db83470d06 0x1db40a8858912d6 0x33408780c7053e 0x1c3c0a2885b01ce) (w 0xfbc0b98339066e 0x170432f817b0ede 0x1dcc04d8b0f0466 0x1da412d86f704ba)) (q (w 0x212456440c78636 0xe241174337872a 0x26c063822d009e 0x1dcc5bd857c8673) (w 0xe261ec83ef07aa 0x2b3c29789870ee9 0xa842e085790a32 0xb4415688ca8cbf)))) (q (q (q (w 0xa8451e8af0855b 0x105c1568775009e 0xe8c4b68b830cbe 0x2b3431f88470f76) (w 0xd1c345867f0d06 0x1db40a8896b082a 0x51442d80e7021e 0x5cc37b870f0712)) (q (w 0x140bd876f02ee 0x8bc11681a50672 0x170404d82a7018e 0xc6c3b482a10e72) (w 0x31e190874b0ed6 0x15742e08019128d 0x31c39c874b0eb6 0x31e063875a854f))) (q (q (w 0x216c4bc8b991591 0x1d6446a42ad8136 0x21a442d42ad855a 0x26c57f433991aa) (w 0x48c3b943398672 0xab41ec83ff0dee 0x1da41538739018e 0x1db41a386c68247)) (q (w 0x254c26180e7108e 0xe5401586a909be 0x1dcc125891d028e 0xa9c1ec83ff0dee) (w 0x13143b48739018e 0x31c19c87390eb2 0x48e09182a70e72 0x1c92156c17b0e71))))))))) (q (q (q (q (q (q (q (q (w 0xab4091873902de 0x78410085428247 0x24f42d742018372 0x224421d87f2855b) (w 0xe5446a43398b56 0x254c3f7892a8713 0x1db40a883890b82 0x39c08b81050ede)) (q (w 0x48c1538739018e 0x136001804c8713 0x216c2f58b011446 0xe8c09f81988747) (w 0x2adc42043a390b6 0xe2404d885b0746 0x48c1538739018e 0xb7458087e08713))) (q (q (w 0x1f8419c87068747 0xbac51180030136 0x1ea45ec43398146 0x13c36d86ab0dca) (w 0x41419c88850372 0x288c39a83a3022e 0xe2444c80a305d6 0x26c06385c10246)) (q (w 0x8ba091c2a70e72 0x22140dc86db016e 0x44c08b88d511ba 0x2dc4bc43898136) (w 0x2c9400443a38e16 0x2e643a78230882f 0x105c1ad809b10b6 0x2220bc85b1732)))) (q (q (q (w 0x105c453885301a2 0xe8c12980b7159a 0x8ba129c38910b6 0xe2442d82531732) (w 0xa9c39c809b0246 0x204a063c76b018e 0xa3a091c12d172e 0x31c0aa8b1d0b82)) (q (w 0x2e9454e8bc684a7 0x11ac28c85b70ede 0x96c35585ab0dee 0x33458788970466) (w 0x8143b982531622 0x28c17588830ed6 0x31c0aa8b1d0b82 0x28bc112833684a7))) (q (q (w 0x8141758bab053a 0x220c2e08b1d0146 0x29b44488706851f 0xf4c1ea828f0222) (w 0x89411181b90042 0xbac5d5829d145e 0x170458e80a3040a 0x1174448428f9106)) (q (w 0x2e8c41e8a51113e 0x28bc112825b051e 0x6e40108591053a 0x170405182eb1756) (w 0x213458e82051106 0x28c17582530372 0x2c74441876b040a 0x1d6c06381550b82))))) (q (q (q (q (w 0x31a129c0c70646 0x312c15f428f9626 0xbac5d78b010582 0xa3c44182a78146) (w 0x55458e820504a6 0x206a063c5c1018e 0x1cfa129c1a3035e 0xa7442641d983b2)) (q (w 0xcec42f8bab051f 0xcde05182eb0a92 0x1fca19cc1170671 0xe2653687071122) (w 0x48c383891514e1 0x164419c838917ca 0x2eac1118225109a 0xbac01082b90372))) (q (q (w 0xce612b825b0146 0x48c36d817b17b1 0x204c01183590012 0x2f12091c12d0462) (w 0x1f9c1c181230036 0x33435582970b56 0xbac19c831716c6 0x1dac19b825b0146)) (q (w 0x14344094123854e 0x28c17589d50b56 0x2c2c0c78220854f 0x1aa43b9856f0ad2) (w 0xf541ec874b00d2 0x6438385190a1a 0x165415342218e96 0x28c110818f093e)))) (q (q (q (w 0xcde3a580190ede 0xcdc4d181db17d9 0x76e15c80a305d6 0xa9e0518a6f054d) (w 0xcde00c818f0edd 0x76c0cf81c1054e 0x21320edc0210e96 0x115c3a042a785d6)) (q (w 0x272a19cc7970f42 0x1fdc3778835163e 0x12419c818d174a 0xbac0b2809d000e) (w 0x18401081a501ce 0x155c14e82a68093 0x6417580490fa6 0x76c19b82b90e96))) (q (q (w 0x1fca024c74b0146 0x1fdc24f8b570046 0x2d8a0edc89713aa 0x28c1758a2f191a) (w 0xa9e3a58049066e 0x33405182eb03b5 0xbac42f82a683b7 0x2d52024c0490146)) (q (w 0x1fb2153c0a3092a 0xcde37b873916ea 0x28bc119818f02f6 0x2741104339831a) (w 0x250c261818f1012 0x1af4068817b147a 0xa046268005000e 0x6943a583390526)))))) (q (q (q (q (q (w 0x28c17582bf0582 0x643b78049054e 0x31c091876b0e96 0x3460bd8ba48093) (w 0x124091c5c90ee5 0x59441483d48093 0x172c3b742218ec2 0xce602480a1054f)) (q (w 0xce41c1c5c70ee9 0x1d0403684548673 0x15d411081db0dfe 0x2d8462b8a2f04d6) (w 0x2efc4ea85ab0a72 0xb0406680e7112e 0x28c00c82eb062e 0x76e02480c70672))) (q (q (w 0xb745df857500ad 0xbac15c827f052e 0x47422e887e80af 0x45c1fd84a88443) (w 0x4b4068822102ca 0x274540422191d6 0x23ac1108007021a 0x844ae8bbf0b22)) (q (w 0x15c15f814f0956 0x268a02bc2eb04d6 0x28bc149829d177e 0x1b5202bc2eb00ae) (w 0xbac51781a30412 0x27413181a2813b 0x296c19b405780ae 0x5ec4bb86431542)))) (q (q (q (w 0x1d2c119826b031a 0x28c43c83ff034a 0x63c356409d80ae 0xffc04e8c470c86) (w 0x76c02b80a310f2 0x26da02bc0490e96 0xa5204ec1c11542 0x28a0a7c06d138e)) (q (w 0x61c34481c190f2 0x1dac02480570962 0x12e444e890280af 0x190c0dc89550a82) (w 0x68c1758c471112 0x21e412e82e105ce 0x64a0edc2eb0146 0x4b44148ab31772))) (q (q (w 0xafc29c87e113aa 0xa6414e830f036e 0x15244338c57186a 0x8860e0825d03b6) (w 0x11044ee80cb0261 0x157c2ca8a4d0986 0xfd41e484a713aa 0x2642bd8cad0702)) (q (w 0x1fd4108885d011a 0x8840d183110406 0x9740ed88670382 0x67c0ce82528197) (w 0x1342065c25d0196 0x15ec10884b10942 0x152406583ff030e 0x9743b581db10ce))))) (q (q (q (q (w 0x26f2024c04900ae 0x24743a240578a1a 0x70623984248197 0x2fc07e814d0069) (w 0x274c03782f5014e 0x2fe29d857c806b 0x1dca0a6c62910fd 0x81458e41db8476)) (q (w 0x28605085cc840b 0x256a110c5cb0c91 0x1457b425385c6 0x9ae0f6870884c7) (w 0x1ee210dc3210435 0x17543de42958baa 0xb8e43780c685c3 0xe820a0c5d10281))) (q (q (w 0x174c3bc42e78baa 0x76646a81d8866f 0x31a19cc8c1018d 0x127407243899766) (w 0x35606a846481cb 0x53a1d0c0c70969 0xc0a6414f82aa 0xe8e2e48636829b)) (q (w 0x19b21e4c5cb0c95 0x175c12244178b8e 0x4d61918134848b 0x4a02cc5d900b1) (w 0xc743294013863e 0x100404583d2863b 0xc9c2e6832e863f 0x5062cb81408647)))) (q (q (q (w 0x159a079c32101e5 0x175438d41a18342 0x35606680d48643 0x19c20e7c5c7039d) (w 0x44410e443b8baa 0x95e12b879c843b 0x115e302803713b5 0x1cda24fc52f115d)) (q (w 0x121c20b44a18d5e 0x171c0514417899e 0xde402b40a38eea 0x12ae35e84c280af) (w 0xedc5a7837f14a1 0x28c17585af0092 0x12c62fa899e86ff 0x1314124830b1061))) (q (q (w 0x146427e8adf0ad2 0x27542d7837f0b12 0x113423584790856 0x215c33986a9089e) (w 0x2954330866310d6 0x48c17580f10692 0x13ac58681870e4a 0xf8c3b880a3064e)) (q (w 0x1240c786f700de 0x12c2078c17b0e72 0x1db424a85af06fe 0x63c05182eb01e2) (w 0x3c63b98049076e 0xc32124c82d1601 0x48c3a585270a32 0x1dcc29a83e3031e))))))) (q (q (q (q (q (q (w 0x1ce407880a305d6 0x1bc124804902f6 0x48c05182eb0e72 0x92602480f102f6) (w 0xc185cb571591 0x2c0406688970fee 0xbac44181b917ce 0x92437b40cd8146)) (q (w 0x63c0bd80f1019a 0x1d2c00c876e819b 0x926066812301e3 0x2f9c580830b15d9) (w 0xc2e05182eb0372 0xa5c35587e30b55 0xc2c175884d0b1a 0xc3605183170492))) (q (q (w 0x153c37b815109d1 0x2f9412987730ede 0xcec119825b0012 0x155c2c78c4d053a) (w 0x28c066830b05d6 0xc2e124830d036e 0xb0448c8b4b0aad 0x1241db8117057e)) (q (w 0xc2c00180a305d6 0x1dc40a88832861b 0x13b43e48266862f 0x5cc073831684cf) (w 0x64594874b10ca 0x51c02483b70246 0x3343b7830d0616 0xc5e066876e861b)))) (q (q (q (w 0x153c22487b30fb5 0x14c0f283ba86ff 0x29c2a3838b0d56 0x17ec35083c108d6) (w 0x247427486b50d52 0x50c187833b0466 0x13fc1bf84cf0e4a 0xc2c05182eb109a)) (q (w 0x48c00c874b0092 0x1bc3b9854f0ee2 0xc5c59486f70e72 0x14e1868049076e) (w 0x96c517828f0aad 0x29e02980a305d6 0x315c11481ed0631 0x20c5178183014e))) (q (q (w 0x14c18580a304b6 0x14e066812301e2 0x2c3c35587ff0a2d 0xedc16082490a92) (w 0x14c05182eb0092 0x29c0dc80f0814f 0x14e066812300a6 0x126a053c209093d)) (q (w 0x172c00c40cd8532 0x12ac00440198ede 0xd24439826881e3 0x64c07287710eda) (w 0xf6405880150f8e 0x8ac2bd8519034a 0x80c1088c8700c2 0xedc0ce83110fea))))) (q (q (q (q (w 0x9742a488670092 0x28c17580190e96 0x884395401580a6 0x182433f800917ca) (w 0x643a581d902be 0x39c5ab80610ede 0x39605182eb057e 0x111425483430ac5)) (q (w 0x20c058857b01ca 0x2754235812d0326 0xa6414e82bf0a72 0x9744338319186a) (w 0x28c17580190e96 0x2c600a8053040a 0x60c18782570345 0x1241db8b570162))) (q (q (w 0x14c00c874b10ce 0x2c600a80a305d6 0x10c51d84070171 0xe140c981f10dde) (w 0xa7415f89d5025a 0x6dc0d18c35061e 0x2c4117822d1132 0x1d2c12e8867002a)) (q (w 0x28c17580530032 0x1f1c2b1857a802b 0x275408b84a90686 0xa6414e82bf0a72) (w 0xedc3fa81a3186a 0x5cc0bb88670092 0x97400a816d11ce 0x28c17580190e96)))) (q (q (q (w 0x564078404380a6 0x15ec5018ae90826 0xafc61a81a30422 0x2d5c0b28163011e) (w 0x5dc0b688e70086 0x1d2c12e8867002a 0xbac02483b70032 0xa0200ac0a300a6)) (q (w 0x1b3a00cc053186a 0x4740fd89c5080a 0x1c00c82bf01a2 0x16942a4817b013e) (w 0x1241db825d031e 0x2d5c00a818d00a6 0x1ce200cc0a305d6 0x28402480e7064a))) (q (q (w 0x5ec12e874b0146 0xb02021c053002a 0x1d2c47e80430fbe 0x1241db823304ba) (w 0x28c05082eb031e 0x14c00a817b040a 0x14c00c8ac28087 0x28c0218a2f0406)) (q (w 0xbac4738aac8093 0xa4c0c383190092 0x5402180a3145e 0xa4c18c820900a6) (w 0x28bc00a818700a6 0x28ba058c0a30086 0x2e60518043019a 0x8b43fb800703e1)))))) (q (q (q (q (q (w 0x298c0d18019053a 0x5ec02980b90a76 0x840218a2f002a 0xbac05882bf057a) (w 0x1244d140158146 0x2c40538015033a 0xbac0298043145e 0xb423d40158146)) (q (w 0x1314261401989da 0x1c3c16d87748043 0x6fc0eb8376805b 0x14003809e8087) (w 0x14e1f084f88093 0x1d6a04fc4a10e8d 0x5458c40a38fb2 0x92c37840a7963a))) (q (q (w 0x326436440b18e8a 0x1e1c3c487130f16 0x336030881e8173 0x1022068c2590ff5) (w 0x1e9c54c40e58692 0xf7c3bb40f18872 0x10e41d5412d8efe 0x64e1ef877282b3)) (q (w 0x26b205fc259017d 0x215407241bf8a32 0x1d5c30b41d785c2 0x10541ee8c1283b3) (w 0x7f42f14211884a 0xcb40e685bd157a 0x162c37141cd865e 0x14bc0788a4283fb)))) (q (q (q (w 0x8860138b1c81e3 0x2c12114c34904e5 0x183c01a422b8a9e 0x139426b86170bf2) (w 0x9261f1878e806b 0x11243e684710991 0xe641cf854484af 0x74c0e4850684e7)) (q (w 0x20841d6837a8393 0xa0623984ec83a7 0xe1a147c6670789 0xf8427641e383c6) (w 0xa6600a87688527 0x4a15ec11300b9 0x1d12175c23900da 0x2bfa185c70300da))) (q (q (w 0x12d2186c0990006 0xbc460b430f85d6 0x16b422083448623 0x23a425381311746) (w 0xc341788109013a 0x940d981bd003a 0x1d4200bc311002e 0x1d2c00a85cd03b6)) (q (w 0x1adc1ea401d858a 0xf6437b8087004b 0x1dbc0a884ed088e 0x20ac00b85cd0ee6) (w 0x31c186874b102a 0x92043c015076e 0xedc06384ed07b2 0x21a012c0150b9a))))) (q (q (q (q (w 0x31c1868299003a 0x1cc093401d876e 0x5445ba873908aa 0x12d4327870f0ede) (w 0x1dbc39c84af0c02 0x1d2c14c80150b9a 0x5c1db80c7061a 0x57c030802480e7)) (q (w 0x1dbc0a88b750e72 0xb1400b83b7018e 0x12541f2402580e6 0x8cc60e875680e7) (w 0x13f44048992810f 0x1d44162884c813b 0x24f41a2894d0b22 0x542e683b7018e))) (q (q (w 0xcba084c3f307f2 0x42404e84d906ae 0x2a1414c84b50c9e 0xedc06380150b9a) (w 0x42625c8992813b 0x42427e8c2f1279 0x1d5a084c073150a 0x42420080870132)) (q (w 0x30a2043c299013a 0x21c3538903185e 0x2362039ca8500e6 0x183c01240878036) (w 0x1cc00a85cd09ae 0xaf2012c3b7018e 0x964c980250982 0xf944c983911475)))) (q (q (q (w 0x28ec1f24025804a 0x1dba04cc02507ea 0x13b43b7409d82a2 0xf6404c8017013a) (w 0x17341db80c7004a 0x264a00bc073002a 0x46457a83d91222 0x1cc00e83e50932)) (q (w 0xedc06384ed002e 0xf9423580150b9a 0x9600b8073003a 0x2b4204cc119156d) (w 0x46457a83f70722 0x227a04ec3e51476 0x1cc1f2835b002e 0xedc1d04109813a))) (q (q (w 0x1d0417580150b9a 0x27437f8109012e 0x1cc01280150b9a 0x1cc00e830d0e96) (w 0x24ea00bc299002e 0x2b3c5af401d8232 0x80c0f888af0006 0x219c12e8b6d0dae)) (q (w 0x1ce0898148804b 0x24ca01ac24b0069 0x1e442e1409d833e 0x42611d83270aba) (w 0xb5416c859b09c1 0xd6447483448233 0x6e430d8360824f 0x5241108bee8293)))))))) (q (q (q (q (q (q (q (w 0x286a0cfc0c7076e 0x35444b41b382ea 0x35663e89a30b5a 0xaba0dec223115d) (w 0xf7c3e442bd85a2 0x80e10186d685a3 0xdd216ac44b0785 0x214a175c20d0a5e)) (q (w 0xa3438a42918522 0xa3653586e90dc6 0x11ea188c52f184d 0x66c606865108fa) (w 0xcdc11f83eb07ce 0xc5e03486451576 0x15f41178b7b07a9 0x14bc1e5850e8633))) (q (q (w 0x311c1ba432f86f6 0xc4a19bc52f06f6 0x115c0ad43138412 0xd6e0dc8b5e82b7) (w 0xd8603783a705e9 0xbf623582fd0e2d 0x25aa1bbc0c10b0d 0x10521bfc34907c2)) (q (w 0x327c22a43858ba2 0x9ec13c81e8870f 0xe7e00a875a8733 0x14b21d0c18d0e1d) (w 0x3bc38743a78d32 0xeb65a584648757 0x2861c180a1054d 0x48a153c3ff07a5)))) (q (q (q (w 0x2240b340a18142 0x1cec05887dc8247 0x1ec35f409f813e 0x1ff43b940b18142) (w 0x28426b43838ed6 0xf0605087828777 0xd21f3c0a10ff1 0x136c30640358142)) (q (w 0x28419843f3872a 0xcce05083328663 0x16821fcc0a10829 0x2842d144078142) (w 0x1056050859c8827 0x15b2212c0a10b3d 0x2842de44398142 0x112e050856a888f))) (q (q (w 0x112222bc0a10b71 0x28419644498142 0x126e050856e865b 0x118a22ac0a108a9) (w 0x2844b544638142 0x11ee050847a893f 0x12ca250c0a10d65 0x28433544a98142)) (q (w 0x1a605080688957 0x12d2258c0a113f1 0x28425b44b38142 0x12de05084d2896b) (w 0x139a269c0a109c9 0x28427644d78142 0x139605087d689c3 0x13d2273c0a109e1))))) (q (q (q (q (w 0x28456f44e98142 0x13c605084f889db 0x187227ac0a10c2d 0x28419244f98142) (w 0x141e0508524864b 0x189a292c0a10c45 0x28432345278142 0x14ee05085fe8a6b)) (q (w 0x9822a0c0a10b31 0x28407942618142 0x4e050801281e7 0xc722a1c0a10ea1) (w 0x2843aa431d8142 0x159e05087d08aaf 0x7022b4c0a10f69 0x28434641c18142))) (q (q (w 0x15b605086fc8ad7 0x62133c0a104cd 0x2840ec40198142 0x15be050871483b3) (w 0x842124c0a10491 0x28412b42118142 0x73605081cc84af 0x14a187c0a1061d)) (q (w 0x28408440538142 0xa4e05082928213 0xc5a146c0a10519 0x28414043178142) (w 0xdfe050837e8503 0x1612050c0a1070d 0x12741d643878f46 0xbc442c81d50216)))) (q (q (q (w 0xc6e18d876883ab 0x15ba0cec19d1161 0x1a436043ad8596 0x16361ec84488b0b) (w 0x222c7c13d10c9 0x306206cc0d910ca 0x13422ccc4d309fe 0x5b401288e704ba)) (q (w 0x29c01384df146a 0x2d7c56788ae804b 0x137e001801504ba 0x134c35285b30a8d) (w 0x130c1a18429004a 0x158c2b080070096 0x15340f881ef12ce 0x96505820703ca))) (q (q (w 0x259c2b1872d0985 0x158e0258007040e 0x241c2b986ab179d 0x7841178a3308ba) (w 0x1c0dc88230e62 0x11e10381ef008e 0xc4222ec2c517c5 0x1092188c6f30446)) (q (w 0xc9c05145738b0a 0x6f60de85108b0b 0x1dd42c585850ae5 0x117422b45739006) (w 0x162c3dd86d3084a 0x1dd43b484b500d2 0x1c3c181841688bb 0x5cc43387250ede)))))) (q (q (q (q (q (w 0x28d43ba816d02f6 0x15cc22e80a7004e 0x11c18881bd0a32 0x282c2a685610ac6) (w 0x7c410381ef004a 0x139c3974025840e 0x7be2738770808f 0x112a0f8c18d0755)) (q (w 0x230a103c4391086 0x322c3ad441780c2 0x9c053445d8ee2 0x12861ef84a0804f) (w 0x1dcc3b7843b0ed5 0x158e21d87648ac3 0x1cec2b9c06d09f1 0x16162df86f90efa))) (q (q (w 0x306a2cdc84b0e71 0x8dc62a459d83da 0x16862b787688b3f 0xcc4326882b0891) (w 0x68a2d1c7810f32 0x115a179c2f305ee 0x29642a7851909ba 0x1a0442b86851142)) (q (w 0x1c3c2c5811485ef 0x1c943b5876f0dee 0x158c3b141158eea 0x202c37f44dd8ebe) (w 0x26d414d81a28ac7 0x16ae12c825518fa 0xeea2dbc2cd0659 0x54c52245b98f26)))) (q (q (q (w 0x153c2cc45bd93de 0x170e1628b628b83 0x15ca2e3c81d04c1 0xfdc1e8423d847a) (w 0xf6421c4573810a 0xedc06384548b93 0x172e030873901ce 0xf5a2e6c06d08a9)) (q (w 0xf9448a85cb8b96 0x1da22e8c0cf08b6 0x172a2e9c7730f36 0x10045a445cb872a) (w 0x12d43398451029e 0x1db4186874b08aa 0x31c08e8017010e 0x33c20c80e7076e))) (q (q (w 0x21e3f485d10e72 0x21a08ec3b509f9 0x16e43b640878b96 0x106407383b7018e) (w 0x21e043845f068e 0x6c01184bb07ad 0x8e04380cf023e 0xed637a8c8b0e01)) (q (w 0x172e3bd82810f01 0x221abc3570ed1 0x18e22e8c0cf0036 0x17441eb45d58a32) (w 0x1d1a2e8c02308be 0xf0427f81a90baa 0x1f945ef87430b26 0x1cdc37887410e8a))))) (q (q (q (q (w 0x13a42d887048b27 0xed427f8be90a32 0x6a425a8691047a 0xc2e185815e847b) (w 0x18fc0d4883b0479 0x1734380423d8966 0x8f43a48454876b 0x183c2c9830b076a)) (q (w 0x2bbc03483bb0d52 0xc2b98ac50e96 0xedc06387b10ba2 0x116c043841901ce) (w 0x12ec011842108be 0xc2e0678ad6847b 0x117c185836307a9 0x472185c23d0046))) (q (q (w 0x46a08ec421107a 0xc2c08e801b131e 0x117c22d8087019e 0x532043c23d0046) (w 0xd8c011808708be 0x47208dc23d0046 0x8f4043811b0126 0x8e011845b08be)) (q (w 0x1db2043c6e104e9 0x39c1a3845f089e 0x6c431411b8832 0xeec33b811b07ae) (w 0x8c06783b7018e 0x85c38e401b8976 0x162c2124023874a 0x46e07a82bc819f)))) (q (q (q (w 0x224208ec19d09a1 0x6c308414d88b2 0x280449a419d9396 0x8f612c822e842f) (w 0xaf60ce87a71069 0x1fca185c06108c5 0xd8e1ac819d091a 0x3b21d2c19f1639)) (q (w 0x6c411e40e981d2 0x8f6206857a81db 0x1db21dac24b0a85 0x11661a383590956) (w 0xbfa22dc1111675 0x4ec003800502d6 0x1ec0094005821a 0xec619407b8966))) (q (q (w 0xdac20a413b8162 0x1dc217fc5210a0a 0x54407a837f0b7a 0x1bdc08a80270eda) (w 0x543ad870f0ede 0x5ec0b680c7076e 0xdfe102817702e6 0xdfc43381a10405)) (q (w 0x543ad811504ba 0x5ec0b680c7076e 0x686102817702e6 0x15e428c8bbd1035) (w 0x2efc22387710a9a 0x68c433829d0606 0x1eb412e81a10d1e 0x19fc08a868110ae))))))) (q (q (q (w 0xf8439284cf0892 0x543ad876f0dee 0x5ec0b680c7076e 0x686102817702e6) (w 0x4540d082f911cd 0x1d6c0bd817702da 0x5cc00a80c7076e 0x45600a8b03040a)) (q (w 0x11220d0c0151629 0x1dbc1ef82f7099e 0x31c0b6872502f6 0x5458c81150ee6) (w 0x251a101c303004e 0x115c36c87bb1196 0x153c10187750b16 0x1d6c08a87730606))) (q (q (w 0x68438780151632 0x133c5ca84e28343 0x8cc413876f0e4a 0xcec0bb817b02da) (w 0x1dcc06383b70342 0x9c00a8b19022a 0x22845258a588343 0x127c3428771068e)) (q (w 0x209c0a883f90712 0xedc0bb817b0ede 0x29c08a8773018e 0x6843b6870f01ea) (w 0x29c0b980150eb6 0x14f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(2,7600882812768327278739),(9,15975173128199684218894),(10,1581239),(11,136903090692231),(12,7600761199081552543806),(13,14161666199),(14,968389382498607239),(15,15503319175),(16,115462278168669),(17,6125881981041610913950252172304401),(18,15906488491),(19,14429921343),(20,1117024664487125199),(21,113810125013131),(22,136349642924089),(26,279800745966907432214131367953),(33,8892371075109162901638),(35,8486204873935331573788),(36,927828394523099279),(38,1035945575932190859),(41,436899746691923985),(42,37222603098597377640259602120770150536),(43,131957033328807),(44,36574175444400737622671416),(46,932332544376094855),(47,40047192331988312521137636160897663115),(52,3383358),(53,12322888955985366491143),(57,824244504118878343),(61,2914878331709970309151),(63,23575750664013640577925126),(64,1116998272919207993),(67,72542633550858105283510416),(76,968387731620216967),(78,1080969475833340048),(79,74962256118053584034201630),(80,648552434356183062),(81,136352328237113),(83,1581119),(84,8855301943827094438029),(85,968374537145278527),(86,1080969473349263407),(88,355818458577100826),(89,72543260780689007853240461),(92,5030631862445306618670890688716847),(94,708186330525516752222712700947),(95,1121528812326477993),(97,28110587807869520008265734),(99,639039),(101,13577884589027586605086),(102,10552181678238582693913),(103,206716307046456),(104,132503232192687),(106,616566985314712973237302968488),(108,7932888169051407433874),(109,5679292589441038684265956960772106),(113,4462655056206179551408873255616652),(114,12618036865563303231567),(116,1841989291702673418),(117,72846267147483992014069966),(118,1085494515534733454),(120,1121528813870358728),(121,463901001343385614),(124,1540278906014392339),(131,8855486620552029077654),(132,4464621025927287545903),(140,63145794026134200302842725932959539257),(141,93696215524046854884212761),(142,9150670554526387667116),(145,788217356300238993),(146,963870386419859479),(147,8523364152535823220878),(150,8855365002463449587776),(154,15090724712026491559950),(156,1270043134344257546),(157,963141229136607231758618058775),(160,1035928528602734689),(164,8523359645636050149535),(166,1035947225468428422),(167,614082942625356764696279244815),(168,117657945514073),(169,9187564043225710379214),(172,9187559539076595622088),(173,5800984566951592882918589661855750),(174,1288063580369010702),(175,1288063580368977934),(201,131947905556559),(205,222104838832168),(206,127008090284239),(207,8523260553799327277119),(217,1117016417008607321),(222,8892375605646892302507),(223,1612416770911297606),(224,1585333595798208599),(225,8597218666330316988586),(227,120956614500427),(228,1612345298024603689),(229,1121528812863414441),(230,117279825469317511861747772),(231,66527701991486),(233,1121528813870227632),(234,136903627563161),(235,34155954870290006558785615),(236,8855220860884947025980),(237,131945757810735),(239,127005875380393),(240,15503646889),(241,128102769434758),(244,1918673076490464280582),(245,1918668573440794230794),(247,126448535322662),(248,1013416022721683479),(249,972895730904850567),(250,136354475982937),(252,2250736989464842010634),(253,1121520016703488200),(254,66528037290044),(256,594281041407439256039627800715),(259,7464223873909382567510261274902572),(260,1121528813870096557),(262,1121528813870252205),(263,96216798019623),(264,1837662168523931727),(265,72845344643625127272333452),(267,9150670557827942711495),(268,3288653839),(269,11142297321521979711530),(270,8486470661088258408595),(272,118210386403391),(276,13208413754460270682191),(277,202317723664464),(286,1085497266796888209),(290,96722588789153246367694908),(292,13577312604387052888081),(294,118477091726176767405522960),(297,100617461899411),(299,1010265461108056599137121198109),(304,9150666050926625734753),(305,1035946125621125267),(306,1121528812594897041),(307,7895909108658951815230),(308,12322888959833724805134),(309,1085463729074856075),(311,1657386791789404177),(312,1121528813870039214),(313,199018181959757),(320,544988887064903742),(324,554655172496268449266531500182),(326,15089945594790595141672),(327,1932087675817869326),(328,8523229028602338467990),(329,436897547668668433),(330,1585329197751697425),(332,1499200),(339,1085491219147604110),(342,1121523865665241272),(346,3210107309380807507974),(349,828762947891413043),(350,1040453024387555530),(353,616566985868119814991739535512),(360,508960089508921373),(362,100948589850123809736286222),(363,13577312602188029632529),(366,1121523862846480534),(368,1585329197751664719),(369,3579064705553996587022),(371,1855545175393804336),(372,945838393240854617),(373,9187564043225508987053),(377,106115288629401),(378,10551893428619366809617),(382,574471885158684338592804446295),(383,113652235457531251960594505),(389,5276061569846257901590),(390,113811735830663),(391,292768063793913873),(392,1121528813869981867),(393,9187564043224032452788),(394,12886450332),(395,36573585076520140293939217),(396,72845455409661261185933454),(397,12885418039),(398,130872972157190267312922638),(399,1013423729169129617),(400,4169401058206027399182),(401,1441187619047702576),(402,43433863667734),(405,36574286196933771651457086),(406,1441187619047702584),(407,9187564043225038979215),(408,1441187619047669808),(409,1441187618913452080),(410,8486322008206566809616),(411,9187564043226247250096),(412,299615645461891783584133873686),(414,216059672625224),(416,83567246254135),(421,101167352111273),(425,1085481323139809415),(427,12886179901),(429,1040432131049119883),(430,127007485976711),(431,127008022913159),(432,6775032974612055878588699829854225),(433,1040455223410811022),(439,132505043869835),(442,1044962121505972430),(443,1666385743699992595),(445,1121528813870252208),(446,8855446081008154804368),(448,8892123369431062618246),(449,1080977166776647728),(450,1585333595798175824),(451,747773818587826706363290271758),(452,34155954870290006558629910),(457,1040449725382910157),(460,2029371557530455834630),(461,199018182058061),(463,1581110),(464,15101075480),(465,63779258466366),(466,1040437079321206847),(467,960749673774033640112840310822),(469,83566574952471),(470,292768064666525721),(472,132505983983792),(473,1441214007528063023),(474,508942496181977105),(477,3506238),(479,1504253408134668358),(480,508963937866727472),(481,1504246261309030414),(482,1504245711217672206),(484,53332220035101),(486,79170139054095),(498,972895730905047175),(499,355818457503318033),(505,945869734624338059),(507,116562259992721),(508,193520556769360),(509,132505044328590),(510,3547423),(515,1693419988130136120),(516,1540279456911474758),(518,132505379938449),(520,1585333595798102089),(521,1693419987324829752),(522,1693419988130267224),(523,113812741693455),(525,12282355847),(529,828762947891486858),(530,1693419988130267192),(534,36271648864101102483046444),(540,1657386792527724592),(541,508960090113040446),(545,1711431637323751453),(548,193520556802128),(549,1657386792527921200),(550,1540279456911376406),(551,1540278906820018198),(552,1540279456911474710),(553,1020099166546597742856454520880),(554,34086941016078),(555,208914994790460),(556,8523328116583991533599),(557,1040449725315604627),(558,1612415122650497071),(567,1824024375511933004),(571,35738289045533),(573,53332488683582),(575,1837521980254421017),(576,66526359568440),(581,36271058496239748084465688),(584,119311441690777),(585,1711429986982305821),(589,1657386792259289136),(592,4169401058206027432006),(593,36574175471427284128694297),(595,136903761952921),(596,279253966913945622),(599,235301998436383),(600,931039717331005828323848421448),(601,3539006),(602,3440702),(603,3407934),(607,7932924202246808387719),(612,1837521980522823709),(614,1085468127255666827),(617,3473470),(619,34086941048854),(621,14832697501),(622,72543814246064357064032310),(623,8892366577556916633739),(624,53332220182590),(625,1585329197751697487),(626,571988144442425027841082449942),(627,56629546958886),(628,63778251751486),(630,13577312602188029493265),(631,62129386946622),(632,53332488618046),(633,8486452634044761030790),(634,35738289143856),(635,1121528813870317779),(636,463901001410535438),(643,1441187618577784849),(649,4464634545523806371902),(650,127558852329543),(657,13208413748962376736809),(658,2398328957001978265617),(659,355818457503285265),(662,891425031574052344718489354278),(665,108208048162776981355307078),(666,4169432578454475628561),(669,927828387811287062),(670,66526628003900),(672,35737886384145),(673,35738289111088),(676,1040432681274704047),(683,1035927973074952206),(686,12885418031),(687,16443400372),(688,1080987069696376894),(689,8264825971336050040848),(691,3800425643785434152982),(692,53881036324906),(693,396364600662540310),(694,569517100915682962544873619472),(695,35738289143864),(696,116010759012502),(704,7527185909015792271510),(706,569510452340436140816687562799),(710,193528073035868),(711,788217356501565579),(716,59380540620842),(717,11437692942273560895526),(718,932341891634405515),(719,487304290122605574295806762269036482232358),(720,105557277507640),(721,5030592236876081089957114149273648),(722,1121528813467541680),(725,9187564043225642967215),(729,1884259),(731,11806461178467314008119),(732,391858252256100374),(733,118761685704851),(734,1121528813870301390),(735,66524816007216),(736,62129319690282),(737,100617394896953),(738,544988887400448062),(739,74962256289208513494114401),(740,1657439569421631536),(741,74961665822190993291083838),(743,10551929466763308425241),(745,1080969467846393903),(749,213856219643910),(750,8486466158039661658246),(751,216055242899462),(752,218254266155014),(753,213308745809960),(754,222652312666118),(755,224851335921670),(756,224853617901608),(758,4464526445386169548856),(759,62127776186416),(760,1085481871218172070),(761,3547439),(769,3547417),(770,126115634181390342),(771,3350811),(774,990907380299702411),(775,3514655),(777,33853797224871843798065196),(778,220455571390504),(780,162181455118376),(781,127005875232903),(783,3285329),(784,9187564042676491387087),(786,544997681681326127),(790,62126769537071),(791,3186995),(794,3350835),(797,3449143),(798,1040449725315334286),(799,3547447),(800,3350841),(807,3547457),(808,222656742391880),(810,1288077325875011610),(811,64685206127272410331078795),(812,224306009833544),(814,15052930516600733884422),(818,3481935),(819,3514703),(825,3449175),(827,3514711),(829,9187564032779745624237),(830,9150666047630170783806),(835,4169450606599229636687),(840,3449191),(841,3481959),(849,3416427),(850,3481963),(853,1121515066753458342),(856,36573880323514957748928556),(860,197370122616882),(861,3449203),(862,116010826260627),(865,968375087236817043),(866,972895731307700371),(869,8486466157489234174016),(872,1035945575999725773),(875,8486322025807343861928),(877,114363102224523),(878,12322785372643577421855),(879,9187523502031762817175),(881,63779258220604),(883,132506722107596),(884,224854490456104),(885,35063018219417648874618928),(889,136905372786854),(901,96768768565387),(907,1117015863091470423),(910,11142342353119804121105),(912,1661872248266997774),(915,864776896872423488),(920,127006882062511),(921,9187564043226247192749),(926,1085463728873414795),(934,58032867064539128332206126),(937,10551816859179364335633),(944,100616455315591),(966,74962293182692814099144904),(973,508942496181977135),(978,100949475365906288218857546),(979,14832836817),(980,113813011112078),(981,1085497266461343889),(982,3383655),(983,203425087127634),(987,932357836364963985),(989,3449209),(991,3088753),(992,96768432914478),(993,91282754466612317631332366),(994,1837521980254511180),(995,1008923428546789520),(996,53331683164189),(997,100949106403997718168084494),(999,75264487744112722691342536),(1002,27918860446),(1013,100616455241863),(1016,977399330801049742),(1022,508960089508921392),(1024,126458870390880),(1026,118761685475478),(1027,11677474879),(1028,1121520016837697739),(1030,1657386790648553519),(1031,1013423728900579470),(1032,968374535870169230),(1034,28724166703),(1035,100617059221639),(1036,8855148759859864133662),(1038,118209782341767),(1041,127558852468911),(1042,1121523864994062489),(1043,1080987069696835665),(1045,3514721),(1047,10537361542),(1050,1040449725382910154),(1051,3481903),(1052,1657430223572762704),(1054,123709286916303),(1055,12322933991431280402446),(1056,10671579270),(1058,1121523865665069209),(1059,3383639),(1061,11437373169657520111647),(1062,9187559539074112348340),(1068,1121530462063755417),(1069,932341340804694166),(1074,788217356300238987),(1082,2744607),(1083,24181431293142290460262417),(1090,1040432130981970062),(1091,114363102503054),(1093,13208413754460270542886),(1104,3481969),(1105,1080987070167130256),(1108,11437373169657520209951),(1110,132502963200105),(1111,132506721845420),(1114,7084382987553988771984),(1119,132506655137993),(1122,132506252378321),(1124,78620316123152),(1126,136350046003230),(1129,199025228611682),(1130,100615985488010),(1131,8486326528305781686415),(1133,203417771982898),(1141,132505379938511),(1142,13208332681418425950255),(1143,16711819465),(1146,96218677321870),(1147,134704537428114),(1151,199027510231114),(1153,1085491220020134095),(1158,69521167655635563243274390),(1163,118207567044679),(1164,8486470663288824971398),(1166,202317723467824),(1167,1040449725315760270),(1174,936862535503896711),(1175,1085485721589465289),(1176,1085491220020134100),(1179,123709622509772),(1182,136904298930380),(1183,1116998273120706712),(1184,136904768684244),(1185,15101305032),(1188,126456722907200),(1189,7626978365443625745080110658600985),(1190,9187577558973267247304),(1191,72543814313632103021019278),(1192,5050914267817201515230301978230923),(1194,1085491219147604166),(1201,1121520016703504534),(1202,1441187619047669789),(1204,199019188731978),(1207,132506722214096),(1208,8523206506205483950226),(1210,1819516379179941928),(1213,8265136755452319170704),(1214,132506654793897),(1216,8486430102296889712670),(1223,68008497531913405362946182),(1225,114363102478471),(1227,8486475169637500305608),(1231,1121520017039089872),(1233,8486331036855090659496),(1239,136904701305001),(1241,1044962121505947848),(1242,1121530463808970968),(1244,896338109573386486287568830562),(1245,7859263338288086687922),(1247,84025989410114156860948486),(1249,891425031574052344718489616454),(1261,1288077325875011598),(1263,203426093613138),(1275,207997805689110650529914150922),(1278,132506655056073),(1282,136353803935833),(1283,972895730301067417),(1284,9150670557827942645841),(1287,15503794342),(1293,136353804386393),(1294,1040450275608289415),(1299,132506654998729),(1305,100616455241874),(1307,1121523315238314134),(1308,990911229328965786),(1309,136903762043084),(1310,136904701501641),(1312,136904768725208),(1313,1121528813870358744),(1314,136905372664009),(1320,9187559539076260069576),(1321,9187523510828996608153),(1322,100949475365900790123339790),(1323,1121530462130856089),(1324,1657386792259428431),(1337,132506722107595),(1338,1121528812595175628),(1339,824256599015235647),(1342,108207753123015370616922210),(1343,66498853124626031253307535),(1346,127007486042247),(1350,4464508418343209238584),(1353,8117531279314249793682),(1357,136905372786886),(1366,8486331036855224877224),(1368,1116992773347090489),(1370,1062946274519146513),(1373,1441218405574623285),(1378,932356186829086859),(1379,8486322025257252274310),(1380,96218408665226),(1381,1085463728604979342),(1387,113811198722191),(1390,127008023109798),(1399,8523364149785366216838),(1406,8117513261617339646090),(1408,1040432681274695830),(1411,8486326528305781686406),(1415,106114953126063),(1422,12886196287),(1432,1085495068646342832),(1434,1013423729169260689),(1436,70124486651089690659840030),(1437,1040449725315334291),(1440,136349643120727),(1442,1117024664621293736),(1448,7896134288640320413774),(1453,1013425378637856907),(1455,96768768655499),(1457,101167352152230),(1459,8892344068353730928655),(1460,9150666051475844939918),(1462,136905372336297),(1466,117658348617751),(1468,196819561537574),(1469,128106460790951),(1474,130303940485286),(1480,13208337187767973437478),(1481,828762948898119827),(1484,824254950284714139),(1488,6789226074625692450975),(1493,75264635363083714307678375),(1498,6789226072426199376019),(1502,196823789404263),(1504,6789226074074862731402),(1508,101167352037523),(1511,9150666051476381884584),(1514,824246153319178382),(1519,8855148803289835233310),(1520,62266173752288553118916752),(1524,1612355194636263462),(1526,136904768422068),(1527,8523364137141049614495),(1531,1085495067438088337),(1534,1819518574713471015),(1539,1085463728873529489),(1542,222657614946376),(1545,224306882388040),(1549,932341891634380939),(1553,1121530462734844057),(1559,1035951623716331725),(1561,1751930493697449994),(1564,1013430876934668495),(1567,9187564043776405471408),(1568,1085495067438227601),(1571,1085495068646301872),(1577,1010267275345448851108805279782),(1578,7261399777570449922909246547361830),(1583,96768164479022),(1587,2914725190629532516367),(1595,7600923328665922953231),(1598,1121528813870317752),(1599,3579087224651779645480),(1602,13208332681419566997542),(1604,98967926169768),(1607,113260301246479),(1616,136349643186265),(1618,1116978477548707933),(1619,927827291655610446),(1620,1080949679992873053),(1625,8117414155483744403483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394387 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbc07ac1790ded 0x6942d9850a822b 0xf8437b80891596 0x211c349867f07f2) (w 0x2c743b880c70cea 0x6860538769100e 0x2245658b990245 0x201c18d875b163a)) (q (w 0x662044c0a70ed2 0x409f85fd137e 0x194030800d02ce 0x39c04486f705c6) (w 0x684204844d083a 0xd240aa831b0ede 0x29c58e80c70ee2 0x2261ab85ec80cb))) (q (q (w 0x1d6c0b388171081 0x1da44038b1d0636 0x101415641a1814e 0x36c2bb82c5005a) (w 0x152c2a3838d0a9a 0x14640d2823103ca 0x1a4c35285050a16 0x19e433a85b30c06)) (q (w 0x39c46a844d0066 0xd2418d875b0342 0x1da440380c70ee2 0x5e437b816f0e4a) (w 0x2c7403281750e1e 0x71c20440db814e 0x250c3338677078a 0x89428585a50d2a)))) (q (q (q (w 0x201c0638349034a 0x68603080a70ed2 0x250c20285810985 0xb9406885a50be2) (w 0x16cc0d082c10ae2 0x2c743b8831b0eb6 0x3460538769100e 0xe5c19f84050f19)) (q (w 0x71e2b884c28343 0x22605384c50111 0x1af4112893f0239 0xedc0d084c3038e) (w 0x2418d875b018e 0x201c58e8095011e 0xb404480a70ed2 0x58c0b280d10eea))) (q (q (w 0x1940b7817501b6 0x1960538b1d0ed2 0x146c20987bf05ad 0x1da40638775005a) (w 0xd5c1994089814e 0x29c3b486b50c9e 0x31c1f1824b123a 0x34605387690ee6)) (q (w 0x2f045af85891755 0x153c5c9809d0dd6 0x3441628329109a 0x1bdc12583e30112) (w 0x2c740b7817902ea 0x31c3b88769100e 0xc6c3ad80650ee6 0x4840cc40d1814e))))) (q (q (q (q (w 0x4fc03e8101014a 0x40b385f70bfa 0x39c00680390bc2 0xe24250841d00c2) (w 0x3443b781d70642 0x31c1a480650ee6 0xc6c58e81550aba 0x36201cc771014e)) (q (w 0x243413f8009028e 0x45c0558221102e 0x1d6c58e80c7076e 0x29c3b488070636) (w 0x2c740d981f480fb 0x1ae428540a5814e 0x16b40d282770b12 0x19ea055c2c1057e))) (q (q (w 0xf643b984fd09aa 0x1a54333826914aa 0x201c0d282250a16 0x29c06383490ed2) (w 0x2e1455a40d180c2 0x199c19982690466 0x31c34b86950c9e 0x36e0538769100e)) (q (w 0x2504520834315f9 0xd5c06d85050a32 0xb940d180d10ae2 0x5bc2d980ab058a) (w 0x31c3b88349076e 0x48c37b886508d6 0x205c420816700c2 0x1f43b68039014a)))) (q (q (q (w 0xc6c3ad8769100e 0x2132055c0a7163a 0xb0409882250702 0x29dc17882530192) (w 0x24055876f02a2 0x2104091816710ca 0x11ac3b48807102e 0x1f43b68039014a)) (q (w 0x29c58e831b0eb6 0xd142c881a28157 0xb5c3b98a4504d6 0x146447b86a916b6) (w 0x142c2d785ad0f5a 0x1da440381a5056e 0x584063876d0692 0x1d6c089810d0012))) (q (q (w 0x2c740bc86f70636 0x9ac4a840c9814e 0x5e406486ab0346 0x240a8876f0b66) (w 0x2ac0868113020a 0x1dc43b48807163a 0x1db401c80a508d6 0x29c18d875b00fa)) (q (w 0x201c18d875b074a 0x1d6a01cc0a70ed2 0x201c58e831b033e 0xd2a03ec0a70ed2) (w 0x1d6c01c80a585de 0x29c3b488070636 0x286c19c87728157 0x45c266802d0eda)))))) (q (q (q (q (q (w 0xb0421180e7020a 0x1d6c01c81af163a 0x29c3b488070636 0x452064c7710eea) (w 0x1943b984a30112 0x1dd43b88b1d018e 0xbb450d870f058a 0xe4053831b0eb6)) (q (w 0x2ac06480270eda 0xf842b1402780fa 0x6601382670032 0x1e2a01cc4730709) (w 0xeea032c0270502 0x9c259407d804e 0x1a601380688113 0x1382053c47507f1))) (q (q (w 0x24dc1be40ab804e 0xf5c1e78461010a 0x67424e8028818f 0x34601384a88193) (w 0x9c2b583b909c1 0x40601387c881b7 0xac45fe81ab0bc9 0x45601380ff1152)) (q (w 0xeb208ec027096d 0x9c23d4121804e 0x58e013867c8247 0xcc20ccc027043d) (w 0x9c191419f804e 0x57e013815e8343 0xaaa0aec02702b9 0x9c15741af804e)))) (q (q (q (w 0x71e013832c8367 0xac20ebc02708a5 0x9c22a4203804e 0x87e0138476840b) (w 0x1202110c02712c9 0x9c4a54225804e 0x9fe013832a84ef 0x134a14ec0270969)) (q (w 0x9c26b42ab804e 0xac60138876855f 0x2a3215fc0271575 0x9c27242d7804e) (w 0xbb601384ee85c7 0x13a2177c02709cd 0x9c27842f7804e 0xc0e013851285f3))) (q (q (w 0x171218dc0270a79 0x9c2f74321804e 0xca601384f48647 0x149a195c02707cd) (w 0x9c1d1432d804e 0xcce01385348663 0x10ea19cc0270791 0x9c02c433b804e)) (q (w 0xbd601382f480b3 0x150a122c0270489 0x9c05e434b804e 0xdf601387c2817b) (w 0x159a0e7c027039d 0x9c371437f804e 0xe1601385688703 0x15b21c4c0270ad5))))) (q (q (q (q (w 0x9c133438d804e 0x76601381d884cf 0x7321d1c0270add 0x9c18741cd804e) (w 0xe96013879a861f 0x1d4a029c02700a5 0x9c1e043ad804e 0xa4e01382928773)) (q (w 0x1ff2168c02705a1 0x9c05043bb804e 0xe0e01383828143 0x2c218bc027062d) (w 0x9c0ad40b1804e 0xa36013828c82b7 0xa021c3c027070d 0x9c01a4281804e))) (q (q (w 0xd860138360806b 0x11a0fec02703f9 0x9c2e54047804e 0xf1601385b68783) (w 0x16e21e4c0270b81 0x9c2d143e7804e 0x104e0138560880b 0x7ba211c0270b31)) (q (w 0x9c2d041ef804e 0x111e01384dc8877 0x46a229c0270ba5 0x9c1da411b804e) (w 0x1ee013807a876b 0x1faa013c0270275 0x10c0e2407380e6 0x4ee0aa853a8087)))) (q (q (q (w 0xac3d4801b07e5 0xc3c39287390122 0xe543a58239043e 0xf4a0e2c0150ed2) (w 0x24c4118b5f0aea 0x71437b44558372 0x7161ca845506de 0x1d0222ac41907cd)) (q (w 0xf3c1ec82f902be 0x1f4307806112aa 0xd941bc896e88c7 0x130c26284630796) (w 0x24c58380e70036 0x111402685dd0122 0x1361ca80070006 0x1ce40af80e711ad))) (q (q (w 0x24c03e83798c1e 0x71400380610122 0x11ac1fc876e8797 0xb1438580d487f3) (w 0xca40e381cb0466 0x13143938ca50986 0x54001814105f2 0xfe43b780890c9e)) (q (w 0xd5c210807d1056 0x23ac21083f3002a 0x24bc15383d307b2 0xe540e2804d0eda) (w 0x206439d404d8796 0x716194876881ab 0xf2e00a870b0466 0x1341fcc62d0ee5))))))) (q (q (q (q (q (q (w 0x541ab83cb0e96 0x3521e5c0150ed2 0x18b43b440d586ae 0x24c3a58773002a) (w 0x118e00a8357009a 0x2b41e983d90645 0x802239c0150647 0x540434201802a)) (q (w 0xb7417286de810f 0x2d7c0d281ee88ef 0xd1c0f6808708f7 0x23d40548c1a8903) (w 0x2b14100848100a2 0x1dfa054c015072a 0x2a43a5847303b2 0x541ab804d072a))) (q (q (w 0xbe2054c3cb08c6 0x10043b7862d0e4e 0xe541e9877307b2 0x1d2c054801506ae) (w 0x17720ecc463009a 0x1dba100c3950006 0x130c0ac847384c2 0xe5400182010842)) (q (w 0x8cc1944159868a 0x56414c81b916be 0x7643db8b350f52 0xd5c1e584630152) (w 0x2a60268015072a 0x108461c8a5108e5 0x15c40dc8201029a 0x1ea41f984db0036)))) (q (q (q (w 0xe540018093158a 0x31a0a6c0a9009a 0xe541f9833f069e 0x31c00d84f2818f) (w 0x57c39c41598006 0x2441bc41d981ce 0x564100807d00c2 0x2d142874159800e)) (q (w 0xcfe1a88a3d079e 0xd3e030808506f9 0x1c5a191c3230e95 0x16a4191818502fa) (w 0xf5c1a3850d0812 0x15c421981a5069e 0x106400d842911ee 0x19dc2f9833f07e6))) (q (q (w 0x7843b9807d0112 0x541ca80070eda 0x2a40a681590e96 0x3240cb4323809a) (w 0x2140488433107a 0x247c0ce8835018e 0x2a40a681590646 0x1360268015072a)) (q (w 0x247c026804b158d 0x2a60498003072a 0xa7c162831b0809 0x1e9c21e843f1482) (w 0x130c1ab8315098a 0x137c21081a307e6 0x1ea447582590aea 0x1c14183d307b2))))) (q (q (q (q (w 0x1340548ac703da 0x24c0018395123e 0xd5c19440c78466 0x1aa448e8772829b) (w 0xf4c1ec80c700d2 0x31e1198093072a 0x250c41e84210985 0xe5404983d30f52)) (q (w 0x564063847a82b3 0x247c56283470152 0x712054c093072a 0x1c2c119814306ae) (w 0xabc35480ca818f 0x19543ad40cb80d2 0x1f4055860f1672 0x494179818d0ede))) (q (q (w 0x974128876d0196 0x8c41198b7b018e 0x4cc02581470e16 0xf4c1ec8ac5009a) (w 0x31e05483950126 0x1c451894f1525 0xe5404980cb87a6 0x99a0acc0c70152)) (q (w 0x1dbc0ac81830312 0x24c1ca83d307b2 0x49422a41838152 0x250c0c6817b0986) (w 0x2b141a387a90306 0x1db40498395018e 0x22ba0c1c04d0152 0x2d7c2ce81c596f6)))) (q (q (q (w 0x2b14026818304ba 0x7145af4183872a 0x1ce4425875c838b 0x946327863f033e) (w 0x19e412cc1f50811 0x4c404042838eda 0x13dc1418251058a 0x106400d843310b6)) (q (w 0x17c0d283f301c2 0x8cc2ba81bd0a22 0x2b141a381a3038a 0xf4c475804d0eda) (w 0x2a42ee80ed005e 0x60c15380030f52 0x24c1ca80c706de 0xbc12a859c805f))) (q (q (w 0x7b41058050805f 0x14447a80b280bf 0x28e2059c09300be 0x2dc13a40e18f4e) (w 0x88c2888b690a6e 0x17741e9805f0166 0x31c1ca80a90006 0x17e01781830126)) (q (w 0x5ac09282fd0711 0x4c2059c76d02fa 0x47c0ca80df016a 0x2d40b88ab0816b) (w 0x1da41d182c50b5e 0xfdc07080b306ae 0x60c1e98347166a 0x6c4562804d16f6)))))) (q (q (q (q (q (w 0x17740038b5f12e2 0x17c11680030152 0x2ce0498395018e 0x16a404f80ff07cd) (w 0x6c47b875b10b6 0x20f426180e10832 0x2dec05981591286 0x60c017805f16be)) (q (w 0xd1c054876d018e 0x24c56287a907a6 0xbe0268395000e 0x49407f818101a9) (w 0xf5c1a3875b07ce 0x6c210802b0eda 0x13426a84c30832 0xbc1ca82a70e96))) (q (q (w 0x17c41e83d280bf 0xe54065405f872a 0x2a602f8445013f 0x1fc42c28a510ee9) (w 0x253c45184c30eb6 0x1db448f87a907a6 0x17c02683950152 0x2a6017874b015a)) (q (w 0xac00d894f0985 0x2a602f83950152 0x2ce26282f90edd 0xe541e983d900be) (w 0x15040678704816b 0xb1403483c10d82 0x14640f181970262 0x1db4100851109ee)))) (q (q (q (w 0x6c21b84210056 0x38402180b50986 0x2a41e983d911d6 0x1d2c02683950006) (w 0x1e7a021c05f005e 0x17e466858b0e3a 0x17e02f858b0e09 0x106409283e70ed9)) (q (w 0x20f4261818d0842 0x1ea4021804d1286 0xe541eb834707a6 0x79402f87ae8153) (w 0xebc2f986bb00a2 0xd14044829d14a2 0x247c21087f111d6 0x1ea41e9802f0e96))) (q (q (w 0x962028c419072a 0x1db420c807d0cee 0x10a410080e109ee 0xf4c0038051013e) (w 0x2a41ca83d7068e 0x14605984c2800f 0xf4c1ec80a9000e 0x6c0284007872a)) (q (w 0xf64003802b02f6 0x1e1ca804307a6 0xf4c3b783d905f1 0x6c26184c50087) (w 0x1c1ca802b063e 0x13144a180428037 0x20e2015c3950986 0x294c2d6851905f6))))) (q (q (q (q (w 0xbe41408ca9194a 0x1d02021c0690d52 0x5f4021876301fe 0x1db4100844f024a) (w 0x38421a84210cee 0xd1c1ec83f700fa 0x1341ca83d707a6 0x6c017800706de)) (q (w 0xf4a00dc02b0832 0x6c00383950802 0x1172003c3950f52 0xcd200dc29d0d22) (w 0x2141a78bdf0046 0x146400d40238122 0x8cc01188eb0afa 0x2bbc04485f30aae))) (q (q (w 0x1d2c02680030842 0x6e0038061005e 0x8c1d881d908c9 0x183c2f985570466) (w 0x130c15e807d0112 0x1d2c02683950036 0x1c0488061005e 0x183c4ed875a8037)) (q (w 0x244030807d0e72 0x1c026801b0eda 0x1d04080871e800f 0xcd417787008037) (w 0x1f4307801b075a 0xa9c1e9834707b2 0x1341ca836f07ae 0x51c02281430266)))) (q (q (q (w 0x6e017874b000e 0x1f430783ad0ded 0x3fc3ad40238e96 0x10e026875a8057) (w 0x179c28e865d05dd 0x1dcc3b8845d0352 0x34015804301ee 0xabc307869102ba)) (q (w 0xcc1db807d053a 0x6c017874b0266 0x51c39c804d000e 0x51c39c400d800e) (w 0x3fc157401b800e 0x1db400d81330eb6 0x1141ca800d123e 0x2ef2003c04d000e))) (q (q (w 0x362d78bc90a32 0xaaa00dc9170785 0x30a015cb790d26 0x6ba017c369073a) (w 0x10e16684070afe 0x178a022c0db0409 0xca41a5830705b2 0x1360348645057e)) (q (w 0x1c3a028c2330331 0x17e3b587390b9e 0x2161a480f918cd 0x4a405e800b0c09) (w 0x153c343400b806e 0xd24147807c8123 0xa2c1b9842c813f 0x19fc0d0819f05c2)))))))) (q (q (q (q (q (q (q (w 0x28ec4da40a98c8a 0x14bc61f40b383a6 0x74c51d8c7c816b 0x2f414d80b2817b) (w 0x31e1488b00817b 0x2a2065c6130849 0x2a624d843903fe 0x8cc12f807b0e95)) (q (w 0x3560098088819f 0x196a06dc58908ad 0xd541a240df8bbe 0x3b62c5841481c3) (w 0x322208fcac90e95 0x496117823103ba 0x1b72094cc070e95 0x2343a5414390ea))) (q (q (w 0x16bc02b8a32828f 0x15e0858a0705e2 0xcea0acc25f0e95 0x1dec3bb812d0036) (w 0x35200dc07d0cce 0x1fc423440d58476 0x43c232418388ce 0x83c101410f884e)) (q (w 0x224102863f00c2 0xc44197822c832b 0x1a7429441a184ba 0x4417741af8ca2) (w 0xf41c241b1801e 0x9543a5403b8076 0x195400589da837b 0x19cc02184508017)))) (q (q (q (w 0x572021c7bb0c76 0xbc05541c58076 0x81401b80110246 0x1f433b8451055e) (w 0xdfc33b8785089a 0x1143ca402f80fa 0x482017c02f0f0e 0x8cc1bd404598fe)) (q (w 0x131409141d987b2 0xbc4c0838883bb 0x8061ec80aa805f 0x1d40ae803d013d) (w 0xefc1ee80e5056a 0x3f41fe86730cca 0xa7415581230156 0xf61a4837f0112))) (q (q (w 0x1d7a04fc1e1179d 0xed2072c0ff007a 0x39401740fd858a 0xe3c4fb8268805f) (w 0x1e941ef83bf01f2 0x1a62072c4e30692 0xf8c01a41e18bb6 0x82e28c8414806b)) (q (w 0x662092c1251601 0x31c09241db83b6 0x39c03081258372 0x1f430782af02ba) (w 0x32e18380ca841f 0x109418384890c25 0xb41d1834b044a 0x162c03486c10e1e))))) (q (q (q (q (w 0x12451942238eea 0x1dd405182248093 0x9560c08b4084a3 0x195c119830b1591) (w 0x39c06342598be2 0x2c4107874a818f 0x92c1f781d6841f 0x11ac0ce81f483af)) (q (w 0x152404e8b6284d3 0xed43a582c50372 0x9d63b986f7061e 0x1dd405180590edd) (w 0x124092405984d2 0x132c22440498372 0x11fc108412587b6 0xa0e09282d30bd2))) (q (q (w 0x1c941ab84cf0635 0x11ac2dd81f4851f 0x199c23583608523 0x22403e80ab07fa) (w 0x120c18280ca8537 0x1a412883a30d82 0x32e3ba858b0146 0x1d2a14fc3df0211)) (q (w 0x3fc02142bd813e 0xb861ab83a28087 0x1dba177c27b18cd 0x1dd2179c775051e) (w 0xc8217ec3570636 0x1dd43b7877307be 0x7043b7430b8ed6 0x5f437b41c18eea)))) (q (q (q (w 0x236a188c76f00a6 0x2420c80330272 0x11ac14882e9143a 0x3034303869d0962) (w 0x140408583111826 0x83c2c5876f0296 0xa7435d80690d82 0x82c4d941398eea)) (q (w 0x1044111813903ea 0x193c41586c1057e 0x224257858b00d2 0x14043b587750ede) (w 0x117c2b841398aca 0x22140278ac88417 0x4e609c82f2841f 0x27f42988375144d))) (q (q (w 0x32c2df41398272 0xa6a065c76f0eb6 0x32c3ba422387c2 0x32e09c85650a02) (w 0x1dac3b7829f0ee5 0x32c04f874b0eea 0xf141238c7e8273 0x1d6c18584110b7e)) (q (w 0x19143b5876f0ee6 0x4e43ba80690cfe 0x11f410840cb8196 0x4e609284110cb2) (w 0x6ba065c0cb0ed1 0x131c20a82d906e2 0x2ac1ce858b044a 0x14043b782690246)))))) (q (q (q (q (q (w 0x6be03486c10aca 0x2a14003845b0011 0x32c0d787748423 0x7041f48c7e835f) (w 0x19fc3b6876f02c6 0x18b43ba82d900d2 0x32c0148773074a 0x7060d7809f0e96)) (q (w 0x6bc0e080590ee5 0x2f2400440598196 0xeac17140cb8372 0xe4c0ce83590922) (w 0x16602c8768835f 0xbf20e0c0fb02bd 0xa4602c84c509b2 0x13f423284211189))) (q (q (w 0x1d2a14dc4970216 0x57c5b3800906b6 0x24c4210846501ce 0xa7e0aa84fd0b76) (w 0xa7c23584fb04ed 0x1c3c16d834b0466 0x1b04322835f0536 0x9de03e860f00d2)) (q (w 0x1bdc03782d50659 0x103c03e86670ed6 0x3b423584fd07b2 0x26cc28c80690d82) (w 0x22fc14882770eda 0x35213bc0590eea 0xa460aa8773191e 0x1da413b809f0e96)))) (q (q (q (w 0xa6e073820484ef 0x4bc18080c704b1 0x1c0dc80cb058a 0x240c108897d150a) (w 0x1641ff88bf1286 0x146407640c784ee 0x32e360846b0dce 0xe44256898f054d)) (q (w 0x1dd2076c0070686 0x31c07680690196 0x8444a1890307fe 0x16413b8a85117e) (w 0x9d2063c29902aa 0x1643168357030a 0x31c04f874b0ee6 0x28c1d1409f8ed2))) (q (q (w 0x1daa063c357013e 0x34410282af05de 0x60404083ab0296 0x27c02c80c70eb6) (w 0x180c00540818ed2 0x604366860b0e1e 0xc24203804301fe 0xb5c2c5876d06ae)) (q (w 0xffc3ba80a3035e 0x250c481875b08d6 0x27c02c8081117e 0x1dd40fe87728017) (w 0x954128404386ae 0x204014876d00b2 0x1da404f800b0086 0xa604c81408017))))) (q (q (q (q (w 0x11f424181190849 0xc0c35486c10da6 0x1dc428d858b00d2 0xfc2021c7750ee6) (w 0x73c17c8553062e 0x187c6068139009a 0x18c431986350c5e 0x1ac413982f8809b)) (q (w 0x10941838c7f08fa 0xb341e2852304a2 0x314026827d0542 0x1a8c15f82ff0b06) (w 0x20ac36086910d76 0xa743ea85650c9e 0x162c03e82f700d2 0x1dc42d980430112))) (q (q (w 0x1dbc00581550eea 0x115c2aa86148087 0x60413e83570c62 0x13601682cd05b2) (w 0x1ac42a9839b039d 0x89421283070856 0x160c062804d0746 0x1b4c35d86a3057e)) (q (w 0x1f5417b86450d82 0x1dc42d98069053a 0x2c02187750b16 0x69415d400b82aa) (w 0xd1c20c888b11b6 0x1db40858a0708ca 0x15642ad819b08de 0xb14051802d05b2)))) (q (q (q (w 0x1aec212827f057e 0x11ac32286c10d22 0xc0c034829d0a36 0x1dd42c587710ee6) (w 0x2e00587688087 0x50401c83531411 0x136186874a8073 0x34410280c118cd)) (q (w 0x31f42d588b480b3 0xdd4175815306f6 0x91c0cf40818a5e 0x27e28c822a8133) (w 0x8aa051c1930ed5 0x262062c33d06e6 0x1e40e040998592 0x32e17286c2818f))) (q (q (w 0x3963b6847101c9 0x3b607884991485 0x2cc51d855f08c9 0x8cc00940b383a6) (w 0xf6436e86690166 0x2fb40d182b7041a 0x1d2c4d786f308ee 0x14bc28783471046)) (q (w 0x208c3a58c8f0b7a 0x2c297876b02aa 0x27c1a3872081e3 0x1ad204fc8230e62) (w 0x1d2c11d880d0026 0x84048409f813e 0x2b2428c820b0096 0x208c3988885041e))))))) (q (q (q (q (q (q (w 0x184647874b0372 0x1dcc3b58155013e 0xd5a010c0f10146 0x19140a8824502fa) (w 0x8403482750156 0x8607880a30ee6 0xaa025c20b0a2d 0x7b40d288af0a32)) (q (w 0x97c004873d16be 0x3a46294091903a 0x754519870f034a 0x39c11b85b30076) (w 0x323c05883250026 0x88c37b80910e96 0x15942cb815504c6 0x1dc414e86910112))) (q (q (w 0x1a6c27f89c28123 0xd242368471067a 0x494048876d007a 0x1a414e867f0d22) (w 0x2c2b285970ee2 0x108424789968123 0x3c624c8a44813f 0x156206825f00a9)) (q (w 0x179a048c0210121 0xabc03c80c306ee 0xe6c23f80e902be 0x1c3c01984850b66) (w 0x98c40e80570012 0x28c055846b05f2 0xa7435d807d0c1e 0x199c33b86a301ca)))) (q (q (q (w 0x1f543a584310cfe 0xbe4055806900fa 0x1dc43b980a30522 0x84048800b02aa) (w 0xaba010c76f0ed6 0xb14073810100b2 0x2d405e80b307b2 0x88c37b80cf06f6)) (q (w 0x2c2de875b0ed6 0xad41ed825680af 0xf9c03a80850bce 0x1954063847101f2) (w 0xbc1a480ff13b6 0x5543b8876b0eb6 0x19dc30780690cfe 0x7dc194402f80fa))) (q (q (w 0xe3c0d381f903d6 0xa1421185450056 0x15f40d1854d0a32 0x97c05f823d04ca) (w 0xe9a015c40d042a 0x1ec1928237004e 0x1d2c64781a901e6 0x88c37b85b30056)) (q (w 0x5543b8876b0eb6 0xa7434885650b2e 0x1db2015c0f1013e 0x1a8c015802f805e) (w 0x2c0aa80570faa 0x2a4194402b8042 0x277a02bc0690d52 0x1664cb894d0832))))) (q (q (q (q (w 0x14aa03dc0210eb5 0x31434d82ed06e6 0x49404c84e3098e 0x165c20987730146) (w 0x1aa433f86450a02 0x1ec005802b00d2 0x11424540918ed6 0xd9c3e740458862)) (q (w 0x11ac04c84e3008a 0x165c2098773024a 0x1114034867f0c8a 0x244017876b0eb6) (w 0x86010800b0056 0x1bc017c18f0ded 0x1d6c0f8876b040a 0xba048c015008b))) (q (q (w 0x2443b7402f85ea 0x4d40bf87248153 0x183c09c85e700ea 0x3dc034807d0cfe) (w 0x2a4387877501f6 0x108407040bf81de 0x4e2061c46508ce 0x694101827b0bce)) (q (w 0x1d2c37b825b045e 0x18403a806f00f2 0x814192867f0c76 0x2fc3ba8069053a) (w 0x1bda037c76b0152 0x88c38780758312 0x3fc077876d0ede 0xb4463340a98122)))) (q (q (q (w 0xb1413d80b50ee6 0x8bc0d281b30406 0x1d2c3b786f704b6 0xabc19282f500c2) (w 0x183c04880a9040a 0x1bc14e863b00fa 0x22037c39f0ed6 0x18f40038b3b003e)) (q (w 0x1bc07380ff0eda 0x246100876e803f 0x814030836307aa 0x2a60ce846b06b2) (w 0x2fe10284170155 0xe82054c0a900dd 0x2b240d287750236 0x81431d80610ede))) (q (q (w 0x31e3b68007053a 0x9a405fc459017d 0x2a403780c709d6 0x6340a740c7803e) (w 0x203c37b40cf831e 0x1b43b780cf08b2 0x2a4037820500c2 0x31e063874b003e)) (q (w 0x2a40378a05017d 0x49a054c0c7003e 0x14aa063c19d091e 0x90c48e844b07da) (w 0x179c2ed869f0bc6 0x166c2a782cf00ce 0x6943b9870f0dee 0x2b240d0827904f6)))))) (q (q (q (q (q (w 0x634050874b032a 0x165c2808155031e 0xa7431d80690d52 0x31c3b68037000e) (w 0x81403082af147a 0x33e03780a9003e 0x5fc2c484430e49 0xbec23581510b5a)) (q (w 0x6843b981510a9e 0x28f406380690da6 0x184067876f017e 0x1bc054801f040a) (w 0x1b403a815081c3 0x1dbc05f80e10e96 0x18451e80c7019e 0x1bc054801f040a))) (q (q (w 0x9c200fc0150eb6 0x1452037c0150342 0x13b441f81a50a32 0x10bc20f40a98332) (w 0x108a067c5870b06 0x23418c40e1915a 0xdac264408d8806 0x104c27186050786)) (q (w 0x19fc3b7876b0146 0x1dcc03e866700d2 0x3dc07d85e702ae 0x3962d9803b0eb6) (w 0x7bc5bc836d0699 0xaa406740e98ee2 0x196c07283b701d2 0x3dc00085df0cde)))) (q (q (q (w 0x1a443ad80ff01f6 0x16cc01d829d0d76 0x7dc28f824c8003 0xe0c1e48a59018a) (w 0x1dac3b980690d52 0xcb4218839b0146 0xc9c3b5841309c6 0x1a8c034867f0ede)) (q (w 0x1dc42d98773023a 0xdb426440c5803e 0x18140f78b79052a 0x9ec0d2807f0bce) (w 0x19fc00381951592 0x85414e869100d2 0x6c403085b30076 0x3141db8771040a))) (q (q (w 0x543b7875b0002 0x610a8773003e 0x1c3c3b5832b00e9 0x1d6c00082af01de) (w 0xd1c0c14075802a 0x17944ba40c583de 0x79401982850846 0x8bc1188ac9161e)) (q (w 0x1d406281a5034e 0x3ec07387730ee2 0x19543b682af01ee 0x40ae80610eb6) (w 0x7c00a807d0c1e 0x3dc06f834c8003 0xe62019c0ff01f6 0x18ec102820300ee))))) (q (q (q (q (w 0x20943874075853a 0x1d407f80ef0eda 0x146428f87750792 0xa74348845d17d2) (w 0x1dc400a875b0352 0x1dcc000874b003e 0xcc01d80228003 0x8542d983b71882)) (q (w 0x6a40f7836d0a32 0x1a4422e87710eb6 0x8e00f8015053a 0x18ac12784c900a5) (w 0x9c0e886050bce 0x3cc27c803b03ce 0x8c3b58c8f0162 0x6a422e81ef06da))) (q (q (w 0x1dbc3b88155064e 0x42b2829d0d22 0x3dc07d801f0b66 0x402011c0150eb6) (w 0x179a013c5f107b2 0x108c2a284c9007e 0x15e41ec854d05f2 0x2de41b685190afa)) (q (w 0x1c9401381a503de 0x8c3a5825d02fe 0x3ec07780f70e1e 0x1a443b7875b0ee2) (w 0x5408e86a3053a 0x8e00f85b30002 0x1b428c8c410ded 0x55400a845d191e)))) (q (q (q (w 0x3845bc4027803e 0x8bc11681a503ca 0x184013874b04ba 0x1a443b88023040a) (w 0x6000801f053a 0x9e3ad802383e2 0x234a019c1870001 0xd1c0cd83d70aa2)) (q (w 0x17942d981ef0392 0xa1c0c786f700ce 0x18456481a50366 0xabc10280c1026e) (w 0x18fc0038023032a 0x1a8c14e86910112 0x7c3b88001023a 0xba01dc0150eb6))) (q (q (w 0x1c9401d876b0046 0x183c3ad87730066 0x8e000801500fa 0x40c780270141) (w 0x8c013c74b002a 0xc6411381c28047 0x5412e85f1188e 0x9c00083ff003e)) (q (w 0xbd437b401f8046 0x8e03e860f0ed6 0x400a801f0089 0x7e23581dc8003) (w 0x14641a38a73079d 0x16cc22e877111da 0x1dcc1f78162804f 0x439c402f8dee))))))))) (q (q (q (q (q (q (q (q (w 0x1c941f781008067 0x5b40bb87730dee 0xc6201dc76f0066 0x1d2c00a825d0136) (w 0x1c9408083d9004e 0xec14e8691002a 0xce2013c03302da 0xa4a022c7251942)) (q (w 0x14e37b876b1942 0x1c943b583e10201 0x5dc0b680678dee 0x112013c0270066) (w 0x1bc019816d02e6 0x5dc03380270076 0x9e3b7803302da 0x1882019c17b0065))) (q (q (w 0x6dc3a5403b87fe 0x1be0dd874a80db 0x9b203ac0950e95 0x8c43a54095842a) (w 0x2c60dc874a8143 0x1d2a047c08f0e95 0x24c3a540c1844e 0x26e04d874a8127)) (q (w 0x1d2a041c0830e95 0x195c3a540c583da 0x37e10a8b06819f 0x1d2a070c21511ad) (w 0x2d7c3a540e5966a 0x3be56b874a81d3 0x1d2a079c85b0e95 0x208c3a540f7910a)))) (q (q (q (w 0x42e5f7874a81f7 0x268a08ccba10e95 0x854556411b842a 0x49e20d874a824b) (w 0x9c2097c8650e95 0xa243a54135842a 0x4e62f8874a826f 0x1d2a0a7c2150439)) (q (w 0x1b5c3a5415184d6 0x5260a4874a82a7 0xe1a0aac3190e95 0x3643a54157842a) (w 0x58e2d5874a81b3 0x1d2a0bdc35d0e95 0x854002417d8b1e 0x21e043874a800b))) (q (q (w 0x1d2a0bfc5c70e95 0x2343a5405580aa 0x126024874a811b 0x1d2a052c0a50e95) (w 0x2f843a54183841e 0x62640e874a830f 0x1db408781f30011 0x1c19c846b08ea)) (q (w 0x5cc386816d0e46 0x9c3b180010e6e 0x404391410f802a 0x43c3af83e102da) (w 0x439b81770dea 0xcc00a80270ec6 0x560ba870e8003 0x1bda013c1710e1d))))) (q (q (q (q (w 0xd2c392824b02d6 0x191400087690442 0x564046403380d2 0x1da40158738811b) (w 0xd12015c0010ede 0x27e51d8a45013e 0x43e0b4817100cd 0xd5a07ac24b01e9)) (q (w 0x8439c416d82de 0x8600087690ede 0x52079c14501e5 0x5ce00087690596) (w 0x3d60b980f50695 0x5ce000800b0e71 0x7aa0bbc30503f1 0x10ec19482c70482))) (q (q (w 0xf244b4803f02ee 0x16cc3b487730132 0x1a432280010ee2 0x1da201fc11d0d46) (w 0xf443b541778002 0xe2c1de83d900c2 0x25a440681db068e 0x16cc3b981a911da)) (q (w 0x17cc03486a90ee2 0x1a8c14e86910112 0xfe0bb803f023a 0x32406380cd0e1d) (w 0xff401f87390042 0xe02063c76f0112 0xf9c2bf833118fe 0x1fc00780110406)))) (q (q (q (w 0x11c400380090176 0x276c32a80bf006e 0x5ec063876d01fe 0x8413783b7147a) (w 0x18fc1fe86a90ede 0x19143b980990112 0x1ce4005876900d2 0x36a007c03f0002)) (q (w 0x1c3c0c08c2306ae 0x43b482c50596 0xb840c286f68023 0x1a43698011076a) (w 0x4005854f0ed2 0x3e39c800f0ee6 0x9bc16580270ded 0x1a4354876f0066))) (q (q (w 0x1dcc0008769001e 0x43b4877301ea 0xc1c103400f801e 0x189416380118a9e) (w 0x1dcc11d83b30c5a 0xfc28080010ed2 0x3c03486a90c8a 0x79c11a821a801f)) (q (w 0x2ac0ec834a804f 0xf6411981548067 0x32840b4828e807f 0x43ba82510ede) (w 0x2c39c807f8542 0x18c0e240998002 0x342031c08907fa 0x6ac2f28c3304f6)))))) (q (q (q (q (q (w 0x66c2f1869f0a5a 0x71c18283070dd2 0xa7434880690c8a 0x45411f821e817f) (w 0x276c20e81b102b6 0x162442c876d01fe 0x18fc1fe85830b0e 0x18c14e86bb0112)) (q (w 0x14b40d881e0818f 0x9ec15282a302be 0xb14165870f018e 0x1bdc2838063017e) (w 0xa8439c802b011a 0xff403486450aca 0x165c14e86910112 0x43b4800f0132))) (q (q (w 0x15ea015c7710b66 0x108c2a685b50b1a 0x8cc5b6815303ca 0x19fc32281c70696) (w 0xfc080408d80d2 0x19c39283290136 0x1c3c0b8816906ae 0x1dc4015808d0596)) (q (w 0xa8400087690ede 0x167a015c00f0132 0x19140e3834b060a 0xfe14e869100d2) (w 0xfc16382c918a9 0x16cc3b881a9004e 0x3c2b280010ed2 0xa7434880890be6)))) (q (q (q (w 0x9e04c85970056 0x1bdc2838063017d 0x15940e38357030a 0x165c0348645001e) (w 0x2a015c0010016 0x9c00087390076 0xa94063403f801e 0xfc0c586f70046)) (q (w 0xac16282cb0e1e 0x9c00087390016 0x8e3b885b302ee 0x43ba816d0789) (w 0xd5c09080148057 0x9c000802302de 0x6f433d401582ee 0x23ac3688a748047))) (q (q (w 0x1914015807e804f 0xae0bb817300d2 0x30c26183c706e9 0x290c417837b03a6) (w 0xd5c11980e709ee 0xe8c1a581b308d6 0x143c0bb80010066 0x694044863f0a5e)) (q (w 0xac00a800f0de6 0x1bdc1f58c7e8067 0x56405581230652 0x31f405a846b0466) (w 0x1dbc01982c50592 0x3c379806f02ee 0x3c09a80150056 0xce01582a1002a))))) (q (q (q (q (w 0x2f4161812b0165 0xcdc05a8b31092a 0x12941a0403f8a5e 0xfc11981630696) (w 0xac1508001026a 0x3c00a803302ee 0x172200ac75b001f 0x51c3e083d30466)) (q (w 0x9bc0f2838b0dee 0x16cc2a783c912d2 0x1da43b987710ede 0x1a8c03486a90002) (w 0x7c53f402b823a 0x2200fc4270b76 0xce00388d501e6 0xfe00082750e71))) (q (q (w 0x31436d80b7010d 0x2c407b811f18be 0x18c0a3803e80c7 0xac01fc0150532) (w 0x26c031801480cf 0xed2015c02b00ce 0x1da43b986f7005a 0x109c4b140638002)) (q (w 0xadc06b40678222 0x253415684410566 0x13f461c88ef0a7e 0x202426084bb0972) (w 0x2403385dd185e 0x2940268007023e 0x24c004406f8056 0x1bdc07e800c80ff)))) (q (q (q (w 0x1a4400087690ee2 0x19c617893d053a 0x1bc0a3877300fe 0x54026802b02e6) (w 0x3600a804d0066 0x394043403f807e 0x47c62f8183018a 0x2c401f809b0142)) (q (w 0x36006802b002a 0x3c451d86c50689 0x78c06e81308057 0x94c0818bed0b2a) (w 0xfe17884a714ae 0xe2c2a2854d042d 0x19e1ff82a707aa 0x100c01fc03f032d))) (q (q (w 0x4015836507aa 0x5cc003800907f6 0xae00a804d001a 0x3401583f5110d) (w 0x1ce45ba82048057 0xfe000803e80df 0x9c01180cb0345 0x3bc01f834307ea)) (q (w 0x294026802b028e 0xec00a800d02e6 0xca013c00d02e6 0x9e0138015009a) (w 0xae0748575019d 0xac08f809b02e5 0x3407d8add141e 0x1bcc00a80270162))))))) (q (q (q (q (q (q (w 0x5401380b1001a 0x5d40bc8062801b 0x54130876f004f 0x694039402b82e6) (w 0x1df43c08be9027e 0xa7434880010efe 0xce00a811300ba 0x11ac25e80911259)) (q (w 0x1741f2801d0ec2 0x5c4017401d8226 0x1dbc0008453005a 0x540068027003a) (w 0x760b9802b0066 0x19a013c1710e19 0x532015c01d0b66 0xac464816f0472))) (q (q (w 0xedc3ba81410ede 0x5dc0b980010016 0x54006811d0d46 0xe42d988fe8017) (w 0x264c1c5807d1056 0xa43b6828107b2 0x25c015876f0eea 0x5408e86a302e6)) (q (w 0x1bda005c01d0016 0x22c18e801d8472 0x4340a28bd500c2 0x5dc04480090053) (w 0x5cc005861b001a 0xd5a005c007002a 0x1dc0f4402b830a 0x3540e483c90176)))) (q (q (q (w 0x1a443b885b30012 0xe94316828b053a 0x1dcc0bb8739001a 0x1c00a800b002e) (w 0xe941458010805f 0x165c3b982450476 0x1a435486450a02 0xbc0bb800b001a)) (q (w 0x15344dc4011802a 0x2fdc3d5801f0a72 0x57407382330266 0x29f403082050026) (w 0x2418786f70806 0x1da43b8876f0b66 0x1c0088015002e 0x43ea86a30112))) (q (q (w 0xa74348807d0c1e 0x4a00fc00d0016 0x29cc11983d300c2 0xc3c37b840317ee) (w 0x3400087690112 0x4400f800b0a5e 0x2bc04a40138e72 0xdec53981df054e)) (q (w 0xffc01d852f0e66 0x2c00a80110026 0x22008c001001a 0x540058017000e) (w 0x3404481770052 0xfe2003c011002a 0x82005c16f06ae 0x9c37a400d800e))))) (q (q (q (q (w 0x1a422381d7090e 0x1c00787650ece 0x5fa008c177001a 0x1d408f4013857a) (w 0x984001c00300da 0x4400980070292 0x5a46534011801a 0x1c051401396a2)) (q (w 0x98c42080d8802f 0x624003801f822e 0x9e00a800d0043 0x3ec02585a708c9) (w 0x45c01380b10216 0x460088015001a 0x1c055801305f1 0x4e008800d002e))) (q (q (w 0xeec60982470519 0x4c19d84e308e2 0x443b680690cfe 0x2c400f401182ee) (w 0x1c0c481171466 0x1dbc00887728027 0x11ac40288108023 0x1ddc00d833b00c2)) (q (w 0x400a800d022e 0x4fc1ab4017800e 0xc7403088110002 0x22400b823b0c5a) (w 0x3400a81170022 0x1c440b48726802f 0x4b419d82f908ea 0x3400380010eee)))) (q (q (q (w 0x209a00dc0170eda 0x4403280b902e2 0x5c3b6800d000e 0x7d419d401f8036) (w 0x1daa00fc017003e 0x42402b4027800e 0x140401383df0476 0x7e00d8011003e)) (q (w 0x1f1428f864105bd 0xcec1dc80a700ae 0x18b414582e707be 0x9c11d8069074a) (w 0x7c2cb88151056 0x400b876d0036 0x1dbc3b98011001e 0xaac34982288023))) (q (q (w 0x43bb877d0f02 0x10a00bc76d000e 0x5cc01080170002 0x250200bc773002a) (w 0x12544b181070842 0x267c26284928037 0x61402c87250816 0x1dac17a86f70b66)) (q (w 0x2241fe84950e72 0xa7435d80690da6 0x29400d80e702ee 0x440038017002a) (w 0xefc1ab81cc8037 0x11e415a814b0bb6 0xf9c042803700f2 0x1c3c157820506fe)))))) (q (q (q (q (q (w 0x1bdc07c818b16ea 0x1ce43b580350692 0x19943b680070002 0x1b4c044864f0556) (w 0x7e03e867700d2 0x416082c505c1 0x6c00f81768053 0x6e3b987710022)) (q (w 0x6c00780210eb5 0x7fc1698618803f 0x9241a58329035a 0x1bdc12583e300d6) (w 0x147c42281790e1e 0x7bc2d985050a32 0x1d6c3b4876b0692 0x2284003800f0002))) (q (q (w 0x4415586930cca 0x5c00f876d0036 0x1ce200bc7730ee2 0x6e0bb80070522) (w 0x140c41f401f802e 0x1be463b833302ae 0x1dfc3bb877d02f2 0x199400580070002)) (q (w 0x4400082ab106e 0xaa005c01f002e 0xd2a00bc0110002 0x61c119809d0b86) (w 0x2c400380010092 0x5c00580150532 0xa640348645048a 0x5e3b9800b002a)))) (q (q (q (w 0x1914122800102d9 0x5c008829900d2 0x5e3b9800b002a 0x2b437c8c770151) (w 0x5a00fc01102f2 0x7c005401b8036 0x20dc45088150cce 0x1ddc00d80170556)) (q (w 0x18b2005c001000e 0x4400d800b02da 0x2e3b980170002 0x14240d286ab16c5) (w 0xf423585af0a32 0x1db436582ab0d26 0x1dec3be82f103aa 0x3c00087770eba))) (q (q (w 0x403d4011800e 0x4400bc007001e 0x86414d82c08023 0x2e443b8401b834a) (w 0x6c00fc0070ed6 0x1db415583290d26 0x21140ea851906ae 0x604000801505e2)) (q (w 0x460b9801102ee 0x6e00080170ed1 0xd0c018808300a9 0x27c07886f90012) (w 0x49c3bd822304c6 0x1c3bb8011014a 0x3c000875d0016 0x11d401e402b82e6))))) (q (q (q (q (w 0x1dec3bb802b0eda 0x1df400380110e22 0x290200bc0170002 0x267c015c1fb0a72) (w 0x1c07584950016 0x5cc00b84950016 0xc61e6806e805f 0x15f41a481bf0271)) (q (w 0xc40ac8771081e 0x1db401382ab0d26 0xbc00b80110016 0x23140158930802f) (w 0x258c24a800b0842 0x5c0b9813b01ce 0x17a00dc01b000e 0xae00088150c1e))) (q (q (w 0x1db400380170022 0x1c01540118036 0x460088738802f 0x2c29780fb0029) (w 0x16c65982b08037 0x6440048313068e 0xb940d184610df2 0xf6420786c50882)) (q (w 0x31f44da81cb09ee 0x125450e899f1262 0x54297884501da 0x1c3bb800b001a) (w 0xae0b980110002 0xac00bc0170ed9 0x3400a88450036 0x5cc00580110a5e)))) (q (q (q (w 0x57c0a186fa8057 0x118407383470a4a 0x103c5b382c512c6 0x267c63e84f707b2) (w 0x6c00380ed092a 0x2c0b98011001a 0x5442280170056 0x440b9852f0036)) (q (w 0x3639c800d0016 0x112008c16900a5 0xa3a00bc17102d6 0x4600380010022) (w 0xae09f80e102cd 0x1dbc00b80110ee9 0x12fc5194011801a 0x5e08b80df01c2))) (q (q (w 0x41ab802d0745 0x440ba816f02ee 0x1f2c38c4011801a 0x1bda016c7130dda) (w 0xb423a80270526 0x23540b380610ede 0xaac332801b000e 0x7a017c011001a)) (q (w 0x29cc0508519034a 0x131420c860d009e 0x29c091845107b2 0x1a433f800b08ea) (w 0x1f433b82ab0d26 0x1dbc0be80e7011e 0x843b6802f0e1e 0x540b4801b027e)))))))) (q (q (q (q (q (w 0x340b5801102de 0x1f1c4bd80e2803f 0x1040d1820d0412 0x28dc0da816705ba) (w 0x37c519813d0a5e 0x2c0b581170012 0xe32010c007000a 0x29c016402f8ac6)) (q (w 0x9c017807107c2 0x1994034867f02d6 0x1dbc3b680070556 0x1c00280df01ce) (w 0x5ac040402d8042 0x40b48021005a 0x54008800b02de 0x8600f800d000e))) (q (q (w 0x8430d81130055 0x1c00f8015000a 0x1c0874005801a 0x340ba876f001a) (w 0x24640698136803f 0x1c00081170026 0xc42040218006 0x15ea015c00d002a)) (q (w 0xf640948159004a 0x2c00382670032 0x84013876d09d6 0x34002801509d6) (w 0x8a00cc76f003e 0x32c36281a3118a 0x2940058013092a 0x4e008800d002a)))) (q (q (q (w 0x130c1cb83a90425 0x16945da86bd1286 0xa411982c50182 0x240bb83290746) (w 0x1c015812f02ce 0xc5400c8003014a 0x4400a800b06ae 0xe0008005001a)) (q (w 0x1b2c4a4853306fd 0x1c00780010e9a 0x1db400585970aca 0x2312004c2ab0d26) (w 0x13c2bd84c31376 0x1f0415c8943004a 0xca411981190b4a 0x5440d182e50012))) (q (q (w 0x39c46a816102ca 0x418a83570006 0x54052800b000e 0x4c008800d000a) (w 0x4400d80270032 0x46c14b81248007 0x2600581cb0b5a 0x3400a814f002d)) (q (w 0x3212007c0070006 0x1ca2009c7951002 0x1e5200bc7850672 0x4141bf87190506) (w 0x6616282c101ce 0x6e3978349008d 0x69400d83390025 0x2423580170032))))) (q (q (q (w 0xe8c11b8235058a 0x3c3b683570652 0x1a4c034867f0002 0x540bb80070556) (w 0x3400880050006 0xd5c00e83288013 0x14000817902ee 0x60018009001a)) (q (w 0x2044059806100a1 0x210423b81170be6 0x2a6c2de8089034a 0x14bc00180070de6) (w 0x3400080110c36 0x150016 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h55 h57 h59 h61 h80 h95 h97 h109 h111 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u62 := (R (R (R Z4064 u29 29) u93 93) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1103 82),Z2046,Z3437⟩,⟨Z328,(R (R (R Z1286 u81 81) u93 93) u121 121),Z2239,Z3759⟩,⟨Z533,Z1446,Z2594,Z3912⟩,⟨(R u80 Z816 80),(R u98 Z1838 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4077⟩⟩,⟨⟨(R u65 Z128 65),(R Z1155 u55 55),(R u109 Z2091 109),Z3536⟩,⟨Z349,Z1341,Z2265,Z3801⟩,⟨Z565,(R u63 Z1571 63),Z2655,Z3943⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R Z3094 u59 59),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1197,(R u98 Z2163 98),Z3587⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R u125 (R u109 Z2322 109) 125),Z3858⟩,⟨(R u109 Z651 109),(R u98 Z1736 98),(R Z2697 u114 114),Z3972⟩,⟨(R Z966 u81 81),(R Z1982 u55 55),(R u63 Z3236 63),(R Z966 u81 81)⟩⟩,⟨⟨Z300,Z1222,(R (R Z2217 u111 111) u123 123),Z3682⟩,⟨Z504,Z1421,(R u63 Z2390 63),Z3881⟩,⟨(R u80 Z751 80),(R Z1794 u97 97),(R (R (R Z2801 u114 114) u117 117) u126 126),Z4039⟩,⟨(R u82 Z1011 82),Z2020,Z3321,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1113 82),Z2054,Z3460⟩,⟨Z334,(R u18 Z1293 18),Z2243,Z3763⟩,⟨Z546,(R u62 Z1516 62),(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨(R u80 Z820 80),Z1850,Z2965,Z4110⟩⟩,⟨⟨Z158,(R Z1176 u95 95),(R (R Z2114 u97 97) u121 121),Z3543⟩,⟨(R Z378 u16 16),Z1355,Z2271,Z3826⟩,⟨(R Z590 u16 16),Z1607,(R Z2670 u50 50),Z3949⟩,⟨Z935,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z935⟩⟩,⟨⟨(R u65 Z233 65),Z1201,Z2175,Z3616⟩,⟨(R u65 Z440 65),Z1399,Z2342,Z3862⟩,⟨(R Z665 u93 93),Z1763,(R (R (R u53 Z2724 53) u55 55) u61 61),Z4017⟩,⟨(R u18 Z972 18),Z1988,(R u63 (R u62 Z3266 62) 63),(R u18 Z972 18)⟩⟩,⟨⟨Z306,Z1226,(R (R Z2222 u111 111) u123 123),Z3688⟩,⟨Z513,Z1426,(R u63 Z2402 63),Z3885⟩,⟨(R u80 Z804 80),(R u34 Z1800 34),(R Z2880 u55 55),(R (R Z4050 u29 29) u93 93)⟩,⟨(R u53 Z1039 53),Z2028,Z3328,(R u53 Z1039 53)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1120 82),Z2058,Z3467⟩,⟨Z341,(R u82 Z1316 82),Z2253,Z3787⟩,⟨Z554,Z1540,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3925⟩,⟨(R u80 Z824 80),(R u109 Z1880 109),Z3007,Z4120⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3559⟩,⟨(R u80 Z388 80),(R Z1367 u59 59),Z2275,Z3830⟩,⟨Z615,(R Z1631 u16 16),Z2679,Z3957⟩,⟨Z950,(R u98 Z1948 98),(R Z3123 u128 128),Z950⟩⟩,⟨⟨Z244,Z1210,(R Z2193 u59 59),Z3620⟩,⟨(R u65 Z449 65),Z1404,(R u62 Z2348 62),Z3868⟩,⟨Z688,Z1778,(R u53 Z2757 53),Z4023⟩,⟨(R u18 Z983 18),(R Z2006 u111 111),(R u63 Z3270 63),(R u18 Z983 18)⟩⟩,⟨⟨Z310,Z1232,Z2228,Z3716⟩,⟨Z519,Z1430,(R Z2460 u16 16),Z3897⟩,⟨(R u80 Z808 80),(R u34 Z1811 34),Z2897,(R (R Z4059 u29 29) u93 93)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2034,Z3337,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1135,Z2064,Z3495⟩,⟨Z345,(R u82 Z1325 82),Z2257,Z3793⟩,⟨Z558,(R (R Z1551 u93 93) u126 126),Z2647,Z3934⟩,⟨(R u80 Z829 80),(R u34 Z1906 34),Z3087,Z4139⟩⟩,⟨⟨(R u1 Z207 1),Z1190,(R u98 Z2154 98),Z3574⟩,⟨Z402,Z1381,(R u125 (R u109 Z2310 109) 125),Z3835⟩,⟨(R (R Z643 u29 29) u45 45),(R u80 Z1649 80),Z2690,(R (R Z3965 u29 29) u93 93)⟩,⟨Z961,Z1965,(R u62 (R Z3199 u61 61) 62),Z961⟩⟩,⟨⟨Z277,Z1215,Z2198,Z3641⟩,⟨Z460,Z1412,(R u109 Z2359 109),Z3876⟩,⟨(R Z745 u16 16),Z1789,(R u62 Z2767 62),Z4032⟩,⟨(R u82 Z998 82),Z2011,(R u63 Z3274 63),(R u82 Z998 82)⟩⟩,⟨⟨Z318,(R u57 Z1239 57),Z2232,Z3724⟩,⟨Z525,Z1438,(R u80 Z2476 80),Z3903⟩,⟨(R u80 Z812 80),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z4068⟩,⟨(R u18 Z1081 18),Z2042,Z3395,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1107 82),Z2047,Z3439⟩,⟨Z329,(R (R (R Z1287 u81 81) u93 93) u121 121),Z2240,Z3760⟩,⟨Z541,Z1500,Z2604,Z3914⟩,⟨(R u80 Z817 80),(R u98 Z1839 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4103⟩⟩,⟨⟨(R u65 Z129 65),Z1156,Z2094,Z3538⟩,⟨Z352,Z1343,Z2266,Z3803⟩,⟨Z585,(R u63 Z1572 63),Z2656,Z3944⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1932 98),(R Z3096 u59 59),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z226 65),Z1198,Z2166,Z3613⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R (R u109 Z2324 109) u111 111),Z3859⟩,⟨(R u109 Z653 109),(R u98 Z1739 98),(R Z2699 u114 114),Z3975⟩,⟨(R Z967 u81 81),(R Z1983 u55 55),(R u63 Z3246 63),(R Z967 u81 81)⟩⟩,⟨⟨Z302,Z1223,(R Z2218 u111 111),Z3683⟩,⟨(R Z509 u66 66),Z1423,(R u63 Z2392 63),Z3882⟩,⟨(R u80 Z752 80),(R Z1795 u97 97),(R (R (R Z2804 u114 114) u117 117) u126 126),Z4041⟩,⟨(R u82 Z1012 82),Z2021,Z3323,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1114 82),Z2055,Z3463⟩,⟨Z335,(R u18 Z1299 18),Z2247,Z3764⟩,⟨Z548,(R u62 Z1519 62),(R (R Z2620 u55 55) u59 59),Z3922⟩,⟨(R u80 Z821 80),Z1852,(R u62 (R u57 Z2966 57) 62),Z4112⟩⟩,⟨⟨Z159,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3545⟩,⟨(R Z379 u16 16),(R Z1364 u59 59),Z2272,Z3827⟩,⟨(R u80 Z597 80),Z1617,(R Z2671 u50 50),Z3950⟩,⟨Z937,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z937⟩⟩,⟨⟨(R u65 Z237 65),Z1202,Z2179,Z3617⟩,⟨(R u65 Z443 65),Z1400,(R u62 Z2343 62),Z3863⟩,⟨Z671,Z1765,(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z4018 u29 29) u93 93)⟩,⟨(R u18 Z974 18),Z1991,(R u63 (R u62 Z3267 62) 63),(R u18 Z974 18)⟩⟩,⟨⟨Z307,Z1228,Z2223,Z3692⟩,⟨Z515,Z1427,Z2435,Z3886⟩,⟨(R u80 Z805 80),(R u34 Z1801 34),(R Z2881 u55 55),(R (R Z4053 u29 29) u93 93)⟩,⟨(R (R Z1044 u17 17) u29 29),Z2029,Z3331,(R (R Z1044 u17 17) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1126,Z2059,Z3488⟩,⟨Z342,(R u82 Z1319 82),Z2254,Z3789⟩,⟨Z555,(R (R Z1548 u93 93) u126 126),(R (R Z2644 u113 113) u123 123),Z3928⟩,⟨(R u80 Z825 80),(R u109 Z1887 109),(R (R (R Z3013 u114 114) u121 121) u126 126),Z4122⟩⟩,⟨⟨Z194,Z1182,(R u98 Z2145 98),Z3560⟩,⟨Z395,Z1369,(R u109 Z2307 109),Z3831⟩,⟨Z618,(R Z1632 u16 16),Z2680,Z3959⟩,⟨Z951,(R u98 Z1949 98),(R u62 Z3196 62),Z951⟩⟩,⟨⟨Z247,Z1211,(R Z2194 u59 59),Z3632⟩,⟨(R u65 Z450 65),Z1406,(R u62 Z2349 62),Z3873⟩,⟨Z722,Z1779,(R u62 (R u53 Z2761 53) 62),Z4025⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),(R u63 Z3271 63),(R u18 Z985 18)⟩⟩,⟨⟨Z314,Z1233,Z2229,Z3719⟩,⟨Z520,Z1432,(R Z2461 u16 16),Z3900⟩,⟨(R u80 Z809 80),(R u34 Z1813 34),Z2898,(R (R Z4061 u29 29) u93 93)⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z2039,Z3339,(R (R (R Z1075 u81 81) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1151 u55 55),(R u57 Z2067 57),Z3496⟩,⟨Z346,(R u82 Z1329 82),Z2258,Z3794⟩,⟨Z559,(R u63 Z1560 63),Z2652,Z3936⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1910 34),Z3091,Z4154⟩⟩,⟨⟨(R u1 Z211 1),Z1191,(R u98 Z2157 98),Z3575⟩,⟨Z406,(R Z1388 u95 95),(R u125 (R u109 Z2319 109) 125),Z3837⟩,⟨Z645,(R (R Z1654 u95 95) u128 128),Z2691,Z3966⟩,⟨Z962,Z1969,(R u62 (R Z3200 u61 61) 62),Z962⟩⟩,⟨⟨Z281,Z1216,Z2200,Z3644⟩,⟨Z472,Z1413,(R u109 Z2362 109),Z3878⟩,⟨(R Z747 u16 16),Z1790,(R u62 Z2768 62),(R (R Z4034 u29 29) u93 93)⟩,⟨(R u82 Z1000 82),Z2013,Z3317,(R u82 Z1000 82)⟩⟩,⟨⟨Z320,(R u57 Z1251 57),Z2233,Z3726⟩,⟨Z529,Z1439,(R u80 Z2479 80),Z3906⟩,⟨(R u80 Z813 80),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z4070⟩,⟨(R u18 Z1087 18),Z2043,Z3399,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1108 82),Z2051,Z3445⟩,⟨Z330,Z1288,Z2241,Z3761⟩,⟨Z544,(R u62 Z1513 62),(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R u80 Z818 80),(R u98 Z1840 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4105⟩⟩,⟨⟨(R u65 Z130 65),Z1161,(R u109 Z2097 109),Z3540⟩,⟨Z353,Z1344,Z2268,Z3806⟩,⟨(R Z587 u16 16),(R u63 Z1573 63),Z2664,(R (R Z3945 u29 29) u93 93)⟩,⟨Z917,(R u98 Z1936 98),Z3111,Z917⟩⟩,⟨⟨(R u65 Z231 65),Z1199,Z2170,Z3614⟩,⟨(R u1 Z426 1),Z1394,Z2329,Z3860⟩,⟨(R u109 Z657 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3977⟩,⟨(R Z969 u81 81),(R Z1984 u55 55),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z969 u81 81)⟩⟩,⟨⟨Z304,Z1224,(R (R Z2219 u111 111) u123 123),Z3684⟩,⟨(R Z510 u66 66),Z1424,(R u63 Z2399 63),Z3883⟩,⟨(R u80 Z755 80),(R Z1796 u97 97),Z2859,Z4046⟩,⟨Z1023,Z2025,Z3325,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1115 82),Z2056,Z3464⟩,⟨Z336,(R u18 Z1303 18),Z2250,Z3784⟩,⟨Z550,(R u62 Z1520 62),Z2630,Z3923⟩,⟨(R u80 Z822 80),(R u53 Z1855 53),(R u62 Z2977 62),Z4115⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3546⟩,⟨Z386,(R Z1365 u59 59),Z2273,Z3828⟩,⟨(R u80 Z598 80),(R Z1629 u16 16),(R Z2673 u50 50),Z3952⟩,⟨(R Z938 u17 17),(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),(R Z938 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),Z1203,Z2181,Z3618⟩,⟨(R u65 Z446 65),Z1401,Z2344,Z3864⟩,⟨Z679,(R Z1768 u33 33),Z2753,Z4019⟩,⟨(R u18 Z981 18),Z1997,(R u63 (R u62 Z3268 62) 63),(R u18 Z981 18)⟩⟩,⟨⟨Z308,Z1229,Z2224,Z3697⟩,⟨Z517,Z1428,(R Z2458 u16 16),Z3895⟩,⟨(R u80 Z806 80),(R u34 Z1802 34),(R Z2883 u55 55),(R (R Z4054 u29 29) u93 93)⟩,⟨Z1052,Z2030,Z3333,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1129,Z2060,Z3489⟩,⟨Z343,(R u82 Z1322 82),Z2255,Z3791⟩,⟨Z556,(R (R Z1549 u93 93) u126 126),(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨(R u80 Z826 80),(R u109 Z1893 109),(R (R (R Z3016 u114 114) u121 121) u126 126),Z4135⟩⟩,⟨⟨(R u1 Z199 1),Z1184,(R u98 Z2151 98),Z3561⟩,⟨(R u80 Z397 80),Z1370,(R u125 (R u109 Z2308 109) 125),Z3832⟩,⟨Z619,(R u80 Z1644 80),Z2681,Z3963⟩,⟨Z952,Z1955,(R u62 Z3197 62),Z952⟩⟩,⟨⟨Z275,Z1212,(R Z2195 u59 59),Z3633⟩,⟨(R u65 Z452 65),Z1407,(R u109 Z2356 109),Z3874⟩,⟨Z724,Z1780,(R u62 (R u53 Z2762 53) 62),Z4028⟩,⟨(R u18 Z986 18),(R (R Z2009 u111 111) u119 119),(R u63 Z3272 63),(R u18 Z986 18)⟩⟩,⟨⟨Z315,Z1234,Z2230,Z3721⟩,⟨Z522,Z1433,Z2472,Z3901⟩,⟨(R u80 Z810 80),(R u98 Z1826 98),Z2904,(R (R Z4063 u29 29) u93 93)⟩,⟨Z1076,Z2040,Z3341,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1153 u55 55),(R u57 Z2080 57),Z3498⟩,⟨Z347,(R u82 Z1332 82),Z2259,Z3799⟩,⟨Z560,(R u63 Z1562 63),Z2653,Z3938⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R Z3092 u59 59),Z4156⟩⟩,⟨⟨(R u1 Z212 1),Z1192,(R u98 Z2160 98),Z3577⟩,⟨(R u1 Z411 1),(R (R Z1389 u95 95) u123 123),(R u109 Z2320 109),Z3840⟩,⟨Z646,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2693,Z3969⟩,⟨Z963,Z1971,(R u62 (R Z3201 u61 61) 62),Z963⟩⟩,⟨⟨(R Z295 u66 66),Z1217,Z2205,Z3651⟩,⟨Z489,Z1414,(R u109 Z2364 109),Z3879⟩,⟨(R Z748 u16 16),Z1791,Z2795,Z4035⟩,⟨(R u82 Z1007 82),Z2016,Z3318,(R u82 Z1007 82)⟩⟩,⟨⟨Z321,(R (R Z1256 u17 17) u29 29),Z2235,Z3756⟩,⟨Z530,Z1441,(R (R Z2482 u111 111) u128 128),Z3907⟩,⟨(R u80 Z814 80),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),Z4073⟩,⟨(R u18 Z1089 18),Z2044,Z3427,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),Z2053,Z3449⟩,⟨Z333,(R u18 Z1290 18),Z2242,Z3762⟩,⟨Z545,(R u62 Z1515 62),(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨(R u80 Z819 80),(R u98 Z1841 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4108⟩⟩,⟨⟨Z146,Z1167,(R u109 Z2103 109),Z3542⟩,⟨(R Z377 u16 16),Z1346,Z2269,Z3823⟩,⟨(R Z588 u16 16),Z1606,Z2665,Z3946⟩,⟨Z926,(R u98 Z1937 98),Z3117,Z926⟩⟩,⟨⟨(R u65 Z232 65),Z1200,Z2171,Z3615⟩,⟨(R u65 Z434 65),Z1395,(R u62 Z2341 62),Z3861⟩,⟨(R u109 Z659 109),Z1746,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3979⟩,⟨(R u18 Z971 18),Z1985,(R u63 (R u62 Z3265 62) 63),(R u18 Z971 18)⟩⟩,⟨⟨Z305,Z1225,(R (R Z2221 u111 111) u123 123),Z3686⟩,⟨Z512,Z1425,(R u63 Z2401 63),Z3884⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,Z2878,Z4048⟩,⟨(R u53 Z1027 53),Z2026,Z3327,(R u53 Z1027 53)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1119 82),Z2057,Z3465⟩,⟨Z340,(R u18 Z1305 18),Z2252,Z3786⟩,⟨Z551,Z1538,(R (R (R Z2641 u113 113) u119 119) u123 123),(R (R Z3924 u29 29) u93 93)⟩,⟨(R u80 Z823 80),(R u53 Z1868 53),(R u62 Z2978 62),Z4118⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3553⟩,⟨(R u80 Z387 80),(R Z1366 u59 59),Z2274,Z3829⟩,⟨(R u80 Z610 80),(R Z1630 u16 16),Z2678,Z3955⟩,⟨Z948,(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),Z948⟩⟩,⟨⟨(R u65 Z239 65),Z1208,(R Z2191 u59 59),Z3619⟩,⟨(R u65 Z447 65),Z1402,(R u62 Z2345 62),Z3866⟩,⟨Z681,Z1777,(R u62 (R u53 Z2755 53) 62),Z4022⟩,⟨(R u18 Z982 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3269 63),(R u18 Z982 18)⟩⟩,⟨⟨Z309,Z1231,Z2226,Z3703⟩,⟨Z518,Z1429,(R Z2459 u16 16),Z3896⟩,⟨(R u80 Z807 80),(R u34 Z1810 34),(R Z2884 u55 55),(R (R Z4056 u29 29) u93 93)⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2031,Z3335,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1130,Z2063,Z3493⟩,⟨Z344,(R u82 Z1323 82),Z2256,Z3792⟩,⟨Z557,(R (R Z1550 u93 93) u126 126),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3931⟩,⟨(R u80 Z828 80),(R (R Z1901 u97 97) u117 117),Z3071,Z4137⟩⟩,⟨⟨(R u1 Z205 1),Z1187,(R u98 Z2152 98),Z3572⟩,⟨(R u80 Z399 80),Z1375,(R u109 Z2309 109),Z3833⟩,⟨Z620,(R u80 Z1646 80),Z2682,Z3964⟩,⟨Z960,Z1958,(R u62 (R Z3198 u61 61) 62),Z960⟩⟩,⟨⟨Z276,Z1213,(R Z2196 u59 59),Z3639⟩,⟨Z455,Z1410,(R u109 Z2357 109),Z3875⟩,⟨Z735,Z1781,(R u53 Z2763 53),Z4030⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3273 63),(R u82 Z997 82)⟩⟩,⟨⟨Z317,Z1235,Z2231,Z3722⟩,⟨Z524,Z1437,(R u80 Z2474 80),(R (R Z3902 u29 29) u93 93)⟩,⟨(R u80 Z811 80),(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z4067⟩,⟨(R u18 Z1077 18),Z2041,Z3385,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1154 u55 55),(R (R Z2086 u33 33) u45 45),Z3517⟩,⟨Z348,Z1337,Z2261,Z3800⟩,⟨Z564,(R u63 Z1563 63),Z2654,Z3940⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),(R Z3093 u59 59),Z4163⟩⟩,⟨⟨(R u1 Z213 1),Z1196,(R u98 Z2161 98),Z3579⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),(R u125 (R u109 Z2321 109) 125),Z3854⟩,⟨(R u109 Z648 109),(R u98 Z1735 98),(R Z2696 u114 114),Z3970⟩,⟨(R Z964 u81 81),(R Z1979 u55 55),(R u63 Z3235 63),(R Z964 u81 81)⟩⟩,⟨⟨(R Z299 u66 66),Z1218,Z2211,Z3680⟩,⟨Z501,Z1418,(R u63 Z2388 63),Z3880⟩,⟨(R Z749 u16 16),Z1792,(R (R (R Z2800 u114 114) u117 117) u126 126),Z4038⟩,⟨(R u82 Z1009 82),Z2019,Z3319,(R u82 Z1009 82)⟩⟩,⟨⟨Z323,Z1264,Z2236,Z3758⟩,⟨Z531,Z1444,(R u57 (R u53 Z2499 53) 57),Z3909⟩,⟨(R u80 Z815 80),(R u98 Z1837 98),(R u57 Z2922 57),Z4075⟩,⟨(R u18 Z1094 18),Z2045,Z3434,(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
