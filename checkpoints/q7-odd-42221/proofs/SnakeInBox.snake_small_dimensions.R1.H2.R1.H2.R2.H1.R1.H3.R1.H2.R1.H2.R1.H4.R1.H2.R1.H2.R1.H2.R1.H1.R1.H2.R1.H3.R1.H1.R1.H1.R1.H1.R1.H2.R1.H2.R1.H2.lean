import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2455115 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737416605713) (lf 140202699612375) (lf 125354795368476)) (node (lf 14026940553) (lf 1564735) (lf 1957999) (lf 12482895930)) (node (lf 10330573011789929414664) (lf 114912455614661) (lf 3391773) (lf 15302656100)) (node (lf 11476983971) (lf 103367511432038939215151126) (lf 3342721) (lf 11476983971))) (node (node (lf 13221568645) (lf 169328347856916) (lf 15369789603) (lf 125355600674856)) (node (lf 46731190542357) (lf 140200551866543) (lf 974951) (lf 125357211287616)) (node (lf 10404368998033204142098) (lf 1925325) (lf 3244351) (lf 10404368998033204142098)) (node (lf 127004935774371) (lf 5973385241) (lf 1105999) (lf 127004935774371))) (node (node (lf 110510650499205) (lf 104465886920854) (lf 130857387704486) (lf 125355869110316)) (node (lf 117110136316053) (lf 12953526433) (lf 8657969217) (lf 1597552)) (node (lf 10805829783) (lf 1827023) (lf 3244363) (lf 10805829783)) (node (lf 101166412513416) (lf 6376087635) (lf 85772107743256) (lf 101166412513416))) (node (node (lf 1187975) (lf 12819325083) (lf 598057) (lf 126455917625396)) (node (lf 118207768879251) (lf 125908377215173) (lf 3326217) (lf 15435874383)) (node (lf 10625473221738958618640) (lf 14430134419) (lf 3457393) (lf 10625473221738958618640)) (node (lf 3288719399) (lf 123709890928845) (lf 10201464856) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 97318524526761) (lf 123710025212113) (lf 94569274638376)) (node (lf 7674638256168252833928) (lf 35738356211759) (lf 1076488969238724782) (lf 15033909306)) (node (lf 101715094462613) (lf 972891882211819716) (lf 3309863) (lf 126459138850916)) (node (lf 55528894275619) (lf 999917878962176198) (lf 10470088732) (lf 55528894275619))) (node (node (lf 188423) (lf 12349513876) (lf 8634112179769926238370) (lf 98967589650476)) (node (lf 29139004465157) (lf 7084410014100092207262) (lf 1056857) (lf 13423370312)) (node (lf 1286173) (lf 1053962173398220994) (lf 3408193) (lf 1286173)) (node (lf 127005875298467) (lf 119311441764505) (lf 14362001415) (lf 127005875298467))) (node (node (lf 110511187435657) (lf 106115288719513) (lf 7584145509) (lf 100067638165556)) (node (lf 6641530511650192507012) (lf 581699) (lf 3195139) (lf 116561655005256)) (node (lf 14966579355) (lf 114912724066449) (lf 3490133) (lf 14966579355)) (node (lf 58827831894059) (lf 14967070931) (lf 100065759117336) (lf 58827831894059))) (node (node (lf 1433735) (lf 12550840493) (lf 15906726115) (lf 105565330604086)) (node (lf 118209782145171) (lf 125908377182341) (lf 3260687) (lf 2080975)) (node (lf 123708011454623) (lf 12544200349672429731860) (lf 3375481) (lf 123708011454623)) (node (lf 12819243183) (lf 15101304989) (lf 98966515908636) (lf 12819243183)))) (node (node (node (lf 1597603) (lf 864788446912544912) (lf 1013431976714764496) (lf 105564391079976)) (node (lf 10403094675) (lf 11732412989545260630046) (lf 974931) (lf 17047175226)) (node (lf 88520954912905) (lf 972891882211819656) (lf 3391797) (lf 17047535718)) (node (lf 29140078338053) (lf 999917328870719638) (lf 12080021511) (lf 29140078338053))) (node (node (lf 1237127) (lf 11437512780695877238806) (lf 15839568098) (lf 11543273516)) (node (lf 99516071190675) (lf 1441187619047604256) (lf 1941725) (lf 14362001475)) (node (lf 10537361557) (lf 15906513101) (lf 3547567) (lf 10537361557)) (node (lf 8486322024707295297670) (lf 123709622493385) (lf 15301640199) (lf 8486322024707295297670))) (node (node (lf 918828891648401540) (lf 864792845495992472) (lf 843817) (lf 13087703092)) (node (lf 47830433718291) (lf 1728707) (lf 3285391) (lf 126457259802696)) (node (lf 1318945) (lf 1728595) (lf 3539287) (lf 1318945)) (node (lf 1053937981860438178) (lf 1810525) (lf 13087473688) (lf 1053937981860438178))) (node (node (lf 1140957193) (lf 1581237) (lf 1071986469458690218) (lf 116560447045686)) (node (lf 7896026205551489900678) (lf 1630279) (lf 3375385) (lf 126458065109076)) (node (lf 106113677861009) (lf 117112149942421) (lf 3473785) (lf 106113677861009)) (node (lf 16040452267) (lf 8265136760400524181660) (lf 10469531676) (lf 16040452267)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 1013431976446263456) (lf 13892911144)) (node (lf 29139004465171) (lf 140200686117039) (lf 679987) (lf 13893107776)) (node (lf 7969822186296669536392) (lf 876623) (lf 3359031) (lf 7969822186296669536392)) (node (lf 1368103) (lf 5973401673) (lf 12886007872) (lf 1368103))) (node (node (lf 22541666164741) (lf 104465954168998) (lf 1892455) (lf 13892943916)) (node (lf 86321931657349) (lf 1441222253865205792) (lf 17114710206) (lf 15302418532)) (node (lf 4228128799) (lf 647239) (lf 3227975) (lf 4228128799)) (node (lf 101716168335497) (lf 1008925627905540248) (lf 917511) (lf 101716168335497))) (node (node (lf 385055) (lf 11585104751532957909034) (lf 827433) (lf 116560312827956)) (node (lf 47832447049751) (lf 97926681079912863791333380) (lf 3449251) (lf 14228774996)) (node (lf 18143888220177) (lf 14430150867) (lf 3277151) (lf 18143888220177)) (node (lf 11068532859376786243596) (lf 123709890978005) (lf 117657945423896) (lf 11068532859376786243596))) (node (node (lf 5436088337) (lf 1482925) (lf 15906676941) (lf 126456051843126)) (node (lf 48929945346069) (lf 8486430125394151096454) (lf 3490073) (lf 125358687682646)) (node (lf 7084274890716363292816) (lf 990909030104334484) (lf 3219847) (lf 7084274890716363292816)) (node (lf 1450033) (lf 140202833862875) (lf 13892812828) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 62126769446957) (lf 140202699612319) (lf 126454307012636)) (node (lf 11879587985) (lf 35738356244535) (lf 140203773485287) (lf 13893058618)) (node (lf 10330573015638421454856) (lf 119310502125765) (lf 3178785) (lf 15436873830)) (node (lf 15235080355) (lf 103367511405016791359471638) (lf 10200743943) (lf 15235080355))) (node (node (lf 13221666949) (lf 1387137825643986964) (lf 15772475619) (lf 126455112319016)) (node (lf 29138736029701) (lf 140200551866527) (lf 974935) (lf 126456722931776)) (node (lf 837756402579759250) (lf 1794243) (lf 3277119) (lf 837756402579759250)) (node (lf 100617059377319) (lf 5973286937) (lf 1695879) (lf 100617059377319))) (node (node (lf 92919001325701) (lf 101717107974313) (lf 127008761233574) (lf 126455380754476)) (node (lf 117108525670533) (lf 12953460897) (lf 211114890494016) (lf 2080835)) (node (lf 12819112095) (lf 1958095) (lf 3260747) (lf 12819112095)) (node (lf 828759099802173576) (lf 104576584825608357357961242) (lf 92369177608216) (lf 828759099802173576))) (node (node (lf 1302673) (lf 104466155389082) (lf 1925227) (lf 12080513076)) (node (lf 100615985504407) (lf 117111478853765) (lf 3162383) (lf 917583)) (node (lf 123705863954589) (lf 14698569875) (lf 3482023) (lf 123705863954589)) (node (lf 4228259887) (lf 15101305045) (lf 17046896664) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 106114751783081) (lf 123710025212065) (lf 98967321215016)) (node (lf 1543675923) (lf 35738356211743) (lf 1144045712696787118) (lf 125356808634426)) (node (lf 119307280507029) (lf 7969930299079227113608) (lf 3457321) (lf 15301738596)) (node (lf 29140078370853) (lf 999917878962176150) (lf 11275395112) (lf 29140078370853))) (node (node (lf 319495) (lf 1499191) (lf 1876069) (lf 100067101294636)) (node (lf 46732801187861) (lf 9371810785588751483038) (lf 206716776923224) (lf 1597519)) (node (lf 51129237069837) (lf 6241755205) (lf 3440961) (lf 51129237069837)) (node (lf 127005875364007) (lf 123709622509769) (lf 14362402902) (lf 127005875364007))) (node (node (lf 110512261177481) (lf 101717107875993) (lf 843877) (lf 102266661453876)) (node (lf 7822230220957683957892) (lf 680003) (lf 3227907) (lf 117661166649416)) (node (lf 12819095703) (lf 123709085556881) (lf 3359063) (lf 12819095703)) (node (lf 102815948431523) (lf 14967070875) (lf 102264782405656) (lf 102815948431523))) (node (node (lf 1433759) (lf 1532085) (lf 15906726059) (lf 13087719478)) (node (lf 118209782210711) (lf 7822338331541218279556) (lf 3326223) (lf 117661971955796)) (node (lf 123705863938201) (lf 12544182333624451366932) (lf 3408249) (lf 123705863938201)) (node (lf 16040468655) (lf 14832804045) (lf 100066027552796) (lf 16040468655)))) (node (node (node (lf 873787397950718084) (lf 3691421747) (lf 8302034753247350751392) (lf 13087604776)) (node (lf 14161240211) (lf 106115691372719) (lf 974899) (lf 13087801408)) (node (lf 6789122479188201341064) (lf 972891882211803272) (lf 3424565) (lf 2080880)) (node (lf 55528894341157) (lf 1777753) (lf 12080701492) (lf 55528894341157))) (node (node (lf 1368199) (lf 105015777091735) (lf 15369781444) (lf 13087637548)) (node (lf 117108257235091) (lf 1441222253865320496) (lf 1933532) (lf 14362894422)) (node (lf 10805813397) (lf 14832738501) (lf 3178821) (lf 10805813397)) (node (lf 1384489) (lf 123709622493337) (lf 15301927012) (lf 1384489))) (node (node (lf 918828892453707908) (lf 864792845361676440) (lf 925797) (lf 109963242962996)) (node (lf 30238650343447) (lf 1859779) (lf 3293443) (lf 13422690376)) (node (lf 18144022470681) (lf 5839167571) (lf 3359067) (lf 18144022470681)) (node (lf 1053944579064430763) (lf 51133398294557) (lf 109961363914776) (lf 1053944579064430763))) (node (node (lf 2214731785) (lf 12953428125) (lf 1941613) (lf 117659958689846)) (node (lf 7896026205551422750854) (lf 98531217785703672605851654) (lf 3408153) (lf 14227996756)) (node (lf 123705863905425) (lf 990910679573217476) (lf 3506553) (lf 123705863905425)) (node (lf 12819226791) (lf 1826911) (lf 13087506460) (lf 12819226791)))) (node (node (node (lf 2483200005) (lf 3959873587) (lf 1013430876934635680) (lf 116559507521576)) (node (lf 46732801122323) (lf 140200686117023) (lf 13651140118577370775602) (lf 116561118134336)) (node (lf 7969822190145161576584) (lf 12175328519692063703106) (lf 3408183) (lf 7969822190145161576584)) (node (lf 88859811084653856798556166) (lf 5973401625) (lf 1105987) (lf 88859811084653856798556166))) (node (node (lf 40134926082057) (lf 104465954168982) (lf 6912794663) (lf 116559775957036)) (node (lf 117108525703317) (lf 12953575609) (lf 17114579134) (lf 15435874371)) (node (lf 4228112407) (lf 778319) (lf 3293511) (lf 4228112407)) (node (lf 828759099802173576) (lf 1794139) (lf 1106032) (lf 828759099802173576))) (node (node (lf 647199) (lf 11585104751532957909018) (lf 6778593321) (lf 117659824472116)) (node (lf 84022336846697872777953286) (lf 117111747322053) (lf 3514795) (lf 14362001487)) (node (lf 35736342732825) (lf 14698586323) (lf 3318163) (lf 35736342732825)) (node (lf 15906250925) (lf 15101305051) (lf 15033630744) (lf 15906250925))) (node (node (lf 9731940489) (lf 1482909) (lf 15906676909) (lf 12214730806)) (node (lf 48930482233367) (lf 8486466157489704943750) (lf 3522841) (lf 126458199326806)) (node (lf 1335331) (lf 990910679573102740) (lf 3416479) (lf 1335331)) (node (lf 35737416622125) (lf 140202833862871) (lf 116558702215196) (lf 35737416622125))))) (node (node (node (node (lf 1335429) (lf 62126769446953) (lf 140202699579551) (lf 10469900316)) (node (lf 14027071633) (lf 35738356244527) (lf 140203773485231) (lf 116560715481146)) (node (lf 10330573015638421438472) (lf 110514274869385) (lf 3178789) (lf 1835120)) (node (lf 124256223805603) (lf 103367511432038939215052822) (lf 10201653272) (lf 124256223805603))) (node (node (lf 1105927) (lf 169328347742228) (lf 15504007331) (lf 11275206696)) (node (lf 46730922074117) (lf 140200551833775) (lf 974903) (lf 12885819456)) (node (lf 981871590655615122) (lf 1925315) (lf 3350935) (lf 981871590655615122)) (node (lf 127005338443943) (lf 123709622509781) (lf 14227767303) (lf 127005338443943))) (node (node (lf 110512261111941) (lf 101717107974297) (lf 130857387475110) (lf 11543642156)) (node (lf 117110136348821) (lf 869299194036617376) (lf 3162371) (lf 2080963)) (node (lf 14966595743) (lf 1712209) (lf 3342667) (lf 14966595743)) (node (lf 101166882300040) (lf 14832853203) (lf 94568200896536) (lf 101166882300040))) (node (node (lf 1433745) (lf 12953542813) (lf 7181459499) (lf 17047126068)) (node (lf 118208171548823) (lf 125907571875973) (lf 3211535) (lf 1695856)) (node (lf 106113677910169) (lf 8043744303020015894674) (lf 3359091) (lf 106113677910169)) (node (lf 3154468903) (lf 123709890928797) (lf 92369446043676) (lf 3154468903)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 123710025179345) (lf 100066832859176)) (node (lf 1812127763) (lf 34638576148527) (lf 111225898279995991998988336) (lf 126456320278586)) (node (lf 88520954929289) (lf 936859236700815496) (lf 3391789) (lf 17047519332)) (node (lf 24741763391493) (lf 972895731106496662) (lf 11543085063) (lf 24741763391493))) (node (node (lf 581639) (lf 11437512784544503578662) (lf 130307497681093) (lf 102266124582956)) (node (lf 46732801122309) (lf 1581121) (lf 8255266875) (lf 14227767363)) (node (lf 10477894764999764770828) (lf 14027432133) (lf 3473729) (lf 10477894764999764770828)) (node (lf 6715398561535624495238) (lf 123709622509721) (lf 1835015) (lf 6715398561535624495238))) (node (node (lf 110512261243017) (lf 101716973658265) (lf 925799) (lf 105565196386356)) (node (lf 1237015) (lf 1614019) (lf 3252619) (lf 15034024008)) (node (lf 14966579351) (lf 123709085524113) (lf 3408215) (lf 14966579351)) (node (lf 102816082649251) (lf 14698569883) (lf 105563317338136) (lf 102816082649251))) (node (node (lf 927837191354318982) (lf 1532077) (lf 16040943843) (lf 109963377180726)) (node (lf 6715326495144419672198) (lf 8412634141899923931268) (lf 3162391) (lf 15034122324)) (node (lf 123705863938193) (lf 12544200349672429617172) (lf 3424633) (lf 123705863938193)) (node (lf 11745452199) (lf 121510330736797) (lf 102265050841116) (lf 11745452199)))) (node (node (node (lf 1089541) (lf 3959857203) (lf 1013431976714764448) (lf 109962437656616)) (node (lf 1220629) (lf 106115691372703) (lf 1007699) (lf 109964048269376)) (node (lf 7969714099905612644488) (lf 647245) (lf 3506485) (lf 7969714099905612644488)) (node (lf 55528894275589) (lf 5973401685) (lf 12214919222) (lf 55528894275589))) (node (node (lf 1630343) (lf 105015642742935) (lf 129757741859012) (lf 109962706092076)) (node (lf 117108525670547) (lf 1441222253865320480) (lf 140203773386943) (lf 1835203)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 3227973) (lf 8117288054694580748428)) (node (lf 2751766537) (lf 119311307448473) (lf 15435874311) (lf 2751766537))) (node (node (lf 253969) (lf 1531963) (lf 7584129065) (lf 12080242740)) (node (lf 47830836387863) (lf 1613893) (lf 3350935) (lf 17047289928)) (node (lf 35736342749213) (lf 6107603027) (lf 3244381) (lf 35736342749213)) (node (lf 1417261) (lf 51132995575837) (lf 10201194520) (lf 1417261))) (node (node (lf 3288473609) (lf 1581229) (lf 15906726117) (lf 15033876534)) (node (lf 1253401) (lf 127008023060679) (lf 3424537) (lf 17047388244)) (node (lf 123708011454617) (lf 990910679573217428) (lf 3539321) (lf 123708011454617)) (node (lf 16040452263) (lf 1576312102422429726) (lf 109961632350236) (lf 16040452263)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 15504023779) (lf 117659019165736)) (node (lf 15944596496389) (lf 105015911309487) (lf 1859795) (lf 117660629778496)) (node (lf 7969822190145161560200) (lf 1679555) (lf 3506487) (lf 7969822190145161560200)) (node (lf 96218610196643) (lf 5973385289) (lf 1597575) (lf 96218610196643))) (node (node (lf 79791760605864921497911300) (lf 101167352037526) (lf 131407143526599) (lf 117659287601196)) (node (lf 99516071190661) (lf 12953575601) (lf 140203706269886) (lf 15436636262)) (node (lf 6375858207) (lf 1712335) (lf 3162443) (lf 6375858207)) (node (lf 101166882300070) (lf 6376104027) (lf 2080775) (lf 101166882300070))) (node (node (lf 647215) (lf 11585104751532957843482) (lf 925769) (lf 15033860148)) (node (lf 84023517546408279781031942) (lf 125907840344261) (lf 3547567) (lf 1835087)) (node (lf 35736342732817) (lf 14295916691) (lf 3514795) (lf 35736342732817)) (node (lf 1433647) (lf 14832853205) (lf 125354526933016) (lf 1433647))) (node (node (lf 10805715081) (lf 1417373) (lf 15906480301) (lf 17047142454)) (node (lf 48930482233365) (lf 1646665) (lf 3195163) (lf 14362214486)) (node (lf 2617548835) (lf 1761367) (lf 3383707) (lf 2617548835)) (node (lf 62126769446959) (lf 123710025162911) (lf 117658213859356) (lf 62126769446959))))) (node (node (node (node (lf 1597573) (lf 62126769446929) (lf 9371950412022486253726) (lf 17046929436)) (node (lf 14027202705) (lf 35738356244511) (lf 140203773452463) (lf 117660227125306)) (node (lf 88520954929301) (lf 119311039013061) (lf 3211559) (lf 2080992)) (node (lf 29140078338083) (lf 122609976631495) (lf 10469212167) (lf 29140078338083))) (node (node (lf 73735) (lf 12416622741) (lf 15772442787) (lf 17047027752)) (node (lf 46732801155093) (lf 140200551833759) (lf 7986667575) (lf 17047224384)) (node (lf 981886983952621714) (lf 1925339) (lf 3375425) (lf 981886983952621714)) (node (lf 127005875314855) (lf 119311441764553) (lf 14228185172) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 106115288719529) (lf 1071983720075411622) (lf 17047060524)) (node (lf 117110136283269) (lf 565315) (lf 3187075) (lf 13422420040)) (node (lf 12819095707) (lf 123709085556937) (lf 3391829) (lf 12819095707)) (node (lf 58827831877675) (lf 14832853147) (lf 98966247473176) (lf 58827831877675))) (node (node (lf 1302663) (lf 1581243) (lf 16040960235) (lf 102266795671606)) (node (lf 118209782161559) (lf 125908377247941) (lf 3244303) (lf 2080847)) (node (lf 123705863954585) (lf 1744981) (lf 3252619) (lf 123705863954585)) (node (lf 11879702695) (lf 15101305037) (lf 94568469331996) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 123710025113761) (lf 102265856147496)) (node (lf 10134659219) (lf 34638576148511) (lf 1007735) (lf 12483166266)) (node (lf 101715094462601) (lf 972888033719779464) (lf 3375413) (lf 15435956326)) (node (lf 55528894308389) (lf 999917878962077846) (lf 11543830572) (lf 55528894308389))) (node (node (lf 1122439) (lf 11437512784544503578646) (lf 129757741859012) (lf 105564659515436)) (node (lf 86321931657363) (lf 70922862583841) (lf 8255135803) (lf 14228676692)) (node (lf 10805813403) (lf 14832771277) (lf 3522881) (lf 10805813403)) (node (lf 8486285992611741450374) (lf 119311441666201) (lf 1835143) (lf 8486285992611741450374))) (node (node (lf 7379382255801213173892) (lf 106115288604825) (lf 843849) (lf 12080144436)) (node (lf 30238247673875) (lf 1630403) (lf 3260675) (lf 125357748158536)) (node (lf 14966841503) (lf 941365585509941392) (lf 3490135) (lf 14966841503)) (node (lf 837765199746654370) (lf 999920078253867162) (lf 10201096216) (lf 837765199746654370))) (node (node (lf 1187857) (lf 1532061) (lf 16040943787) (lf 13893025846)) (node (lf 7895918115861830975622) (lf 8412670172895966150788) (lf 3277079) (lf 125358553464916)) (node (lf 123708011454621) (lf 119311307530437) (lf 3449251) (lf 123708011454621)) (node (lf 12819226795) (lf 14832803997) (lf 105563585773596) (lf 12819226795)))) (node (node (node (lf 2483101701) (lf 3557187619) (lf 1013431976714698912) (lf 11274936360)) (node (lf 29138736029715) (lf 140200686117047) (lf 1007667) (lf 12885549120)) (node (lf 7969822190145161576596) (lf 745551) (lf 3522869) (lf 7969822190145161576596)) (node (lf 88255274378863047984037892) (lf 48934106603545) (lf 12483354682) (lf 88255274378863047984037892))) (node (node (lf 1122313) (lf 855785096552431766) (lf 15839568068) (lf 11543371820)) (node (lf 117110136283283) (lf 11806492703664705503264) (lf 17114710238) (lf 15301640259)) (node (lf 2214846487) (lf 15906611405) (lf 3342661) (lf 2214846487)) (node (lf 10920688686960707141640) (lf 123709622395033) (lf 15436144742) (lf 10920688686960707141640))) (node (node (lf 647185) (lf 11584834533905444192282) (lf 827465) (lf 13893009460)) (node (lf 47832447000599) (lf 55531042054213) (lf 3416479) (lf 14227767375)) (node (lf 35736342749209) (lf 5704933395) (lf 3277149) (lf 35736342749209)) (node (lf 11068532859376786292772) (lf 1567303803656044572) (lf 116558433779736) (lf 11068532859376786292772))) (node (node (lf 3288604689) (lf 1581213) (lf 15906726061) (lf 125356540198966)) (node (lf 18143619768341) (lf 7896134315035445444742) (lf 3473689) (lf 15034138710)) (node (lf 123708011454609) (lf 972894631594852500) (lf 3187075) (lf 123708011454609)) (node (lf 16040583343) (lf 123710025195735) (lf 10469629980) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 169328347856932) (lf 15772459235) (lf 15033761832)) (node (lf 29139004497941) (lf 140200551866551) (lf 1851602) (lf 15033958464)) (node (lf 50031738724379) (lf 1794253) (lf 3359035) (lf 50031738724379)) (node (lf 100616656707747) (lf 48933972287513) (lf 13422878792) (lf 100616656707747))) (node (node (lf 92918464454789) (lf 855785096552431766) (lf 130857387704518) (lf 15033794604)) (node (lf 117108257235077) (lf 12953575585) (lf 140203706269886) (lf 917571)) (node (lf 10805829787) (lf 1695943) (lf 3195211) (lf 10805829787)) (node (lf 96768366002312) (lf 6241869851) (lf 2080903) (lf 96768366002312))) (node (node (lf 9961593105864873607174) (lf 12819325099) (lf 925737) (lf 125356405981236)) (node (lf 100615582834835) (lf 112713432342661) (lf 3178761) (lf 15301640271)) (node (lf 35736342700049) (lf 14698602707) (lf 3285391) (lf 35736342700049)) (node (lf 3288719403) (lf 121510733455517) (lf 126454038577176) (lf 3288719403))) (node (node (lf 11879456905) (lf 864793395117523100) (lf 1067481769849749676) (lf 13087752250)) (node (lf 10330573015638421454868) (lf 40136939708425) (lf 3244315) (lf 17047404630)) (node (lf 2885984291) (lf 103367511432038939215151174) (lf 3277185) (lf 2885984291)) (node (lf 35737416605737) (lf 140202833862815) (lf 15033663516) (lf 35737416605737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ea38ac2030565 0x1c3a38bc67708a6 0x1c2a38cc4530896 0x1c6e38c8709089a) (w 0x19ea38ec2e106e5 0x1b238fc679089a 0x14420b1c16d02c6 0x1c8e2b587218af6)) (q (w 0x12ca26cc4d90a25 0x194154451387c6 0xf9c194472580c6 0x15ec2a3472787b6) (w 0xa5c14f827e8e53 0x14be26e852e8e57 0xe42396c2130441 0x1334265472f86be))) (q (q (w 0x1392266c0010997 0x402f84c90af2 0x15b42b7852a8e63 0x146239ac2b50e67) (w 0x1ce629387378afa 0x15a239dc363093d 0x854110473d8e6e 0x136e26d85488e7f)) (q (w 0x1b22a4c2d506d5 0x87a3a0c16902ee 0x62c10f47438326 0x17c26a84ea8317) (w 0x138c2bb84de89ab 0x126a26fc05f007a 0x5cc036449b8aca 0x2cc1ae837489d7)))) (q (q (q (w 0x159626d85148167 0x13ce288857b09e5 0xd641c445118202 0x1d1e26e85168e8b) (w 0xca23a4c39b0d95 0x56c15c474b88f2 0x1d3e20e84408e9b 0xe322b6c56f0ad9)) (q (w 0xf8c1ba475186b2 0x12741b784328ea7 0x8f40a580ee86df 0x15e429f47558472) (w 0x14fe02f831b09ca 0x146628c857d09e1 0x109c24f475781fe 0x13b62bb84ec8eb3))) (q (q (w 0xfe425984750e95 0x1d6e12681c08e97 0x1d761db81750235 0x19fe33f85970025) (w 0x1d7e2d386d900d9 0x13043b0c3950955 0x1abe35780128ec7 0x14a221ac2dd0869)) (q (w 0x15ec28647658e42 0x13f62bc84fc8a1b 0xdaa3b3c2f50885 0x1dae1ca876986a6) (w 0xbba3b6c1750229 0xbbe188830f065a 0x1b23b7c35b06e9 0xa4c11b47718416))))) (q (q (q (q (w 0x1dd60a1806c8ee7 0x68c3b941e983d2 0xb34167830e8ee7 0x12e23bcc0130eef) (w 0x67c11e477b852e 0x1dfe17084328efb 0xe323c0c7330571 0x11ec259478385ea)) (q (w 0x1e1e0d381c08f0b 0x1e2619a83330965 0x5e23c5c2a70475 0x1e36208841b028a) (w 0x1e3e15c87650449 0x10c2280c57b0a01 0x1074217479188f6 0x1e562b2836a8f27))) (q (q (w 0x1b23cbc1a300d9 0x1c123ccc2990536 0xd1c20d479b8982 0x1e7e24e83748f3b) (w 0x1e861da80bb0229 0x4523d1c29f0475 0xfec25d47a582d6 0xa84151806c8f4f)) (q (w 0x1e063c084aa8f53 0x124426b854706d5 0x135e15c87810a52 0x1eae0fa81eb0385) (w 0x110a3d6c3530701 0x1ebe17a8783093a 0x1e0a3d8c215043d 0x14f418d47b381ce)))) (q (q (q (w 0xa5c25d44c7898e 0x1ed614c84b88a7b 0x18123dbc41f085d 0x1eee30187b9889a) (w 0x18043dec41d0efd 0xe542fd860508a6 0x102418447bf8f76 0xd643a282e106e6)) (q (w 0xff41b083888813 0xd34172806d0026 0x17040268311061e 0x69420485fb0742) (w 0x179420e84430342 0x1624229845f0c02 0xbd41c985f90be6 0x1f061af83888813))) (q (q (w 0x102430247c387ee 0x17fc3dd87bf0bfa 0x10fc24186068813 0x12ea3dfc7bb0846) (w 0x1c9c3a58415057e 0x12ac26085ef0f8b 0x69c24585eb094a 0x107421f844303ea)) (q (w 0x114c22f86010bca 0x17fc2fc85f30c0a 0x1eee3dd87bf0812 0x10743e3c4750861) (w 0x17bc30387c50f93 0x17f425184ab0982 0x1134300860305ea 0x17cc3dd860508a6)))))) (q (q (q (q (q (w 0x102620485ff0bf2 0xafc036834d082d 0x12dc25d84870536 0x11343b186030bde) (w 0x17cc2c4874b0c0a 0x128c1d885fb0bf2 0x17fc20483ab0bfa 0x1eee22986048e97)) (q (w 0x1c9c303874b0c02 0x1d2e2ff85f90be6 0x114c3008475085d 0xc0c17d84230c0a) (w 0x17cc2c4874b0f7e 0x17fc20483ab0bf2 0x1d2e17484328813 0x17d62fa845d0c09))) (q (q (w 0xd6424f44098812 0x1f1620e84328f7f 0x148a3e5c35b06f1 0x17c14884e90abe) (w 0x83c12782c48a47 0xf1c09247cd82e2 0x152e2be854a878f 0x1f2a3e7c0a70449)) (q (w 0x1c8c11047cb87ba 0x1d9e20e87668fa3 0x13aa3e9c0e70479 0x8417544eb82ce) (w 0x7042188433066a 0x107421840218e96 0x1f5e10a818a8fab 0x12ca3ecc2e50865)))) (q (q (q (w 0x13e2393c41f0e4e 0x13442a144f98aba 0x67c11c44d18636 0x43608681ba8a87) (w 0x12aa3edc4530e25 0x130438947d18fa2 0x1f7e053836a8fbb 0x1f86073824b0475)) (q (w 0x4123f1c4a10e21 0x8ea01dc39f0076 0x158c27b47e581ce 0x56c15a44f78a16) (w 0x15062a0831a8a17 0x8e23f3c4a50cf9 0x52409347e9834e 0x526272805e824f))) (q (q (w 0x13d226ec4dd09f5 0x129c11744e58ade 0x67c3aa44f581ae 0x15be24c836889f7) (w 0x13d23f5c49506d1 0xa0c10d82b10e72 0x1fbe026830e8fdb 0x12aa3f8c0a70209)) (q (w 0x7cc3ba47358e6a 0xf3a3bac23d0476 0x84c11847f387ba 0x41427982208feb) (w 0xc6e2a2831a8fef 0x151c055856f0fa1 0x1516255856b0af6 0x1fe6110856506d1))))) (q (q (q (q (w 0x127a3b9c2470ee5 0x159c29a47fb884a 0x1ff602581c28a6b 0x7420e5c1cb0309) (w 0x165c03647ff88de 0x124c24887f88b2f 0x200e02281c09003 0x20160d284870881)) (q (w 0x15a2403c3530705 0xd3420c48098a96 0xa94153806c9017 0x1dc61078770901b) (w 0x102e20583ff058a 0x1be20c5c2130315 0xa4c036480f872a 0xcbc1844293852a))) (q (q (w 0x1174368432f8666 0x37c0894333889a 0x8e407187969023 0x1cf425547978476) (w 0x128c25286728e7b 0x20561ca86f69027 0xe3a274c55f09d1 0x664116481785ea)) (q (w 0xc4017875c9033 0xd0419e84189037 0x3941fe838e903b 0x208624184b8903f) (w 0x138e27185770a05 0x17a281c39d0d99 0x119c25c44e389c6 0x2096026811c9047)))) (q (q (q (w 0xe3a2cbc6830b2d 0x32c089468381ce 0x240188003005e 0xc40198240904f) (w 0x151c2b782209053 0x15ac298857b0a2e 0x3ac11d45178aea 0xe541d085d881d7)) (q (w 0x426584fe8a63 0x15f424d44cb8242 0x13142bb85048937 0x6120cbc001032e) (w 0x20c0f444c58842 0x14162be851e83d3 0x116428fc45f0e15 0x132626480008a8f))) (q (q (w 0x17a2b7c45f0e09 0xbd43f744e989d2 0xd4c06b83808aef 0x1fbe17a843e8af7) (w 0x19ea415c3fb0829 0x1b2416c66d08ba 0x7c43ff482f869a 0xbe616782f88fff)) (q (w 0xbea17bc2cf05ed 0xd0420342fb859e 0x10a61698428880f 0xbb2245c3430915) (w 0xb441b242ed859a 0x205640a86ec86cb 0x6b20d8c0330361 0xd0c24441ad8066))))))) (q (q (q (q (q (q (w 0x6be01981ae8913 0x3b2078c03101e1 0xc407940ed8062 0x3be01880ee81e7) (w 0x13a19ec33d069d 0xb34175404f805e 0x37601480dc85d7 0xf2179c02d05e5)) (q (w 0xcec1fa403d804e 0xb6616382d8869f 0x36a015c02b0335 0x1343ad40db8052) (w 0xfd61ad87f28337 0x1c9a3adc4a30ec5 0xe843f8472785a6 0x15ee1cb857a8ec7))) (q (q (w 0xbba26fc02709bd 0x1c01042ef8eee 0x1dde12587968043 0x2205c3410815) (w 0x134c00044cf899e 0x17e273805e8003 0xf0e2be85530785 0x153a269c5630ac1)) (q (w 0x15e426444e78aba 0x14e62b385388993 0x14ea267c55f099d 0x156c000453b8ab6) (w 0x138629284e08003 0x4a169c2d30025 0xc7400942cd859a 0xb461688012863b)))) (q (q (q (w 0x4a192c3250025 0xc8c00942cf859e 0x149635580128647 0x4a2a7c6a90025) (w 0x184c00945538c66 0x157636280128ab7 0x4a2afc6b90025 0x1af400945618be6)) (q (w 0x159e35980128ac7 0x4a2bcc6510025 0x19ac009457d8d26 0x17462e880128be7) (w 0x4a309c6b50025 0x3c19440138d82 0x1e0038328801f 0xca2008c0110651))) (q (q (w 0xb2417943298b3a 0xcfc17c42c98672 0xbde19f82f685e7 0xb3a17cc33f05f5) (w 0x168429242cf806a 0xca62d1832885f7 0x154a19fc59f0a9d 0x162c2ad45258b1e)) (q (w 0x154e2df855c8a9f 0x15822adc5b30abd 0x16dc2b1455d8b12 0x15862d585668abf) (w 0x15e22b1c5a70d5d 0x16642be45678b26 0x15f62ca85f28af3 0x184a2c4c5850ba1))))) (q (q (q (q (w 0x16ec009459d8b5e 0x15ee253857a8027 0x8b22d1c00f0ac5 0x84c11745a78426) (w 0x1f8c0d485528ba3 0xcdc19a83788be7 0x85c10c84cc866f 0x18ce14f82628c27)) (q (w 0x19461cc83a30bb1 0x194632887490ba5 0x19ae2f183a30da9 0x174411087210a35) (w 0xe6c2b0451b8426 0x108c23846938b12 0x6e408b46a98906 0x66411880cd022a))) (q (q (w 0x8c6241843e8373 0x10cc218833505d5 0x1abe1f984ba8d57 0x1ace27a857b0502) (w 0x168a35ac7370a96 0x3c2ae45a38022 0x7fc15946b98022 0x1b0624e83888d7b)) (q (w 0x1b1600780110a49 0xd7c1b0801105a1 0x1d261c7838b006a 0x15e23cbc0a70441) (w 0x1fc6008800f000e 0x4400780070acd 0x1b1600386c48acf 0x14e602f85390591)))) (q (q (q (w 0x1fce25b81f70975 0x10fc22181f50915 0x13c62a584f0887f 0x44003800f0af9) (w 0x56c2ff466f8cde 0x20ce04780ee9063 0x20d611c823d0296 0x159a41bc4670911)) (q (w 0x159e23c84750cae 0x9e01480270201 0x1ae2080c27d0c09 0x1a643f84657800e) (w 0x168e00385a28d33 0x153a245c1f70915 0x18640038011001e 0x1ae6053873e8c33))) (q (q (w 0x1fc61aa83bd06d1 0x20e60ab82870569 0x47c1e987f10785 0x155c1eb411f86aa) (w 0xcac1b543c389a2 0xb4c24f432b86d2 0x9ec2f3455785a2 0x9ec2f747f184f2)) (q (w 0xcac1e1483b84e2 0x20fe2528648907b 0x1912420c27b0c09 0x1e9c36d484383fe) (w 0x131c14086dd0dce 0x75c09581c704b6 0x6d416c853303b2 0xcac1b481050072)))))) (q (q (q (q (q (w 0x143439484e5023e 0x124425182c70a0a 0x14a42958493091e 0xae43c084d70a4e) (w 0x11cc1d0815b1086 0x12cc22c864508c2 0x9e413d86050d4a 0x128c3d6412b84e2)) (q (w 0x7661d5882a838f 0x1c4c36987050dfa 0x198c10a87d10946 0x117c230812b0742) (w 0x29c42086628257 0x4ae22f812b0142 0x44003800f0025 0x1b9623c848f8dca))) (q (q (w 0x1a3a420c47d091d 0x1782095c12b08be 0x4ae095884388be 0x1bca2d1c6d90b45) (w 0x4ae09586d988be 0xc6a422c28f045d 0x125425684af0656 0x211e0af805e8637)) (q (w 0x127a424c2710c21 0x80c304484b86be 0x18741d58414909b 0x1e0430f84a307f2) (w 0x11e42f2861902b6 0x189c259827b08ea 0x1ccc159484f8742 0x2124101884e90a3)))) (q (q (q (w 0x188c20e87910c12 0x114c22686150c42 0x10ca427c62508ba 0x136c24887df05aa) (w 0xe8435c85150fa2 0x183c3058215014e 0xa5c3d34853883a 0x1884429862290ab)) (q (w 0x186c4278453089a 0x4ac312812b0b86 0x1adc2d8853e8257 0x2542a4484f8dbe) (w 0x214e14b823a8a93 0x14fa42bc3a30d91 0x211242cc5870be2 0x1c3a422c21b01a6))) (q (q (w 0x216e36986fd0ece 0x217636682f50ded 0xa3e147828d00bd 0x1da23a6c2050e99) (w 0xd843c14769872e 0x56c01d485f81d2 0x12741bb403b8142 0x21861fd874486ef)) (q (w 0xdde17083770865 0x882431c2450479 0x2740824865813e 0xfe420a409d8072) (w 0xffc41743d987b2 0xbb2417c4150836 0x21a61ba88678046 0x88a435c14101d9))))) (q (q (q (q (w 0x6040e847958f2a 0x5c00c879483a3 0x88e0ca8222802f 0x12e20e8c1ed03a1) (w 0x1ae23cac1f303ea 0x14b2436c2b50eca 0x11d4259452d89a6 0x21c620e844290df)) (q (w 0x1dfa439c41d093d 0x108424f48758842 0xe0427880fe90ef 0x2dc063867e90f3) (w 0x21f6053851a90f7 0x12ec25b81f70911 0x1ca42a6487f87f2 0x15361a9836906fe))) (q (q (w 0x127a440c3dd06e9 0xd641b948838846 0x221e066811a910b 0x1232444c35306fd) (w 0x1f5215bc2b70a5a 0x23c076452d88f6 0x222e1c68389029a 0x902446c4210d55)) (q (w 0x304114488f8352 0x224e00f81c09123 0x132430980970441 0x8f244ac14900be) (w 0x52c25d4897819a 0xe241c7836101da 0x14443cb489987f6 0xe5c06b8213014e)))) (q (q (q (w 0x226e071878a8a23 0x1daa44ec4530d1d 0x624266489f85ae 0x132404c82209143) (w 0x2660c481950c26 0x148a451c24b0fa5 0x124c255407580ea 0x14ac390856d0442)) (q (w 0x69c0df45238a52 0x1e1e1258786914b 0x8fa3dac4870f69 0xd0425b423f81c6) (w 0xca42ab43418686 0x3221a1c00f000e 0xf3a453c00f000e 0xd0a048c3630122))) (q (q (w 0xeb407643438022 0x15841fd83910712 0x3c00882d1059e 0xc439740ed8652) (w 0x1cbe1918561059e 0x195a222c2f50889 0x27c2eb45f98bf2 0x1fc0e046578156)) (q (w 0x6a411e407f837a 0x22ae1fc84ba9153 0x17a3a9c3a50ea5 0xdea0e4c5410392) (w 0x7122a0c0bb076a 0x51425d48ad8096 0x22be0368799058a 0x22c601780330385)))))))) (q (q (q (q (q (q (q (w 0xdd41b980b70599 0x22d617a830e9167 0x22de34d82030c75 0x22e634e82030c79) (w 0xfc245dc4810919 0x1140e243f1864e 0x70c0258292917b 0x8f2458c8b10472)) (q (w 0xb9418648bf834e 0xfc0e248c1808a 0x230e236849e807f 0x23160d182a50471) (w 0x231e0de807f0421 0x232601880330479 0x127a419c14d1065 0xc841f848cb86ca))) (q (q (w 0x233614f84b887e3 0x233e11e814b0471 0x3a61b080e90721 0x11021c8c00d09f5) (w 0x6c227dc4250342 0x71421981e7083a 0x1400f88930046 0xfe107803e8363)) (q (w 0xdd4011808f05a5 0xa7411c41e786e6 0x13c0e0429d8346 0x3ac036404f80fe) (w 0xd417b40eb8526 0x1d56464875485ef 0x3aa449c1a71161 0x3ae449820f0416)))) (q (q (q (w 0x21c2105c20f1159 0x1dc246420f834e 0xcb419e407980f2 0x440078552891b) (w 0x3cc08d48938dd2 0xad2456c063008e 0xa0c28d48b18506 0x234e05e822891a3)) (q (w 0x224a0dbc4f7036d 0xbca27bc6e9000e 0xd417c42f3806a 0x18e631c86c485f3) (w 0x1b92118c4230461 0x11dc42046c588ea 0x17ce2f987e68dcb 0x71a420c6e50c89))) (q (q (w 0x107421a41c7872a 0x219610a8864886b 0x1eca1c8c00b0721 0x200c01047b3875e) (w 0x1dd646487748043 0x2232401c5f710b1 0x12740f34859800a 0x3ae12380ea83cf)) (q (w 0x20ba08fc4af023d 0x2b400b481d903a 0x20be1a088ae802f 0x44a3a9c3590ea5) (w 0x12ca446c24f008e 0x1274217489387ba 0x22be3ca8240885f 0x8ba0e5c4250395))))) (q (q (q (q (w 0x138c0b045198a32 0xfec1d6841482c3 0x6140f782aa89c7 0xdea155c8cf0472) (w 0x2a430948d5865a 0x235e22082f88153 0x3fa0e5c1a10395 0x42411c44f389e6)) (q (w 0x1cb2084c1a9111e 0x4ec07f47658eca 0x23662a38624911f 0x236e467829d00d9) (w 0x1fb246ec213043d 0xe6c3c048df82b6 0x15b425548e182b6 0x239606f823c91c7))) (q (q (w 0x1ba2473c2450451 0x54409543418682 0x6b60c081ac8257 0x1cc2054c0a90449) (w 0x35c43e46e982fa 0x21f614182b28e63 0x1f7a474c4c10406 0x11ec31e42d785ae)) (q (w 0xb943c948eb8df2 0xe9e1d3871c91db 0x23be00480030191 0x13e20e8021009d) (w 0xdcc1ba878910cd 0xdcc011837490cf 0x1e5c2b282d691e3 0xd241894565873e)))) (q (q (q (w 0x22d2020c04105be 0x58a1a4c04505be 0xd0403641638682 0x1d061a0874080db) (w 0x1c9a275c34109d5 0xd043ba47278682 0x1dde1a087768eeb 0x1ea23ccc3410f31)) (q (w 0xd0440647a98682 0x7a61a081e8901b 0x42149c3410525 0xd043a440118682) (w 0x3e1a0800e8e93 0xd0a003c341000d 0xd0407643438682 0x229e1a088a681db))) (q (q (w 0x3aa3b8c3410ee1 0xd0446d40eb8682 0xe9e1ac83a68683 0x17ea45ac475086d) (w 0xb5a46dc63b04fa 0x9f431d42d7873e 0xc401a838c873f 0x23d622c870c91e7)) (q (w 0x1b5247bc45f0e25 0x23dc31348f988c2 0xd6c1ee871c91f7 0x23fe25186f691fb) (w 0x2406230845f0da5 0x240e20e87bf0ded 0xcfa482c56f0c3d 0xb8c1bd433f8022)))))) (q (q (q (q (q (w 0x23c09980c8920f 0x1d4c1c588f1082a 0xfec1ac83a507c6 0x242e25186fc9213) (w 0x19ec42d8235102d 0xfec3d382fd0e1e 0x128448585470756 0x241422f84a50946)) (q (w 0x242242dc90111f6 0x1874485c0f5043a 0x216c48288fb0946 0x21b41e8812a921b) (w 0x183c31284c11002 0x3d43d38281053e 0x1874252860d0c22 0x29c48288fb0946))) (q (q (w 0x216c486861b0742 0x216e23c84b28257 0x240c381486d87d6 0x157a481c4a30942) (w 0x24360078011000e 0x243e38084550e09 0x4416649039206 0x244e1948911801e)) (q (w 0x1bb2173c2e905ce 0x442ce42e99206 0x2002481c00f000e 0x240c23c84b307a2) (w 0x1dec25d84830802 0x1c0c37b8675052e 0x129425184a10256 0x1c1c17483a1014e)))) (q (q (q (w 0x11d447642e9921e 0xbd442f843f0be6 0x1bfc3f383ab0ece 0x23e43f1841d0946) (w 0x3c0088560887f 0xf9c42d45f3800e 0x22ac24185f290b7 0x204c37d82970ef6)) (q (w 0x19ba476c4a30942 0x19e420e84831096 0xfec3d384b7052e 0x1294250885b11da) (w 0x23d421fc43f11db 0x226247ac12b05d2 0x116437c48f985ea 0xeac20c490f8946))) (q (q (w 0x1d04036866d069a 0xa6433b859508b6 0xfec3d382970536 0x10fc47a84a5121e) (w 0x1e72174c2e90256 0x106a21fc3e10762 0xba430f48d591aa 0x187430682970f4e)) (q (w 0xba431384a3094a 0x114c367412b8256 0xa7c12042e988ba 0x1c2c22b86d291eb) (w 0x240a48ac2e9121f 0x1174366491787d6 0xa5c12382389233 0x2476409891b834e))))) (q (q (q (q (w 0x247e25084a30df5 0x117438087670d99 0x19d40d3870508a6 0x128409587030dee) (w 0x79a490c4a50946 0xe941ac849f084a 0x13da0f3c24107c6 0xc243e18467068e)) (q (w 0x11161d582f5088a 0x1b5416b87c50e19 0x1f7c16a84b3088a 0x200428a83d109b6) (w 0x1bd405383a10f2e 0x2484248849303ce 0x1bfc2df812b034e 0x217c43341e78946))) (q (q (w 0x23c44398425059a 0xe941ac87bf110a 0x1bfc2df892107c6 0x122c22049238946) (w 0xb5c386841d08ea 0xb5425984450daa 0x14541e884db0fbe 0x29c1d087971002)) (q (w 0x124c0f389230dea 0x4ac0d389210922 0x111a0f3c4a30dfe 0x105a222c4830846) (w 0x9f40b1847f0662 0x120c211844082c7 0x216c22986f8888f 0x22ac37e84830be6)))) (q (q (q (w 0x128c49087a70972 0xdcc3c485f28917 0x11041fc849d0846 0x22e2492c3e3096e) (w 0xd3415b817904fa 0x10542088151068a 0xec44928481096a 0x11cc1f1869d0502)) (q (w 0x117436542b78a26 0x1bf426082b7096b 0x3d410e89090d3a 0xade24584a31242) (w 0x1c5437c88eb0fa9 0xe84260852308a6 0x1a7437586fd014e 0x249624582810946))) (q (q (w 0xeac17a86c10885 0x17ec38a839e924f 0x24a622e86c8873f 0x1304009492b8de6) (w 0x24b600480030016 0xfec49387c51229 0xb540958921034e 0x1e5c28a84db0fbe)) (q (w 0x24ac24883a10926 0xadc49283fb124e 0x24840f3848b054e 0x215a0f3c12b034e) (w 0x242440942b78742 0x1f9c10e80f51242 0xeac47c448b83ce 0x23e616a87c490af))))))) (q (q (q (q (q (q (w 0x1e5c28a84db0fbe 0x19c41d084910926 0x24960f3848b094a 0x8c418483470cdd) (w 0x19b41d582f50f86 0xb54492867705ae 0x1e5c28a84db0fbe 0x129440986710742)) (q (w 0x124c0f387e70916 0x12220f3c9210922 0xe8440083d110de 0x1e9c37882a5014e) (w 0x3d410e8909096e 0x24843f1891f07f6 0x79c25084a50cf2 0x1f8c485891e8917))) (q (q (w 0x1c3a485c1e71242 0x54415a89258982 0x1b443d381d90502 0xf4426d852b05ae) (w 0x1e5c400851509b2 0x242c37880a70742 0x1284351848b0e12 0x124c0f3891f0fc6)) (q (w 0x13a0f3c9210922 0xb5e12381a701d6 0x1b5424884930ac9 0x16fc07582d70e1a) (w 0x1f8c07a84a30dfe 0x3ae09581e70fce 0x1bd43f389230fc5 0x159433b40eb81d6)))) (q (q (q (w 0x124c48488ed0ce2 0x215c336821d0922 0x1294075891d1236 0x3d4095892103ce) (w 0x247c42a86788257 0x128425280eb0256 0x22fa075c92103ce 0x124036412b8496)) (q (w 0x6ac071806c83cf 0x232440682390476 0x122e0cf81c085af 0x124e464880d0eed) (w 0x202a2b2c1a90885 0x92c249480189d6 0x3b242ac07f0927 0x442ad40ed800e))) (q (q (w 0xaca476c007001e 0x1622485c28903fa 0x100425b491b801e 0x248607585da923b) (w 0x5960b8816500d9 0x189a491c40500d9 0x1f9c073845f0256 0x3ac2f184a30dfe)) (q (w 0x24be229870c9257 0x210a495c92b0e25 0x104003484381d6 0x6a420282d100da) (w 0x8c41af80330356 0x1ecc42f8767102e 0x1bf2020c0e705ea 0x1d22202c4a308be))))) (q (q (q (q (w 0x13ac27183e7000e 0xe2c1c7835f006a 0xf9c337474987f6 0x39c27584e307b6) (w 0x120c24387490062 0x129420283fb096e 0x10162b788431256 0x1ece24382a5097d)) (q (w 0xfec25b84830e91 0x118436547498f66 0x3ac2ec88ff076e 0x24023d9c4050946) (w 0x1ecc2028921075e 0xeac23085d29087 0x10143d98843075a 0x4448d440581d6))) (q (q (w 0x1343c347b3800e 0x1061d780409087 0x39c09584050c3d 0x1f02095c92111fe) (w 0xc44196866f0802 0xbd402685770462 0x248c25d466f875e 0x129409586748f83)) (q (w 0xfec1d687488257 0x3ac2e1861d01ce 0x4ac202892b0946 0x176442184b48e93) (w 0x1bf4251874901d6 0x11742e944b58946 0x24ac1fd89271087 0x1d240d3812b096a)))) (q (q (q (w 0x228c07585e101d6 0x4ae3a481a7096a 0x19bc25ac45d0cd9 0x3ac2e484050c1a) (w 0x1294095892b1026 0x4ae252812b0cf6 0x1e9c0fb88011019 0xeb41c78035096e)) (q (w 0xe3c17983fb01ce 0x1c0c202c3fb075a 0x1f8c2ef867901ce 0x1284252812b123e) (w 0x31c2ab40eb81d6 0x10942b2412b816e 0x69c21282aa8acb 0x2a410f466d8486))) (q (q (w 0xb440385a88153 0xce429c466f8052 0x14ee29d85088a73 0x71a3a4c89d0d15) (w 0x7fc15c4801819a 0x79e01781e690bf 0x12aa44ec5230565 0x228e0e388099012)) (q (w 0x46408b807d0ee9 0xf341b2411781ce 0x23fe1368628879b 0x37c08d80850ee9) (w 0xc4418782e50ef2 0x246e026824b0916 0x612490c02f0231 0x150c21082ab04be)))))) (q (q (q (q (q (w 0x64c11242ab833e 0x249e10187809247 0x1cb2495c6bd0fe1 0xf7448b49318156) (w 0x24ce3b282b4922f 0x24d613d827d0c51 0x88a49bc0e5071d 0x13408a4223815a)) (q (w 0x1f1e20f87c69273 0x52402f80990151 0x2a643488848133 0x2202434c24d1121) (w 0x2c4114488186b6 0x24f60d081be9277 0x1ba249fc1550131 0xad42d3807703c2))) (q (q (w 0x2f42a940778566 0x22c03b46e98162 0x173a03bc01b0ba2 0xb2c16386ad0fbe) (w 0xb2e20f8430858f 0xd561aa83570241 0x1a621abc0390209 0x20f43f547df88fa)) (q (w 0x29605283568fd7 0xda21abc15f0291 0x1a0a41ec353072a 0x234c2ab4941875a) (w 0xedc4054943884a 0x184e00e86129017 0xcfa423c157108d 0x18e219fc00f000e)))) (q (q (q (w 0x7f449f494588f2 0x1d1c15982b5040e 0x84c3cb493f8a5e 0x55e0ab8356928f) (w 0x1e421abc4690851 0x12aa214c47b0e4e 0x12543f547278742 0x25260af87808fd7)) (q (w 0x3fa4a5c0cd100d 0x1cd24a6c15b0142 0x57415c473582b6 0x864110494f840e) (w 0x23fa04dc09b12a3 0x11c0dd48ff84d6 0x255622f85c292a7 0x245a0d6c1ed0359))) (q (q (w 0xeb440f41ed87c6 0x169e07585a6903f 0x22322e8c0eb0ba1 0x934469417182e2) (w 0xb60168538911b 0x234229cc1731015 0x129c398480b81d6 0x15de1d785768e63)) (q (w 0x1f42468c3e111a9 0x3ac28d47d181d6 0xd0646483408a37 0x23822a2c0eb0a89) (w 0x3ac39a48d58946 0x58e1f4816291c3 0x179a48bc24d1285 0xf324a1c26f04da))))) (q (q (q (q (w 0x14644a640938126 0x1466121823a879b 0x1fa245fc243117d 0x1c543f849578486) (w 0x1d3442682b892b3 0x69c120474d82b6 0x31c05b8588909b 0x2fe05f890692b7)) (q (w 0x241e06380b70025 0x24ca459c8f11165 0x146a499c15b013e 0x1ec09a495d813e) (w 0x63e0c787b080f7 0x22ca4afc0950e59 0x244a4b0c49d084a 0x244e478837305b6))) (q (q (w 0x10cc1bb84210255 0x9143f2496385c2 0xdac24c87d092cb 0x2400185888933) (w 0x198417a865a92cf 0x2b40c8822492d3 0x184e30987ce8323 0x7423e7c4a31145)) (q (w 0x16a429f41d188de 0x255c482453f8d62 0x1ac625584a10e06 0x2222451c4a50955) (w 0x22ba404c4a31012 0xffc3e7806d019a 0x1872457c4bb07e6 0x247c37e895708be)))) (q (q (q (w 0x35c279496b8946 0x29c4a3839709e7 0x14fe36d853e92db 0x25be09c813b10f1) (w 0x197c3298969041d 0x114c22e86610c16 0x25c63ad844d08be 0x25ba447c139111d)) (q (w 0x94c3d1413d827a 0x13c40134973909a 0x9e1cb837d0cde 0x1a22278c45f0c3d) (w 0xa0413586870f4e 0x196c3d3865c8cdf 0x19d2337c2810cde 0x1e6c35849758f4e))) (q (q (w 0x25407f84f90ae6 0x146412180cd0452 0x1e9c38245198f4e 0x23e438b45738502) (w 0x130410184d70e3e 0x1e9c28c84f089af 0x20c228cc28112ea 0xa0c2b9851904f6)) (q (w 0x1e9c32e82810f4e 0x22e228cc66f0502 0x56c4b5878104f2 0x1bf4260827b0bfa) (w 0xab428c865b0ce6 0xe8433782830502 0x60c00688ca8a33 0x81c3c04573835e))))))))) (q (q (q (q (q (q (q (q (w 0xd92337c4c102be 0x340c1849f0792 0x13744a646b1835e 0x35c2bd85ed0aa2) (w 0x18aa38bc3970506 0x56c050827909ae 0x9ac38b85eb0cf6 0xe5c14084bb07e6)) (q (w 0x7c424444d784f6 0xa0c34441f188de 0x216c1a1446f8cea 0x5ec0d788210a8e) (w 0x6be25c81f51156 0x27401c818d036d 0xa140a481af0992 0x181434786450c4a))) (q (q (w 0x66414086bf0dc6 0x1914312815b03fe 0x7d4036806f0c0a 0x34411d82410486) (w 0xffc01480cd0276 0x12e413c84bb04d6 0x28420440298502 0xabc2a588790ad2)) (q (w 0xfcc01487cf0f5a 0x128c1cb83530976 0x1ac2014c2811052 0xe611d82410486) (w 0x1802014c0290e09 0xd0c2f2885b08aa 0xe412188210e9a 0x9e43e780cd0476)))) (q (q (q (w 0x12ec45783f300ca 0xe5c1be83671156 0x15d429784c11052 0x9e431f40398eb6) (w 0xe441887810406 0x135c13d80290982 0xa61cb82810946 0x159c32f84530cc5)) (q (w 0xe645583e90966 0xbfc00c845f09bd 0x1ca40f181050ed6 0x15ac40488d509ba) (w 0x1d6c260866f0aea 0xe5c050896f02b6 0x17a433184a306a6 0xa0425d83f30072))) (q (q (w 0x197428c80290caa 0x1d8a014c5190052 0x78c26e888f00ea 0x1f4201cc575042a) (w 0xa043d380a70f36 0x1e9c33a80290426 0xe415c40758502 0x3ac25587d10a46)) (q (w 0xa43cd8039814e 0xa043d386dd0b5a 0x1bf203ac0750456 0x84c3e8809d8982) (w 0x27401c40d1814e 0x1b6c2d4802901a2 0x9bc344407580ea 0x29c41887d1042a))))) (q (q (q (q (w 0xe8403a82af0052 0x8541378686813b 0x2743d385fd0fa2 0xe8403a815b055e) (w 0x1d601480a70502 0x18cc04988c30911 0x94c0d1826d03a2 0x24e4b987a311ea)) (q (w 0x276186840d061d 0xe419c833b1011 0x3ac0538027072e 0xd9c04940d192da) (w 0x274369409386fa 0x1da417882ff05aa 0x152c26d80371112 0x85428785150fee))) (q (q (w 0x1e6c049868f0d72 0x12e41f98879019a 0x344260867b0976 0xa0415680f512da) (w 0xa405380eb043a 0x24e03a839706a6 0x8542f5826f0ccd 0x1d41cb87d10426)) (q (w 0xabc0ad8029014e 0x22d438d409d8126 0x94c0d384b90912 0x1f3c066823b0482) (w 0xa441eb81dd077a 0xb5430985210aaa 0x1ca416384990656 0x15d42b585170e8e)))) (q (q (q (w 0x8ac3e884ab042a 0x24c0ad82af013a 0xd4c1cb8027027a 0xd9c15680f500ea) (w 0x29c075821d0502 0x11e43c940278052 0x1f418940298f12 0x9fa049c17900eb)) (q (w 0x12ca04ec4b307d2 0x1f42068c3e708fa 0x84c05083a10fba 0x9bc303826b0cca) (w 0x9c33e82830d22 0x4f626089268277 0x6361d080270e26 0x6343f1895711f5))) (q (q (w 0x56c09d82790c8e 0x9c13d86070502 0x63415787d0835f 0x9f43488647042a) (w 0x29c075860704de 0xe20c6c0270742 0x16f40c6815b0fba 0x199409d822b0dce)) (q (w 0x9e01383a1035e 0x253201cc27b0c0d 0x14aa09dc0cd09ca 0x215c416418d91c6) (w 0x6be25584a10cf2 0x4841aa83bf06d1 0x135427e831b04b6 0x3dc0f0815f02ae)))))) (q (q (q (q (q (w 0x211415a82b3019e 0x14bc394822f045a 0x15d42b587370a0a 0xe8401388a30ad2) (w 0x162a067c21b094a 0x1af207bc8c90486 0xa7c11c4157831a 0x19843988678831b)) (q (w 0x74620184ba836f 0x9c30284c112b1 0x9ec20485750a5e 0x78e23a834283c3) (w 0x1c2a0fac1430551 0xcc419e42418d8a 0xa4620b872504a7 0x192433184c1019d))) (q (q (w 0x192c32785910caa 0x33e0f085e904de 0xacc295856d12e1 0x33c33182030982) (w 0x7842f48027126a 0xfec0ec8290819f 0x84c3e841e18f4e 0x84c10a86668523)) (q (w 0x12dc0fb82a8855f 0xfec0f08143058f 0x1cc437e41e18f4e 0x12cc0f082ff8cf6) (w 0x1022186c3e904de 0xc6e2f589470e46 0xab4013830d0e09 0x1c9a186c605019e)))) (q (q (q (w 0x216c0f143558982 0x1c842b5835483c7 0x9bc157879706ab 0x33c186831b01d6) (w 0xc6e35c868e861b 0x1b14244841d1095 0x12dc23387a7054a 0xda61f484b307f6)) (q (w 0x119c1b485bb02c5 0x1e9c1fd82a5096e 0x1faa0b1c3e90966 0xf0a1b4c4ad095e) (w 0x96412d8465077e 0xd4c19583690936 0x1bf410a83a1107a 0x58c35f86e30d1e))) (q (q (w 0x141413780a701d6 0xc6c287851509b6 0x9bc18680cf004e 0x1304101889c82c7) (w 0x29c013862d0742 0xc361aa86b884b7 0x9bc13e816304b6 0x18140b1c0cf01d6)) (q (w 0x80c4a185ec84b7 0x13043e8889d042a 0x96c05380270742 0x1c140b1c0cf02c6) (w 0x3ac186868884b7 0x58c067826f04b6 0x19d2067c1630bfe 0x1ccc39341638522))))) (q (q (q (q (w 0xf3a12dc027056a 0xa461ed835f04c2 0x198c1a882130ff1 0x12cc13583d1093e) (w 0x2452186c46708da 0x215c14880ed10b6 0xdf4151830d0912 0x1e9c1fd84b703ee)) (q (w 0x10bc38d42918cf6 0x226420c838b0602 0x113c23386d30756 0x7dc07a870f0912) (w 0xc363d383fb096e 0x123a0f0c1e10965 0x120c0f083e707b6 0x7d4154814b061a))) (q (q (w 0x1e9c25b81f70522 0x28415680f507f6 0x1a3a148c3a1019e 0x35c1e6821b04d6) (w 0x19ec17f86fd0cc6 0x9c1d082911026 0x15b40d74291819e 0xad412d852b094a)) (q (w 0x9c07a83a10982 0x6be067829102b6 0x6bc260881304b5 0x6be067815b0522) (w 0x119c23684310e35 0xa941fd84b70912 0x90c0dd42918f4e 0x1b4c22d8625034e)))) (q (q (q (w 0x1cac1d581e900fa 0xd2c3858411082e 0xfec42d83e701a2 0xbfe3d385bb101a) (w 0x48c074843d1095 0x123c1ed835f079e 0xa7c148848305fe 0xfec3d384b7054e)) (q (w 0x1c6a074c0cf0252 0x1c64120429190b6 0xa9441b42ff87f2 0xbfe17f84bb096e) (w 0xf6c24782cb0e35 0xa4614882ff0966 0xbfe42688bf0e55 0x8cc0f4807d0385))) (q (q (w 0xfcc25d8417101a 0x69c17f80cd10f2 0x344259833111b2 0x56c094885b07ce) (w 0x16ec1d080cf0142 0x3a437e84a306a6 0x123a03ec1af0522 0x23620e1c8ab1042)) (q (w 0x1b9436280cd05fe 0x128c1f983f910f2 0x14d40e481d683d3 0x29406a82d9036a) (w 0xcac4a681050076 0x143439484e50ed2 0x7fc15885290a56 0xd8c07782ff0c4a))))))) (q (q (q (q (q (q (w 0x11fc215841d093e 0x4a401380f50c8a 0xe8406780a102b6 0xd4c37185b90d7e) (w 0xa7c34782a70dfa 0x11cc2dd880d00de 0x236201dc48f0776 0x8543fb8037114a)) (q (w 0x9e43c281db0cc6 0x7a425b84670076 0x2840ad81290966 0x1bf41a980cf0742) (w 0x70c14f868f01d2 0xee0d7829100fa 0x12dc17883f30a99 0xf6c24784830462))) (q (q (w 0xa4403e803b07a2 0xe8407486fd0946 0xee0d780cf0142 0x1c406e808d0259) (w 0x13b4270803d00aa 0x114c16c85330a6e 0x2534082801908ba 0x1ca4272836b0656)) (q (w 0x14ac24884a30a02 0x117c15a825b0a52 0x8ac01d83a10982 0x2840ad8027035e) (w 0xee3828019819e 0x25340d38243112d 0x13c432e87030cea 0x14ac25084a509ca)))) (q (q (q (w 0x130447082b504b6 0x9c00c83a10076 0x1bea00cc0cf02b6 0x13043e8403b836e) (w 0x20342cb85bb042a 0xf614f82a5054e 0xe202ac3c9080d 0x643f3825b02b6)) (q (w 0x14ac09d88be8073 0x56c12d82b50fc6 0x9c01c827b0c0e 0x643ee80190742) (w 0x1a4201cc01911f6 0x1f44303821504de 0x29c1d0802711c2 0x1f7400c80390cca))) (q (q (w 0x10041c540198032 0x654450402786be 0xad439c85d08073 0x1f6279872c80e3) (w 0xe0c1c283c1069d 0x2961d28860811b 0x2372067c7371031 0xec44b140d58326)) (q (w 0x3a600c86f281bb 0x1cb2077c08502f1 0xe94415412d813e 0x65616e83428277) (w 0x4d609a81270829 0x4ec208814101dd 0xe941fd83590716 0x86c14184f481df))))) (q (q (q (q (w 0xad407c87648277 0x3f428d407180e2 0x1912038c07101f6 0xf7c1e740f988be) (w 0x90c11440fb86b6 0x6d60188920835f 0xe041bf80d90059 0x6de1f1837281b3)) (q (w 0x70e18f832708fd 0x72612f81ef039d 0x11d423c835b114d 0xec4289871d06f6) (w 0x1a9a0e7c2e107c6 0x1f2c09883f507f2 0x11e423d869904fe 0x1a7c10e851308ea))) (q (q (w 0x76e10a874283af 0x58610381fd02c1 0x156208814500a9 0x1f7a0a2c1d30309) (w 0x6c44a41e988ee 0x81e440834283df 0x3c16682d106e5 0x8ce1948011000e)) (q (w 0x1c3212dc0d71015 0x59c09142918fb6 0xf641fa80910192 0x9b413e829107f2) (w 0xc7c289847f04f2 0xd6c38e88f1064e 0x24ba158c3e30762 0xb7638985bf01ba)))) (q (q (q (w 0x190217fc2710d4d 0x163c06e830d88a6 0x1e3206ec2791082 0x74c1198065068e) (w 0xc6e1f183b108d6 0xd3e24e84271225 0x1e741a380750f19 0x103c04940758f12)) (q (w 0x12e425b881d029e 0x2c1d883e30f2a 0xd541b8849e86ab 0x61403a823308ce) (w 0xec41f18513069e 0x117c07b855680eb 0x158410188df0afa 0x21ec4ad855d0af2))) (q (q (w 0x37418d80750026 0x9c413c826b01de 0x31c05b82dd0a26 0xac41f180c1018a) (w 0x164c349803c80eb 0x119c25c880d0016 0x106c21f834d0466 0xec409980c3016a)) (q (w 0x20cc25d403d812a 0xf413f872b0f46 0x1e741a38092818b 0xffc23382330f12) (w 0xf8c1d884bb0972 0x11a424f40938a26 0x37616d83710466 0x3be1d8840f0625)))))) (q (q (q (q (q (w 0x1b4077834d0821 0x324001801f103a 0xa8406e837306ba 0x144c1d880930546) (w 0xc9206ec26f07c6 0xaa40348795030a 0x1c6a077c46b08d2 0x11d407782a39042)) (q (w 0x105421f83ff0466 0x9fc09980c3016a 0x144c1d880c501ba 0x2d60ea890907c6) (w 0x216c17088b50465 0x2d435284530d42 0x18ba05ac3b107c6 0x11dc11940c383d2))) (q (q (w 0x18aa068c3e301a2 0x130406287d10426 0x171431e86290736 0x25405a88410186) (w 0xec428980d107c6 0x1cac04940b59212 0x3441f18251007a 0x2d448483b10a26)) (q (w 0x73c13781d6807b 0x193422986a105c2 0x8ca01ec03d0d4a 0xaec21f84b908ce) (w 0x144c01e83b10582 0x208c289409387c6 0xc2c3da82f8816b 0x324001801f105e)))) (q (q (q (w 0xdcc161817706ba 0xec43c4879d068e 0x7e13b890907c6 0xa6415f88ef1039) (w 0x24c00f8233016a 0xf8c1d8803d04ee 0x206c3cc84b8803f 0x5d41f1841b069a)) (q (w 0xaec25c403d8762 0x10fc1198467007a 0xf8c1d8851302ea 0x112422285b6807b) (w 0x16ec01985b311ae 0x106c1a688230f52 0x24e233846909c6 0x16ec05ac4530b65))) (q (q (w 0x24c0b988230f52 0x444189409388ea 0x8cc3c4879d068e 0x2ec01e827f0126) (w 0xec428980d1003e 0x221402a401f87c6 0x1e243ce834706e6 0xa4201ec3e30762)) (q (w 0x144c01e823308ea 0xac403a801f07c6 0x11e4119401f8762 0xb84148403d88ea) (w 0xec400f83e306f6 0x188422988d880ab 0x8c422082cf0342 0x1e7c03ac5470e36))))) (q (q (q (q (w 0x119c17182e106ba 0xdec16d82070a26 0x1541f183b106ea 0x35c4ae401f803e) (w 0xb8c16d891080ab 0x41c047886a8127 0x3163a0881c8187 0x3261b080e10719)) (q (w 0x1c1a068c3cb024d 0xd7c1c487c30802 0x38602681c081bb 0x2542077c3951011) (w 0xb6c2a04107812e 0x7c199411187da 0x73e38781278e06 0x75e1f9802d0709))) (q (q (w 0x92c0cf89530925 0xde419b82ec83d3 0x11d443f890c840f 0xf8c119c85b0966) (w 0x2242128c7110e06 0x115c36842b1848a 0x1e542b942c3803e 0xacc14082391156)) (q (w 0x190c2ba81ff0a5e 0x1c4431182790956 0x642ef82450e06 0x1bec1ca891f0d46) (w 0x1fa0ffc1cf0de2 0x2234249855f033e 0x177c122871103fe 0x1a8c0e786f10032)))) (q (q (q (w 0xb6e05888108473 0x124c27580470472 0x1c0c2db81ff118a 0x642ef82450e22) (w 0x7fe35181cf0de2 0x7fa11cc0e70809 0x1c443818239124a 0x73c37880190bbe)) (q (w 0x3fa0ffc2710d46 0x232069c0d302a6 0xb6274802d0ab2 0xcca046c4751219) (w 0xb762db870f12c6 0xb741d883330e1d 0x1c42161c2c30e12 0x78613881ff03c2))) (q (q (w 0xb763ad873311d1 0x1bec23d870f0c86 0xb0c37881e10966 0x1a8c0ff86790d1a) (w 0xb2a0f0c70304e2 0x7841ed890d0962 0x1c3a0f0c70310b6 0x9ac0f0870908a6)) (q (w 0xd641d4837483c3 0x10e02181c483ff 0x892161c7990f81 0x760568499003a) (w 0x1a32056c0470925 0x1c42112c6b904ce 0xaba119c7030466 0x102c3fc82670a7a)))))))) (q (q (q (q (q (q (q (w 0x1bec1a9823307a2 0x16dc10587990f4e 0x78433080a70e06 0x177c00c86a30742) (w 0x1c3c199871b0e22 0x1c3a105c1cf0de2 0x82c119c62308be 0xa34039802c8417)) (q (w 0xec288896d01ae 0x1a3416081d90df6 0x152c37085b504ce 0x1c44199845d0a1e) (w 0x1c0c13b860301a6 0x188c1238679014e 0x1984075870f08be 0x82c00c86a303c2))) (q (q (w 0x177c1d0851509f2 0x12c416a87b6805b 0xf441ed836d121a 0x136c38d885b005a) (w 0x78433080a70a2a 0xb638185df0742 0x1a8c0f082250cc1 0xb601685df0032)) (q (w 0x1c3c01681270de1 0x1c0c214871a805b 0xc9c43f403b8c86 0x1c6c42d808c80e7) (w 0x236381871100e6 0x784156809d0e05 0xee046803b03aa 0x1f44055826f0c05)))) (q (q (q (w 0x1ea2046c1e10cc2 0x1bec3d383fb0a72 0x16dc1ce83950da2 0x1f3a04ec703005a) (w 0x12ec27783f301b6 0xa7c09c84cf0df6 0x19e438a801d0472 0x86429787470e52)) (q (w 0x15d42b58213042e 0x27409e84ab011a 0x1aec2da870f0982 0x3d4388803b01d6) (w 0x78433086f1005a 0x190a00ec1cf0e06 0x7601d801d04da 0x32a01dc45d0e1d))) (q (q (w 0x23c011808d84ee 0x1343ae830f023a 0x1a8c0ba81e1049e 0x1c0c01683b7003a) (w 0xd9c01d86d10466 0x1bc2011c37d05f2 0x221a011c02304a2 0xa043cc851b0102)) (q (w 0x8e43d384190cf2 0x19842db871107f6 0x74351817503c2 0xb60168703075a) (w 0x1c4401682bb0f4d 0x7435180230df6 0x1a8a011c71b0e06 0x2ac301801d04ee))))) (q (q (q (q (w 0x198401181cf0de2 0x23d42df401d83c2 0x18401980310b2e 0x8e2ca806900ce) (w 0x20a2016c3fb1281 0xc0048553052e 0x2762ca803b8016 0x274069c92d0af1)) (q (w 0x27600580030012 0x1ce23a80730651 0x1d1c3eb827d0a49 0x1ca06dc55d0aea) (w 0x64c2d9820f10b6 0x1d1c13e87b10b1e 0x12ac04f85750aba 0x164c4b382150fa2))) (q (q (w 0x16542c580f70496 0xe64289809d0046 0x16ac251801f0b3e 0x242a98035014a) (w 0x167c230800b0006 0x36a039c5af003e 0x243e884ab0156 0x854075800b0006)) (q (w 0xe5401685aa814b 0x92c2c9858b014a 0x158c00c858510c6 0xcc01885af00e6) (w 0x2740118595006a 0xc00485530af2 0xcc018823d0016 0xe843e840238b2a)))) (q (q (q (w 0xec011402d814e 0xc2ce40238b2a 0x6d201dc00b0012 0xea039c0c1049a) (w 0x1d442d5409d803e 0xc404e859f0732 0x16fa04ec393006a 0x16ac2d7838f07f6)) (q (w 0x2404e8563072a 0xd400580030062 0xc43a8409d8726 0xf1c3b740a5806a) (w 0x14ec01540db824a 0x9340dd40f78592 0x21f435e81f90b16 0x9ac2c7867f0506))) (q (q (w 0x2c001800904f2 0x15d42978033005e 0x8c252809d0956 0x1662093c0190b0a) (w 0x49e093813984e2 0xec1ac83a511e5 0x1a403381270ebe 0x9ac2cb41b580c2)) (q (w 0x18403480670276 0x15a439b81b50b56 0x129404e81390956 0x2406d41b58046) (w 0x9a429240db80ce 0xc408a815110be 0x12ac2ba852f005e 0x8c252809d0272)))))) (q (q (q (q (q (w 0xec1d980730b16 0x304004800b0006 0x49c3af81b50b0a 0x1ce030806900ce) (w 0x54403988b10cfd 0x16141d980c1022a 0x12ac2ba852f036a 0x24093875f0272)) (q (w 0xbc00580030062 0x1294034806700c2 0x1ce01d809d0046 0x5440ba88b10af1) (w 0x1f441d98095022a 0xc400488650b0a 0xec017800b0006 0x15d43a3852f0426))) (q (q (w 0x27403985930956 0x1e92093c023094a 0x14209cc02f0062 0x23441ec813504e6) (w 0x4ec2cc855302de 0x2942d5813912ce 0x12ac2b4873700c2 0xf9401184a5013a)) (q (w 0x2c33f81270aba 0x14601d80030012 0x16ac09d82770b31 0xec1d983a512ce) (w 0x27425585690e6e 0x49c2ae8023094a 0x29600180090016 0x29402880950e7d)))) (q (q (q (w 0x164c25585750e8e 0x8c252809d00e6 0x2c00180090cfe 0x15d43a3895e80a3) (w 0x27403985930956 0x1492052c023094a 0x93c2c587d704ea 0xc44a385850226)) (q (w 0x12ac2ba8747005e 0x129404e80730b26 0x1442b1867f0046 0x5bc00580090006) (w 0xad2052c0a50076 0x1cfc03b85d1026e 0x168401282830f62 0x14bc2b487370b36))) (q (q (w 0x164c25585750e8e 0x8c252809d00e6 0x2c00180090cfe 0x294498855c804b) (w 0x1442b180250b32 0x1d1c00580030012 0x1cc2c984ab0aea 0x9601184a5013a)) (q (w 0x1d7c2c283b30ed9 0xbc01880ab013e 0x254034806700c2 0x144132855c80a3) (w 0x2c00180090fa2 0x1cc2c982130076 0x16640128023013a 0x1de137802480a3))))) (q (q (q (q (w 0x98c25c826d0ffd 0x54415a828101b6 0xbc01881150a5e 0x1d7c04f85850766) (w 0x19c2ba87471262 0x12ac2a9806100d2 0x15743e88095094a 0x14400180090016)) (q (w 0x1cc2c9809d0426 0x1dc01d80250046 0x9413b80d2804b 0xbe00580030012) (w 0x22ac018c1e30169 0xee2dd85af0966 0x16ec25980310b5d 0x15441385848063))) (q (q (w 0x8c1fc872f07ea 0x24005802f0aba 0xafc01885930006 0x48c01d82810576) (w 0xbc033800904ce 0x13042cc82710b5e 0x8e2df80250b76 0x16741ed83e70651)) (q (w 0x2c00180090046 0x1114226801c8047 0xd401985bb0aa6 0x2c00480030046) (w 0x84c05587f88007 0x2e21c82f28013 0x72011c43905f1 0x108c00e4025883a)))) (q (q (q (w 0xc621c871a805f 0x72019c4430039 0x10e424440358882 0x1460d3801c8077) (w 0x72030c4250039 0x121c00e40678906 0x1ce17a801c80d3 0x7203bc1a90039)) (q (w 0x69400e409d8342 0x2d60d5801c814b 0x72069c7830039 0x1d9c00e40db8f92) (w 0x49e3d7801c8227 0x7209ac7bd0039 0x1fec00e41398faa 0x686402801c82df))) (q (q (w 0x720d2c2310039 0x10d400e41a78d52 0x6ae42e801c8353 0x720dac7870039) (w 0x1ed400e41cf8fde 0x786438801c83b3 0x720e5c1cb0039 0x205c00e404f809e)) (q (w 0x426084801c83c7 0x72105c3490039 0x159400e42178aee 0x8963e2801c8433) (w 0x72118c8730039 0x111c00e4233888a 0x8f6410801c8473 0x72128c7e90039))))))) (q (q (q (q (q (q (w 0x10400e42658e9e 0x9a616b801c8083 0x72139c66d0039 0x22a400e42af9106) (w 0xb06296801c857f 0x72164c93d0039 0x22fc00e420f841e 0xb5e48b801c8597)) (q (w 0x72176c43906ad 0x258400e42f389f6 0x76014801c85eb 0x7c2014c439106d) (w 0x6dc2b141f18872 0xb441c983a10b3a 0x6de0018589059a 0x1d5a17cc0030aad))) (q (q (w 0xaca18dc13b01ae 0x20e40f7828503f6 0x87c0c3852f0fa2 0x3ac25585750e8e) (w 0x8044a441ef842a 0x1b20f7c0eb03de 0xc275406d8006 0x806001877683f7)) (q (w 0x1ea2192c0030f31 0xc40643298006 0xa4e00182928667 0xb4218ec0030639) (w 0xc3bc42d18006 0xc8e00183228693 0xb32169c00305a5 0xc40e42cd8006)))) (q (q (q (w 0xd560018770869f 0x592095c0030255 0xc48d41658006 0xb5e00182d686af) (w 0xbd21b4c0031165 0xc4b142f58006 0x31600180c486d7 0xb0a049c0030125)) (q (w 0x1d1c0ed40038006 0xdb600e89028587 0xdc6125805101c1 0x16721bfc24b04a1) (w 0x44c06482e5013a 0xe5440a81ab042e 0x85e36686ed0726 0x4321c0c2930589))) (q (q (w 0x93c0b287730346 0xb1414b8706821b 0xc921c2c24f021a 0xa04116819912a6) (w 0x12e21c6c24f01d6 0x113c366804d0f56 0xe34162816503b2 0x24c428787370e0e)) (q (w 0x1a2410a83850cea 0x1bb413b82670bfe 0x100c1b64165849e 0x114c11e87010976) (w 0x1c14383829b089a 0x15bc30f816506aa 0x99c34441658bb6 0x5343c54385842a))))) (q (q (q (q (w 0x91c1aa87070a7a 0x11340288236829b 0x145427c80ff019a 0x29c16281510f2e) (w 0xa5c0a682470742 0x59437683850e0e 0x1ad4287414d8e0a 0x1c04200836c870b)) (q (w 0x113422984bb047a 0x29c39683850dee 0x44c38040a78426 0x117422684530d9a) (w 0x1bdc39b822d0332 0xa044a387310a1e 0x19d41098707014e 0x1bb40758705029a))) (q (q (w 0x1c12053c90502ca 0xdfc237414d889a 0x15d429782b30502 0x53422e82170956) (w 0x1c143cd820304de 0x176c075827d0c7e 0x1c120b2c6ed0032 0x594380836d88a6)) (q (w 0x15bc30f80a70d3e 0x59637680ab0bfe 0x113422982170e01 0xcbc003438588ba) (w 0x6ac02682ef01ba 0xe5440a8503042e 0x11342a28393073a 0x642ed85ff07e2)))) (q (q (q (w 0x1a7c3cd87050dda 0xe143e841ab87a2 0x6ac1378689042a 0x1bb400c85db0966) (w 0x6ae34f879b0e0a 0x19d4344829f0fc1 0x85a177c213042a 0x11342558701073a)) (q (w 0x176c382879b06da 0x15ac10bc6ed0032 0x176c17782210e42 0x1bb407587070032) (w 0x2334014805085df 0x92c344818d053a 0x1e6c3e88163042a 0x5940d582ef102a))) (q (q (w 0x176c383856f0c3e 0x1bb4053869f0032 0xa1c0aa82b4814f 0x117409a86cc82ab) (w 0x534382836d0e02 0xa4c10040a7814e 0x1440de414d808e 0x5962c084c282c7)) (q (w 0x1b20d5c1ed1225 0x19720dec32503a2 0xee20e8c0a704e2 0x7b41b4837905c2) (w 0x127420f84210256 0x2462143c0a70cba 0x6437682870efe 0x74434f87050bb6)))))) (q (q (q (q (w 0x11d42268138850f 0xe9c48c429d8e0a 0x1bb4143829d03da 0x74434f85db0032) (w 0x114c38041ed8e0a 0x85a0f6c70503da 0x1c1425288e90e66 0x18fc13586890cea)) (q (w 0x3040e8869f04f2 0x29c32e824d0452 0x67c42a41d183da 0x22342ce870703a2) (w 0x19740f6824d1276 0x234a053c905014e 0x1cc06441d1848a 0xddc1b783788193))) (q (q (w 0x37c3d141ed85c2 0xa1e039888a842f 0x826106820900d9 0x1b5a14ec8b70de5) (w 0xbbe36380a7003e 0x29a197c44d0dc5 0xdbe140836d8f4e 0xdde13386b90d01)) (q (w 0x1b8a1c2c513014d 0x114c37143a988ba 0xeee26086e28773 0xca1dcc3b90dbd) (w 0x86417d43bd80e6 0x1d444788287011e 0xf8c03983590ea6 0xe841cd86d70db6)))) (q (q (q (w 0xdda10cc3930baa 0x222434b85510e8e 0x175436d86d70032 0xe4c1db83ab0762) (w 0x1b1c19d833901d6 0x1c17d42878752 0xf6c1bbc011001e 0x76406d885b018a)) (q (w 0x1a5a062c0a70dce 0x29c14380c50776 0xcbc1dc83a90d8e 0x207c0d280ec818b) (w 0xe5436d80730082 0xf6c1f485f70a8a 0x17540fd834f07a2 0x68400f86d70032))) (w 0x941d486c710b6 0xee41978287018a 0x7e34b80a70dce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(1,1148536115432898704),(3,128657491853445),(4,27808540860944495893979165),(5,13423403111),(7,128657491853459),(8,128657491853475),(9,89070240825456),(11,26599504347338682325344261),(12,5704785945),(14,15369609318),(15,105564458311733),(16,8449626700441172885637),(17,14362927207),(18,15369789542),(19,1148538315999994006),(20,131407545745511),(21,10847144907794660253730),(22,576507485104783385),(23,15772442726),(24,1867879),(25,124258102853734),(26,130857051668582),(28,119989614136321549866778630),(29,131407344418919),(30,8744788136213905866965),(31,869295894494847109),(33,828759099802067077),(39,69218382699322255382610022),(40,100616656707686),(42,3210012722242485723161),(47,14610172612439680614406),(48,15235047526),(51,140203773485158),(52,140203772993638),(54,11678236816),(56,38688910040881318221750297),(57,118210990497894),(58,77077802709082967559520388),(59,100616522457190),(60,111225898279995991998603281),(61,66496823744058005491163273),(62,26599578012717786016718868),(63,101166412513425),(70,7822288780946979307652),(72,999920078253367443),(73,1053962173867958469),(76,51177326554227825285614408649511403526),(77,169330495365139),(78,92919941062758),(82,96218610196582),(83,224),(84,564567156804174040833103331528),(86,1148518521636069513),(89,990910679572750483),(90,100617059360870),(95,8117540287063193231493),(97,100066363891861),(98,8657690677),(100,7969961824273598406758),(103,15237762770897207746610),(104,122608030015634),(105,7969961829224621981798),(106,1387164214258737197),(108,465525886129820184426455963180521574744080),(109,15772459110),(110,120411020517574),(112,905324691513983129),(116,116555749269529),(117,974901),(119,576512435189096518),(120,963870386419859607),(121,963870386419851410),(123,30830265051100523125858338),(124,11543085097),(125,999919528094965914),(128,11610751004),(131,169328347652115),(132,7010586996361904955494),(134,7121267467952061685913),(136,959379434061930649),(137,1031442525658071142),(139,7969961814929762885780),(143,1022641234502095135462077472788),(147,7969961824274470846566),(149,117110136389781),(150,1387138925356883993),(154,125908377215078),(156,15839567974),(157,11437373174605591011353),(158,4353940556536221114400),(162,70730499213542323184255139),(164,14462598659850004201478),(166,869295344739098761),(170,11806492703664504037405),(171,38689980055622034542403625),(176,2292105423505619775521153540620294),(177,828762948562657382),(178,224309030027328),(183,14094196838),(184,7121204404911619604625),(197,1387138925357015081),(198,1148520721666203814),(199,1387164214527172649),(200,1387155418031431685),(202,1053968221517455557),(203,2028404381750012634529708617285636),(205,905323042246541465),(208,1148542161538850918),(210,140203504746598),(211,1148547663123529830),(212,1062975419899781222),(213,8634058129976388632777),(214,100067035119783),(215,100617462030484),(216,8449437548157311557765),(218,824251650810118246),(219,729666712316706905),(220,51511966255614090670908775577913057330),(222,1148538314456154256),(225,130307430506668),(227,1540282755446382614),(228,105014904578210),(229,842268249416818790),(231,1071980970558169190),(232,100617461899397),(235,465543332571803222146343073465450558046224),(236,140200685985894),(237,1387164214527172653),(240,125907370295398),(241,8191327264457543041126),(243,905319193217540233),(244,9408663733092046102681),(246,1031445275242733716),(247,21269432977742371116343655688579522566),(248,16040419431),(250,7084410014100092207265),(255,990910129816936596),(256,855784545856987280),(259,586852495510515058780119662724),(260,97318390276254),(261,65289927282490106413359206),(263,1031433178601300070),(267,9408681751889541537939),(268,8301940140264129241167),(273,11363649259700249575429),(274,15369535590),(280,15369650278),(281,1148547110884655206),(284,140203504484454),(286,140203504681062),(287,7010591510957521100953),(288,130306758541412),(296,855785096552456294),(297,130306155282576),(301,26296534919090384933167124),(306,130857252995174),(308,9408668240538890272870),(313,628931575259327735518048051302),(323,123709621395509),(327,119686534117683002794442758),(328,2080996),(329,106115691372688),(334,954868685662224433),(337,140203504992446),(341,76775239019107007375679651),(343,15772303462),(344,117110270763161),(347,116561655046169),(351,828762947690086502),(352,15369347174),(353,1950114167948484653),(355,77077212219597481227763870),(356,792726454089613414),(357,824258248953741414),(358,108312768168068),(359,109412279795844),(360,116009349562500),(361,124805442584708),(363,8375637053915691892838),(364,11953940561512800755716),(365,55617340025843423485517960),(366,34155364520423806061699117),(371,1053968221517553861),(372,15302459505),(373,954875284611965060),(374,1067478471247413351),(375,5637791816),(377,130853226438758),(378,8375812720143709413478),(379,14362935495),(380,10872832132),(381,89070240825423),(383,17047134272),(390,125355869216812),(397,217903743449146018765769744404),(398,112710814679172),(401,120407396073604),(402,140200686117008),(404,140200551866512),(405,12544182333624451440660),(407,843855),(409,140200551833744),(411,1067470223769706644),(414,114912656949392),(415,1053962173263970376),(416,6899911046515465175184),(417,15705260236),(420,7969898752437868626052),(426,106114751733918),(427,69218973071709751813152921),(434,981902380739747986),(436,8117540287063797440674),(437,1031443076219478197),(438,17114521790),(439,17114521663),(440,905324141758062694),(443,128657491853391),(447,855784545856987238),(448,7121271975400449507472),(450,1933525),(454,51512757329017009117039121188214186034),(456,7896035226495780937880),(463,792345702933958387093087961116),(467,1031445275377049801),(468,647241),(476,1867855),(477,8657690689),(478,1017931726775959654),(506,122060489269402),(516,25234210844),(581,828762948092846216),(582,114912388489360),(583,128657491853424),(585,1148518521636069520),(602,109963377516598),(610,125905491247267),(611,14352044320389790793794),(612,14499438098204019703812),(613,1825580282690812405835944039596036),(614,14647012050793696116740),(616,14794766178158820032578),(617,3481969),(618,15089787958356128956422),(620,3449141),(621,3514709),(623,193140408490553001469529890820),(626,3449113),(627,3514711),(628,14794640053176776130566),(634,11437373172956055093273),(635,139653681987788),(636,3514649),(638,3219739),(642,3383611),(645,11806492703664705347609),(648,3210116305033915211784),(653,279253417023684628),(655,15301640233),(658,774708206148550700),(663,3547457),(664,117657945448533),(670,140202632290487),(671,529870376669163829950157144080),(673,855785096552456355),(674,4722780862419579609117),(675,1867817),(676,12544673261168609632338),(677,3383639),(679,756693807639068712),(681,139648849559684),(685,1026909785281298532),(686,729668911339962396),(689,954852191243370580),(694,3449209),(701,12617996332616766644249),(721,1053962173800874068),(723,1396149973036736550),(744,1396149973036736534),(761,1053962173935091798),(762,13423050780),(764,1053962173263609884),(780,1053962173263708200),(796,1053962173263740972),(808,117661167190105),(811,954846687443263509),(821,139651399745625),(823,4353940556536220950545),(833,8191327264457341984921),(844,1053962173263904832),(853,1031448573710499972),(855,17114316895),(857,846844688030451579284428832793),(864,1022439175701061830),(866,130307497607280),(876,14227767337),(882,130306759041136),(884,1144013822027309205),(906,11806492730053186011181),(912,3416373),(914,864796144299327633),(916,3416405),(917,9408699765738094035100),(918,169328482099220),(922,38689980055622034542272537),(923,3383607),(925,15168397459),(926,170982649020504),(927,169328750534676),(930,999917878962200774),(931,3547445),(932,15302344762),(933,125909249728645),(938,7896035226495579521170),(940,15772303523),(941,1693415588137443393),(944,1693423836555042901),(949,1531271707766587412),(951,990912329042010260),(954,828762947555868816),(957,140203706032311),(958,828762948092846230),(959,125909249728713),(960,4722897956008549023776),(962,15369732269),(964,1679557),(967,38688024543114886778191892),(968,15369781421),(970,17114194087),(971,1387155418031472665),(975,1022438076189417620),(976,64382716206258897103798408),(984,169328750534692),(985,1053962173263577112),(988,10469826588),(989,10469810204),(991,15168364757),(995,1925349),(997,120410819035284),(998,869299193029795985),(999,4722789869618968829974),(1000,576509134372225044),(1001,968375087236694169),(1003,1387141124380270633),(1004,125909249630341),(1005,2080869),(1006,17046708289),(1008,968378385771602073),(1010,968378385838825625),(1011,17047142519),(1014,26296534919090384597680153),(1016,12147064860),(1017,17114579119),(1018,11437512780696078565398),(1020,27808540860944495759736852),(1022,7416419876731041923217),(1024,1540314091997552725),(1025,386269332112014665571836854288),(1027,103367511405016791560798230),(1031,1026938369496260693),(1042,65289410679062857581273236),(1045,9408852908468806017184),(1050,7896035226495579521173),(1052,11806492703664504037401),(1053,12147228700),(1054,1531274456680013844),(1055,100067638698036),(1056,130306758541356),(1057,109961364250648),(1058,11437512782895235981337),(1059,119686534126683053747281926),(1060,99517077127208),(1061,15168397527),(1063,564532698138107373520033136656),(1064,1697927432625438768),(1065,1148524020201087126),(1066,9408668240539964194969),(1068,125908310098083),(1074,1387141124380139545),(1075,8412706208291128754376),(1076,117110136447129),(1078,15369674957),(1079,15772459228),(1082,125908377215139),(1083,15369650339),(1086,11806492703664504234032),(1088,120411020501140),(1090,990910679707459780),(1092,103367511432038939215175750),(1094,99517144965253),(1096,117110337872025),(1097,15839486165),(1098,419240837358325359305714266051415610802180),(1099,101167352037399),(1101,1148519072331456665),(1103,12544240881519320178708),(1105,206716776677431),(1110,4381530368342878032642343640907921),(1115,7822284272946888998961),(1117,111229993524735999197446192),(1118,905324691983769733),(1120,8449545644995675234437),(1122,1148519072331587753),(1123,7084378482304959717542),(1127,101167352037535),(1129,101167217713285),(1130,4722758331774575812633),(1132,15302197360),(1133,116553870049308),(1134,169328482099236),(1136,38688873147393170668232729),(1138,828762947891437715),(1139,100617461899412),(1140,11806425149670093676589),(1141,1067470766142570540),(1142,1053967671761666148),(1144,990910679573217413),(1147,2080809),(1149,2080936),(1150,1031444725688344777),(1151,12549783596),(1152,1638441),(1155,959366237305086064),(1157,11806492730053185953839),(1159,15302459504),(1162,1867976),(1166,140203706245335),(1169,1387164214124453908),(1172,116561655242836),(1173,96720743867021507426590748),(1175,17047519345),(1176,1387155418165714973),(1177,38688024583651132856049689),(1179,8191327264457341788313),(1180,65289410611503914898604180),(1181,101167217713299),(1183,589390329447160350049594431177418810302470),(1185,12549718044),(1186,8744810659159844683820),(1187,1387155418165714969),(1189,103368729025234195102474310),(1191,11806492730053185740817),(1194,92369178206232),(1199,169334790348853),(1202,968378385771700377),(1204,7416487432919978786868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455115,get4 s2455115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a020c4790351 0x36c1bb40ed87b6 0x1b1c1dc804101da 0x1b9a0d4c32f0752) (w 0xe540ba86db1056 0x17dc05587d10432 0x1a0413b8287042a 0x3140d480a704ce)) (q (w 0x7c19783a90d8e 0x7c09a86d6803f 0xea4363832f0772 0x3161f180a6803f) (w 0x7c0d4c4590c2d 0x8661d482ee83f7 0xa1e30b845f0dc5 0xec4053401f803e))) (q (q (w 0xd3e1d980a685df 0x29a1d8c3e9014d 0x5ac053416d82da 0xece1f280a682d7) (w 0x29a1a3c347014d 0xf8405343b987ce 0xf061fd80a6877f 0x29a1e1c3f9014d)) (q (w 0xff405343c787fe 0xd361a680a68797 0x29a1a5c34b014d 0xeac05343b7876e) (w 0xeb61d680a68757 0x29a1d2c3a5014d 0xfdc053417582ea 0x5a60b480a6879b)))) (q (q (q (w 0x29a0b3c167014d 0x5cc053417782ee 0xf5e20d80a682e7 0x29a1ecc411014d) (w 0x105c05343db882a 0xf8620980a687bf 0x2fa053c419014d 0xebc06440bf876a)) (q (w 0x6ae17781aa8193 0xf5a06cc4a701b1 0x19521f1c3b702ea 0x1b8a00fc01f04e2) (w 0x7c34b815b027a 0x18dc36d84a30736 0xbd413c88030f7e 0x15c2ea80c504f6))) (q (q (w 0xc5c18a805d00b6 0x6a21f2c2ef0632 0xf9409a86df10d2 0xcec19c80ee8353) (w 0x10422986de81df 0xd7c0d283770dc6 0x15c077853f00e6 0xc5c18a805d00b6)) (q (w 0x7c34b83bb0632 0xc3c19680068673 0x43c16984010622 0x1cc06980c90712) (w 0x5bc11480ef0a7e 0x16c02b82af093e 0xc6418b831500ba 0x1a5c00c85d50776))))) (q (q (q (q (w 0x6a436b8339003e 0x27414340d38dce 0x1b6a087c061077a 0x2f417d810f01de) (w 0x642ea83bb0162 0x7c34b81a90dae 0x43c1db80d2821f 0x6a436b80190baa)) (q (w 0x1a0a069c01f0d2e 0x7ec32a410f8782 0x6941bb40d381a6 0x1b9c069884f0082) (w 0x14fc1d7807301ba 0xc5418b83bb01de 0xc6402b805d00b6 0x1a5c10c80190baa))) (q (q (w 0xea4363401f803e 0xf6200fc32f003e 0x2a202bc3db010a 0xd34188405b86b2) (w 0xebc1e5806d03ce 0x2161d5838880bb 0x2a61a68177014d 0x46c16280e506a9)) (q (w 0x34e1d5804d02ea 0x18ba077c16900d9 0x127a0d4c5c50032 0x21443ad41fb8792) (w 0xd3418542198982 0x17ec3cb85c0850f 0xb4e0288264855f 0x17a17dc01f09bd)))) (q (q (q (w 0x7c0a4405f803e 0xc2e00f84e88293 0x1342187c01f09a9 0x7c2634311803e) (w 0xa3e00f828e862b 0x26218bc01f1129 0x7c4234099803e 0xcbe00f893e8633)) (q (w 0x7ba0b0c01f02c1 0x21bc1a1401f803e 0x1efa0f7c86d018a 0xa4c3f242f585ea) (w 0x9240ba811b0092 0x2d402e433981ce 0x39c0898073071e 0x84355405d876e))) (q (q (w 0x1b2010c0250336 0xf620b4c16902ee 0xf041c4419b8756 0xa9c1e384ba8677) (w 0xdde22986ee86bf 0xee425943898de6 0x24ec04e8562871f 0x9412687d901c2)) (q (w 0x212c0d285a28753 0x9c434d41a580e6 0x23521ddc6f30982 0x1bac138869b053a) (w 0x175c2fd8279034a 0x9421983350752 0xeec36c861b0272 0x1bcc49486f50712)))))) (q (q (q (q (q (w 0x696379844d04f6 0xf7a14ec44d0de5 0x13321c4c4bb03ea 0x77c0bf83190036) (w 0xad43d8873f020e 0x14bc3a382590566 0x8542b485750a0a 0x1bbc08986ea820f)) (q (w 0x12ac22982b70736 0xe7a18cc4c101d6 0x15d429784c10a16 0x7c07e82b8873f) (w 0x219446d84c10406 0x15d429787470e7e 0x169435680510632 0x3f637981a50cb2))) (q (q (w 0xa0c038839f0955 0x196407580fd0ce2 0x1c637984c1034a 0x4540df80830421) (w 0x1cfc0cc80cd012a 0x1cdc39085a70ba2 0x18ec38a85270a52 0x6d40d086710f22)) (q (w 0x1b24377804d004a 0x12ac22e84530726 0x1bcc26082ad01d6 0x114c16086ee81fb) (w 0x15d429782b3116e 0x1bcc26082ad01fa 0xb0e161857481fb 0xa04141837f0ce1)))) (q (q (q (w 0x196403885d701fa 0x1b6430d4071834a 0x1a1414e86f500e2 0x3f6126893a80e3) (w 0x8b422681990041 0x1f9c47485270e6e 0x9e4323871306ce 0x86c13886a70506)) (q (w 0x93413586910cfa 0x2164026848a8043 0x1bd401081d10aa6 0xa4407e824d10d2) (w 0x178c00c82fe8043 0x1f7428540fd8042 0x1cdc293827b0c0e 0xe9437f82830276))) (q (q (w 0x178c33e80fd0dea 0x9ac34841a58042 0xa420d2c1a5053b 0x70218cc66b074e) (w 0x66418c8105006e 0x139409d822d0dfe 0x142c293852b0e6e 0x178c0ad821b0506)) (q (w 0x841ba80950fba 0x9ac34887e70cfa 0x3f437a827b0c0e 0xc6a082c6a7034a) (w 0x8a437f80950736 0x178c07e86f506b2 0x4120d2c67d0042 0x181c0ad81a5018a))))) (q (q (q (q (w 0x178c135869104f6 0x1a9c07e86f50042 0x3f406286f4820b 0xdd41ac86fe834b) (w 0x1cd20e0c3930736 0x89c0e087dd0506 0x178c37a827b0c0e 0x1a9c08281a5053a)) (q (w 0x1f9c07e867d0042 0x4ac0d780fd84e2 0x3f413582ad04e6 0x178c17f80190dea) (w 0xbe2082c44b0042 0x6bc06380b70556 0x6437a81050e1a 0x3f412182ff055a))) (q (q (w 0x231a010c0210bc6 0x58c46781eb0412 0x1fd207ec05105a6 0xe84451410581d6) (w 0x69613d866282c7 0x70602683b50239 0x2ca0f5c3b71049 0x13d2104c34f018a)) (q (w 0x84c252839b0e7a 0x90406a884084e7 0xf6c0b381228483 0xfd42f0834f0412) (w 0x1a3c420813b0786 0x9f4062826d0966 0x1fcc036429d8c8a 0xf0c1ed805702ce)))) (q (q (q (w 0x1022155c71301da 0x261e883b10012 0x178415588410965 0x24541db80090032) (w 0x642f080090f0a 0xa74379839506a6 0x143c39b86450e26 0x49a14ec7210ad6)) (q (w 0x49e01889150756 0x12a400442d38f0a 0x17841d6838b06a2 0xb4c06286f30032) (w 0x17442d380cd0332 0x1c4c1e0836d0502 0x15ac28787370c8a 0x2614e86fd0e42))) (q (q (w 0x19c23687910061 0xee407684b7091e 0x1c4c1e086450e26 0x1bca169c29d0dfa) (w 0x33408242ff873a 0xc661de81e30332 0xc448a80730d82 0x1c4c1e082d30f0a)) (q (w 0x1bf428787370c8a 0x242558393053a 0x26390856b094a 0xa76030809d0779) (w 0x1782074c0e90bc1 0x24543798019076e 0xb42169c91505de 0x1c4a18dc35d05c6))))))) (q (q (q (q (q (q (w 0x4b408043518976 0x90404a876e825b 0x31434784b30e7e 0xd42120c34f04da) (w 0xb1e38982ad058e 0x90437989310201 0x24322812d0bc2 0x107c0ca86d28013)) (q (w 0x4e42188437089e 0xf0c1a841018d8a 0x33c019412d8e26 0x24c424e844f0a1e) (w 0x98433d83cf0426 0xbdc0968281053e 0x15c1db83ad0da6 0x181438983c301d6))) (q (q (w 0x642f080ed04de 0xcc19483508067 0x12ea019c7130786 0xcc37983f504c2) (w 0x1232019c7130786 0x4bc3e583df05c2 0x3b41e180fb0262 0xf6c1db833c819f)) (q (w 0x17840b583df01f7 0xc7c06786f30032 0xbda067c0ed0786 0x1184312820f1096) (w 0x1b4c25b8029004a 0x4b41ef8725069a 0x9fc067806502da 0x3b43c284b30066)))) (q (q (q (w 0x1c4c156821d0786 0xce46c80298202 0x12dc0a1848500d9 0x33e1e083db00ae) (w 0xccc2f084f50cf5 0x4b6140816d02d6 0x22240bd843b01ed 0x2e43798013072a)) (q (w 0x13408a87a1015e 0x146c11685e1019a 0x19ec17e81dd04b6 0x3ac199833d00da) (w 0x2be14082150366 0x2bc05cc34d1229 0xf6c1eb83f3078e 0x1c4c06786fd025a))) (q (q (w 0x8541d883210052 0xedc17780e8815f 0x3a601482d2819f 0x1a3c07480af0545) (w 0x152c39b871304de 0x1c2c32289230a1e 0x8e2019c0330052 0x84c11681990062)) (q (w 0xa8c140872b0cf6 0x248c28787370066 0x1c4c075821d0c8a 0xd2019c0290e16) (w 0x2364017806700a2 0xd3405340af8062 0x2bc33d40f782e6 0x1c4c01981d50012))))) (q (q (q (q (w 0x3b424740098052 0x5cc1eb40338772 0x123c1cd834b0bc2 0x15c1e083c30dfa) (w 0x73413140af8726 0x1b94092827f0652 0x2fc1c28111063a 0x1bcc2f086d30166)) (q (w 0x123c1ca839b0732 0xf041e1806d0dfa 0xcc0578393078e 0xe1417f86d2817f) (w 0x1b2088c331068e 0x59c1b6891d03ee 0x641ca85e10dfa 0x9b4091412d8e26))) (q (q (w 0x11fc0488133027e 0x246449888107ea 0x444247812d0de6 0x2bc05f83db07b2) (w 0xcc38982ad0726 0x24618f8090815f 0x1bcc00c82ab0bc1 0xcc1ed80290122)) (q (w 0x7dc0fa40918012 0x12ec05fc3330652 0xcc42594111896e 0xcc1ec8091091e) (w 0xd1c18440918012 0x1dac17886d305aa 0x152c26d8889113e 0x4b6075850f0a2a)))) (q (q (q (w 0x248c347826d0c89 0x4cc0bc412f8e7e 0xdec1eb804d0096 0xe143c483310626) (w 0x1bf4247812d0de6 0xfcc1e383c10786 0xcc38982ad0122 0x1c2c097891511b2)) (q (w 0xa410e8009015e 0x260148915019e 0xca40b980b907ad 0x9fc24784670972) (w 0xe141bd86e50f12 0x1bcc2f080c51102 0x87430280ab013e 0x2540148713055a))) (q (q (w 0x1d2048c0e90012 0x123c48a806705c6 0xdd43c4835d0896 0x1c2c440837b0f3e) (w 0x236449c891480eb 0xf0437e81c7019a 0x17840b583db07e6 0x152c03a86f30032)) (q (w 0x191434781db0a1e 0x24413e83b104de 0x1c4c004809501d2 0x9fa004c0290e16) (w 0x2fc1ed402983aa 0xeb41b684b700ae 0x2461ae82d080eb 0x2be0b9816700d9)))))) (q (q (q (q (q (w 0x2cc0ff824901e5 0x18c040811d022a 0x198a040c37b091a 0x11c1c040b384e2) (w 0x2e612581bb021a 0x38c11a87cd00d9 0xd5415e823e817f 0x2fa05cc24b0172)) (q (w 0x46a05cc0b90346 0x71205fc04d076e 0x92c0a6823b057a 0x112437c40b98172) (w 0x113422786d2819f 0x436260800881d3 0x2302087c3ad021d 0x4b607488bd010e))) (q (q (w 0x3a617b80e9041d 0x6d401183b706ad 0x33c074812f809a 0x92c42a86fd00a2) (w 0xeb408b40cf8dfe 0x4ce3f080ce8263 0x11c09fc1730235 0x53c00586828287)) (q (w 0x50c3ba806d017e 0xeb43e981a300a2 0x4cc06780e70496 0x95c24b825c819f) (w 0x83a0a6c1df0267 0x1144313414f889e 0xafc374822882db 0x91444d80e302da)))) (q (q (q (w 0x5b604a822881c7 0x7cc03681e7027d 0xbc44a5413f846a 0x79c0b982870236) (w 0x225c403417380da 0x914098417985e2 0xf0c07683de8263 0x11e423a800e82f7)) (q (w 0x1841198144832b 0x94403f829280c3 0x1ff20a2c24700a2 0x91c14a829306aa) (w 0xbd20d1c05104a2 0xd6443b41b5874a 0x76e0bb82c4839b 0x3be0ed80ef0589))) (q (q (w 0x5ac1a783b307b5 0xe1c062836483b7 0x340b781810466 0x19c0d384b70392) (w 0x6062588327047a 0x18e20d3c0c510cd 0x12cc0c080ed0772 0x77e23a89448393)) (q (w 0x19040f9c4530c89 0x4fa119c23103ff 0x18d43f287d301c6 0xe541ce863d019e) (w 0x8d60d482450726 0x11c49d848b0a49 0x9143238493111a 0x118431a42398352))))) (q (q (q (q (w 0x8e631482390c12 0x18f411a86af0f9d 0x91411d80cd12ca 0x130432242358352) (w 0x18bc3238235047b 0x14943ac8638846b 0xf5c05e83650772 0x2bc1a6811d02f6)) (q (w 0xccc3e988e5076e 0x226c11a82a503ce 0x6a412283670c8e 0x4fe1db813e847f) (w 0x191c44d8235047e 0x18a40d482450472 0x8e61588628846b 0x90c1c8844b05e9))) (q (q (w 0x314177836b0c82 0x6bc05b80c705f2 0x31e07c8608816f 0x8d431d8239016e) (w 0xc6c1bd40b78c52 0x3e606282ef06d2 0x8cc00583a50675 0x1d5411382068473)) (q (w 0x3400284210306 0xbb42168378800b 0x3141c280050256 0x1611c80f5093e) (w 0x8cc00282b10b89 0x8d431d80b70c8e 0xe4409540058c52 0xd6412182290182)))) (q (q (q (w 0x18ec00280c7001b 0x77a002c629046a 0x191c1c284bb0786 0x7f432240b78502) (w 0x48427e815f0292 0xad41598133095e 0x1ec40cb817f020e 0x141429787471072)) (q (w 0x15d404f80a3012e 0x163425587d10ad2 0x18b410a80eb0c62 0x18f41d386348183) (w 0x2dc060839b0746 0x314002862f0c82 0xd642258232816f 0x532060c39b0c7a))) (q (q (w 0xacc0af83170996 0x238408384af056a 0x8543e880970146 0x20e43a385690a0a) (w 0x3ac25585750a5e 0x12ec1e18840812f 0xa043238453070a 0x1d1c3d88189012e)) (q (w 0x2dc06084ab0aea 0x18bc07586310b1a 0x18bc11e80050c5a 0x47403d8492812f) (w 0x2ec0ed816b01a2 0xd3c062824b04fe 0x8742e286470412 0xa1404c4005800a)))))))) (q (q (q (q (q (q (q (w 0x182404b800480f7 0x33c1be80e8800b 0x1431d86090352 0xdf4320812f0c82) (w 0x18ec30481a9019e 0x191a002c1f3000a 0x112c0288097831a 0x266304824b000a)) (q (w 0x92c028807f0681 0x14125809680ff 0x4b429240978c12 0x8c12582170926) (w 0x1404c864100fe 0x25c0cf80cf06fa 0x53a002c6470c12 0xd643bf863505ee))) (q (q (w 0x140d4863b093a 0x113411840058c12 0x160ff8645000a 0x12ca011c3a51109) (w 0x117c00240978762 0x21b418640058c8a 0x11fa04cc63b0c8a 0xe141e181df08ce)) (q (w 0x264002853d0ef6 0x191a04cc6470c76 0x9c400240a3852e 0x2ee1338004816f) (w 0x18f40e380cd10a5 0x14f41f9809906da 0x143c2a58647000a 0x2ec31682150442)))) (q (q (q (w 0x1205dc0b70c52 0x2ac05d40c184ee 0x2dc31480c10bce 0x26600280a30132) (w 0x1240b985490239 0x1261a983b700ca 0x1404c8247018d 0x20604083d6800b)) (q (w 0x18aa04cc45d0c89 0x28e11e800510fa 0x117432081350c69 0x2de3228453089a) (w 0x12cc05f814304a5 0x584094827f049a 0xe543e780cd026e 0xf6c1f983c10c7a))) (q (q (w 0x163415a815107ae 0x14315828304aa 0x191410286090982 0x18ec0d480190146) (w 0x18d2051c2ad016e 0x6a405183b708ba 0xab432280b70c76 0x113432240a38c8e)) (q (w 0x7fc23a81c90177 0x3b41dc86390c8e 0x23f431d40a38146 0x9c31a863d072a) (w 0x1294255839308ba 0x9e0ef80050c56 0x114c32080bb0271 0x33401380bb8c8a))))) (q (q (q (q (w 0x12942938737045e 0x190426082830436 0x14ac2b6864508a6 0x191c002862b0146) (w 0x28e05b863a804f 0x30647f89311285 0x18f4012884b03bd 0x114c226875b0c82)) (q (w 0x2ee05d80a30c8a 0x2ec2ba87470181 0x18ac013862d0146 0xbbc47e4027800a) (w 0xd641d283748147 0x30604c86348177 0x31e01382710c5d 0x3461db81750239))) (q (q (w 0xf041b680a90649 0x9c31780a98756 0x9c13b862e81d3 0x191c07480c0820f) (w 0x3a61a683de8183 0x7640de83c302d2 0x1914259844d03be 0x1fe41e881f30c82)) (q (w 0x18d408385e70156 0x18f41ca83530132 0x9c31786470182 0x18a410980b70c76) (w 0x16002862b018e 0x9e13b845d0d49 0x1a9204cc2770d35 0xf205bc27708a6)))) (q (q (q (w 0xe1405b86a10146 0x1a54177827707de 0x9e013809904ee 0x1d2201ec3a50e89) (w 0x9d4002409990ca 0x3061368004816f 0x171a063c3c706a9 0x14402741078032)) (q (w 0x4b619484be809f 0xf043a2830107b1 0xb12097c0c5110a 0x31c25d413782ea) (w 0x93c09b40c781de 0x176400c86ea826f 0x52600c85dc8287 0xb3a0a6c0ed0965))) (q (q (w 0x3e0088007001e 0x4ca008c3c100e9 0x1cdc28285a703ca 0x21d417b4075851a) (w 0x12048c3590122 0xee43d9413384f2 0x130438a414f81da 0xf6c02b811082bf)) (q (w 0x114c2ee40578bc6 0x1ecc0b9c47902c3 0x178c2f080570786 0x5cc2f0417f829e) (w 0x12f41a288ba82e7 0x57c0a8828107be 0x15d42978203027a 0x1304255857109a6)))))) (q (q (q (q (q (w 0x55403d418381d6 0x17042e5894f065e 0x11ec13e826d0bba 0x1ecc1e18183000a) (w 0x15d4297874702e6 0x11cc0bf83930956 0x160c2e7814f0966 0x178c2f084c101d6)) (q (w 0x21bc0b0407b8b9a 0x19a0aac07b0bc2 0xf0425b8173889a 0x17042eb85450a62) (w 0x5541e883b1018a 0x173426085e300f6 0x2a42f1407b8bc2 0x136c41e85d91086))) (q (q (w 0x172c10a82210a2a 0x175c1e885e104ce 0x170403d80c50cae 0x3a40de41558762) (w 0x11740ec85d302d2 0x11d43d983c3089a 0x1ec2f185e108f2 0x178422985dd02aa)) (q (w 0x1ee2e381550966 0xeac2e940e984f2 0x9c4258805708ba 0x178c1e085e100f6) (w 0x53c226818080af 0x8642ec80570966 0x9c42e682030bc6 0x1784074800500f6)))) (q (q (q (w 0x194409a85dc80af 0x176425184ab08a6 0x314260844d036a 0x14ac2b680570bae) (w 0x173410184c10566 0x3a4002807b04e2 0x3a614080578bc2 0x9ac2e5828300ad)) (q (w 0x15e03d82710b9a 0x33411d824312a9 0x13042eb85310f9e 0x5820a7c5c90bb2) (w 0xf0c1f9814f03de 0x1734074836d0976 0x15c2f185e104e2 0x4bc37c405780f6))) (q (q (w 0x3a605181ee80f7 0x46e08d808f0239 0x1a9208ec0090349 0x1a9208ec11d04ee) (w 0x241a0a7c6630012 0x55600681af10ee 0xcd448380230721 0x11a40aa847f066e)) (q (w 0x314259800d093e 0x3d435280090cc6 0x5561d2838a801b 0xfd41a88147058d) (w 0x31425986c50786 0x13e40b680fe828f 0xe6c09d80d70a3a 0x18140ad80090cc6))))) (q (q (q (q (w 0x4bc0d34161823a 0x58437e83a506b2 0x3433d8713028e 0x198a006c6a50d1e) (w 0x58635280091122 0x5842f082790019 0x3635280090cc6 0x29c0a580bf0679)) (q (w 0xee40fb811100da 0xdb400884b70e4a 0x1bf406783ad0782 0x1ac10881c4814f) (w 0x2fc08d80f3115a 0xb1a079c3b7009a 0x147427381c707e6 0x86c25180cd045e))) (q (q (w 0x446347867b0506 0x2c4009819d01c1 0x59c0888119017a 0x1341db80f3015e) (w 0xdf4004866304f2 0x1c4c00c85e1014e 0x38600686f30d4a 0x198c22782d70341)) (q (w 0x2bc49d86a50012 0x642f080090cc6 0x21c19e40f38d4a 0x404355817b0086) (w 0x243c2278025003a 0x1c4c07086d301e6 0x1bcc35280190bc2 0xd943ac4043801a)))) (q (q (q (w 0x21c1eb817b0066 0x6bc0f4877d0216 0x2bc249888d05f2 0x2bc02382db118a) (w 0xdf402188c50926 0x642f08713014e 0x24331800d0de6 0x27407c400d8d4a)) (q (w 0xdc48a8031037e 0x14740fc84f90206 0x4ec06b87ed028e 0x2ec38986fd0736) (w 0x640ad86f3018a 0x90c11385e10cf6 0x1814347800d049a 0x1a940048663023a))) (q (q (w 0xa5c46280c6801b 0x3401bc713048e 0x10ec1c140438cf6 0x3341ca8353020a) (w 0x1b4c05480bf0dfa 0x143c39b854b089e 0x93c13886631262 0x129408e860502ea)) (q (w 0x21e379800d0086 0x54c146801705f5 0x1f402a851102b2 0x5e1a980a10436) (w 0x5c02ac0a90df9 0x9c4331844f0da6 0x6cc04385e10742 0x34347811d0c0a))))))) (q (q (q (q (q (q (w 0xea043c0430de6 0x21c389403b83ee 0x286138800c810f 0xe32053c3ad07b5) (w 0x1c4c0ec80c7057a 0x8842878737010e 0x86c08e86050156 0x198c379868f0086)) (q (w 0x342f0824f0142 0x15fc19583108153 0x9642618495095a 0x86c146822d03ca) (w 0xc2c0378002818f 0x764359857f0dfa 0xab42dc87130986 0x21140b1811f018e))) (q (q (w 0x136c2b580a90742 0x1c8439b85050a96 0x2ac110850f0a2a 0x86c04380a10cc6) (w 0x1afc3798043094a 0xab4347811d0c0a 0x1543694043801a 0x15600683a30736)) (q (w 0x554066836f0a35 0x592043c3590782 0xc3a050c00d055a 0x1f40ac80a1051a) (w 0x1f4404386fd09ea 0x16e4422871300aa 0x143c39b84a50086 0x86c08e86050442)))) (q (q (q (w 0x3141ed40558d1e 0x5d41a78355078e 0x21c1c68136810f 0x1c4c110850f0e6e) (w 0x10c00680550bc2 0x20202ac68f0436 0x7040ba834f018a 0x27c2f0824f02ea)) (q (w 0x4743028055012a 0x340598043001a 0x10c01b867a8087 0x99c352400d801a) (w 0x9ac3314037801a 0x3600680370012 0x1bcc00c82710d49 0x342288624806f))) (q (q (w 0x189443785468087 0x3446c4055801a 0x59c07d83888103 0xf0c163806b00c6) (w 0x1a9404086c508f2 0x4c03b84c480d7 0x9436281d10e76 0x9a403281d30a8e)) (q (w 0x12c402a806b048a 0x3413c826b0c4a 0x604019401384e2 0x1c4c13c80130966) (w 0x4e02180370bc2 0x1894072845103c5 0x8340024033801a 0x10e23d8004806f))))) (q (q (q (q (w 0x74a02ac47d0009 0x754108406b83aa 0x21e13e80048103 0x12050c1d508fd) (w 0x75402940a988ee 0x2ce160800480a7 0x182002c1cb0009 0x7540e1406183aa)) (q (w 0x1bbc0a486a0818f 0x27412f84c481c3 0xf0c1b183230976 0x8c406d87d90d32) (w 0x7434a8611004a 0x1a9c22e845f089a 0x3431240e58982 0x174c00c86c8801b))) (q (q (w 0x1f5c05c85e481e7 0x10242ba8747055e 0x17f207cc21506ce 0x4fc3e940fb838e) (w 0x91406780e312ca 0x152c024806c81c7 0x4062b587290ad2 0x12ec11b83f31001)) (q (w 0x12408083330f2a 0x15ac39485690a96 0x60a024c39506be 0x68c02741018786) (w 0xfcc00180fa8207 0xa0414784bb00de 0x152c39b8587045e 0x1ee40ec84090ad2)))) (q (q (q (w 0x2b401b81ba8007 0xde028824b0926 0x79409084af04b1 0x8b4015805900ea) (w 0x1cdc10a80eb0506 0xdc2f540598a0a 0x427f850900b2 0x26c2f281890072)) (q (w 0x1d1c0c782230f62 0x181c20485690aea 0x17bc01480190b82 0x8743dc85f10b0e) (w 0x1022000c5ed042a 0x17b400080b70586 0xd0c0b881bc8003 0x1334001801d019a))) (q (q (w 0x61c04a81d901b6 0x26c0c886070bca 0x62c10f82af0442 0x3e42ba85eb0e8e) (w 0x17c42c380b70812 0x85407587b906ce 0xe00086010bda 0x180400180290165)) (q (w 0x63dc821d0002 0x181414084c11255 0x234c49d855d0212 0x15d4297883b11ce) (w 0x17043dc82450812 0x42f4883b0032 0x15740bc80608007 0x223406f83950946)))))) (q (q (q (q (q (w 0x17941658051019e 0x91413480650006 0x642e087f10f72 0x42f4883b0c0e) (w 0xe20485690a96 0xc2f588e90c09 0x17b420485750a5e 0x42f4883b0fe2)) (q (w 0xe13385ee8003 0x30400040378002 0x413585e901aa 0xe620485750e8e) (w 0x1bc1e184810259 0xa2c15c805f00f2 0x57c10185f91216 0x181423c84750982))) (q (q (w 0x61c09c84cd08e6 0x87c04d81910c0e 0x84c01c86010166 0x161c01b826b0bd2) (w 0x14bc00087b90be2 0x15c426985750e8e 0x117c2f240378812 0x181400c85c100fe)) (q (w 0x1ee401b85eb0002 0xd22000c0010006 0xe026829d0192 0x1eec30081350be9) (w 0x181422680010bf6 0x23ea01bc27b0003 0x21c00040218042 0x166229800c8073)))) (q (q (q (w 0x2ac02fc26f0001 0x92c05c80fc80c3 0x1be226800c80cb 0x23dc313829100ca) (w 0x23dc03740658cfa 0x8c43a5809080df 0x40a03ac20f004a 0x1bd400c86a7048e)) (q (w 0x1942f1806f00ea 0x23dc313867d0522 0x1be498800080cb 0x3b41dc87c709ed) (w 0x1e61d7800280eb 0xcf203fc0750965 0xf5c08d8047009a 0x11e3538175049e))) (q (q (w 0x11c127808d01a1 0x11e02680210d4e 0xe5434880610fa1 0x11c00186ff05ba) (w 0x1994109822505d6 0x113423c80650042 0x1d403f80430dea 0x1aaa001c1b3001a)) (q (w 0x11340128003076e 0x1a9a001c1b3001a 0x9bc348827711d2 0x14bc3a3806f00ca) (w 0x1b541ce84ab0aea 0x113401280030fb2 0x194010866501d6 0x1fc02181b3001a))))) (q (q (q (q (w 0x6c402340038dea 0x1b5402683b701a2 0x1f74353824f08ba 0x34032822b0006) (w 0x1fc23c80750366 0x28c22e86d48007 0x11e427b8003008f 0x6cc006807f08ea)) (q (w 0x23ec0d9800d125e 0xa2c14483168007 0x1bfc01382730cde 0x7b405d80010cd6) (w 0x6c0c38095013e 0x1b0c2de821f0e5a 0x1c4c032821301d6 0x8433280030bc6))) (q (q (w 0x19aa013c6f5018a 0x15ac22684ab026a 0x199407580270e42 0x1bd400187130042) (w 0x1a441418932804f 0x405b80c10d4e 0x19940328027010e 0x1c3400185e30042)) (q (w 0x843328213005a 0x9e00185e300ca 0xc62030c0750e19 0x5c37f83ab079a) (w 0x113422e80250daa 0x13dc28788f70e6e 0x11d423c89470002 0x99c259869104ee)))) (q (q (q (w 0x1a9c03283a100c2 0x1c3401086650fba 0xc2f18713004e 0x11e402384f68007) (w 0xc37a838508ea 0xe3ed87130e1a 0x2010c1dd0055 0x1304006402782d6)) (q (w 0x11e22e800c8057 0x1961db80618c2a 0x54430682450091 0xc3ad813d05ba) (w 0xe5425180190b86 0x183c4248061001a 0xafa024c13304d6 0x153c08780e30016))) (q (q (w 0x39c08b80bd0162 0x2e30e824500ca 0x2c30688e90019 0xbe2005c5750a5e) (w 0x45c03b80bd0162 0x183412280650fa6 0x2c25588a30942 0x187400c85c30006)) (q (w 0x18640b980328017 0x7dc07683b90552 0x12dc1b6801101c6 0xe4c1ce83c10c2a) (w 0x9ac307802b0016 0x642e182ad0266 0x212400180490c3a 0x113409a86208017))))))))) (q (q (q (q (q (q (q (w 0x34023861500b2 0x20fa005c00b0c36 0xee42f9401181d6 0x50c34e402b81da) (w 0x11e07986948067 0x12630880190c35 0x50406180bb01e1 0x1be04e818480cb)) (q (w 0xd203ac3cd014d 0xf04001407f816a 0x24607a8651011b 0x2441b9832d07b1) (w 0xadc1ac8393077e 0xe2a048c0f50ca2 0x6dc047809b811a 0xd6447880bb039a))) (q (q (w 0xe4c04880c500b6 0x16e15b80f50ca2 0x156a047c013029d 0x6b4238409181be) (w 0x29e14f80028147 0x23a056c2710d41 0x23a05ac2ad06ee 0x1b2415680c388ba)) (q (w 0x10439d85a28193 0x943ec809d0ac6 0xc03380c9016a 0x20404183e0813b) (w 0xc0c18283010592 0xf142b18433000a 0x1c424f81fb06c6 0x943ec81a1055a)))) (q (q (q (w 0x2d404e81e10192 0x10406440058006 0x36c05a4071816a 0xbcc39d85628103) (w 0x1c404085a3000a 0x2d406480250fb2 0x1422f861a800b 0x6e2002c2ad011e)) (q (w 0x14a439b872112be 0x1c610980eb0a4e 0x14156844d011d 0x206141822c800b) (w 0x20e002801900ad 0x12ca04ec0a90709 0x2741a1805507d6 0x2d62298008813b))) (q (q (w 0x21c00080c10131 0x3ac25585750e8e 0x12cc00484c10086 0x21e04e83dd00ae) (w 0xe6c02d812f11d5 0xc05a80870726 0x2741ee80570966 0x21e00c800501ea)) (q (w 0x27604382030011 0x2743c78193010d 0x276086815b013e 0xe4c1cd807b00b5) (w 0x1ec09e870a80f7 0x6400280eb0006 0x1c2a04ec09d02b6 0x27404340c98982))))) (q (q (q (q (w 0x6403d8004813b 0x16c4043801f0006 0x1a2a00fc0c90d6e 0x274000801f04de) (w 0x3a402d401f816a 0x1ee00f8019000a 0x21a04ec3c30005 0x2d603d80eb027a)) (q (w 0x21bc1a184730201 0x1ec00f886d012e 0xc00c80050766 0x2d40ad8001010e) (w 0xdf417b40098012 0x198a00cc0cf041e 0xee41a1401f8026 0x1434d407b8966))) (q (q (w 0x25e1db80f6810f 0x122a05ac3b70671 0x943ec40d18486 0x36e251876081ab) (w 0x1f3a040c21b0101 0x93c06940e3872a 0x13e00c804e81a7 0xa00bc397002d)) (q (w 0x1a400140e7852e 0x3a6153800280d3 0xa078c2990005 0xa8400140f38536) (w 0x19e033800281eb 0xa07bc3c70005 0x12ec00140f98972 0xe25b800281f7)))) (q (q (q (w 0x207ec2770001 0x4a409140018762 0x40e09481248203 0x32a029c12900a5) (w 0x4a401440cb8252 0x41622f814e8053 0xee001803b01f5 0x42614083f301f5)) (q (w 0xc4a044c34d0111 0x3ea085c34705be 0x29c07c410d814e 0x40e0818262821f) (w 0x41201dc09d0075 0x3943504105843a 0x26a072c4ab08a6 0x3ea04dc359074a))) (q (q (w 0x3c4036411181ce 0x23401e40f181e6 0x45e0468002807b 0x32082c1050c21) (w 0xb42006c2b30406 0x24da08cc3610fb2 0x3e208ec3ad01ee 0x29c11d411f81ce)) (q (w 0x48e28f86208243 0x1941f0412590d2 0x4ac182830101a2 0x26c01e808d0046) (w 0x16c1cd86f90176 0x4942ee80c50726 0x80c38540238246 0x3fc272852b0572)))))) (q (q (q (q (q (w 0x56c064838b019a 0x4cc04a83a506b2 0x8c01b81250bba 0xf604680c50176) (w 0x17740ad813d0265 0x128c0118037024a 0x8e385803d0df2 0xa0411d85430121)) (q (w 0x4cc0d9888d001a 0x8c07082450192 0xfcc0714037855a 0xa0411d80fb019a) (w 0x14bc01b862102ae 0x128c1ca80db0aea 0x91400280c90266 0xde156802301c2))) (q (q (w 0x1dc2ad80bd0261 0x1f4c310893b08a2 0x91401b86f9019e 0xde156802301c2) (w 0x66406681270df1 0x15b4116822f01b6 0x34293852b0e6e 0x147c25282830436)) (q (w 0x32409980370cee 0x1a2a006c023000a 0x36056800d04d6 0x8e0a6838f11d9) (w 0x1be403c80450215 0x113448a85dd0726 0x1c2c01687d101b6 0x66a016c00d0cbe)))) (q (q (q (w 0x177400b86f9011a 0x245422e834707c6 0x151c006865f0e16 0x33405f40378772) (w 0x34c140851b049e 0x2d433b85470c42 0x20f437c845d0d9e 0x5d4110851509b6)) (q (w 0x1c2c377800d0cbe 0x19c08b86f8807b 0xe8401887f906a6 0x854055803d0bba) (w 0x12cc34580fd07a2 0x8c006865f04ce 0xc62011c3850dde 0x32a022c3ab011a))) (q (q (w 0xedc16c811b002a 0x1b3c3b5804d03d6 0x45c22e85330df2 0x118c23384db062a) (w 0x23b428a83d307aa 0x2ac01b8931007a 0x3f438586b706ce 0x85401180b7018e)) (q (w 0x3432f82670d16 0x2e433b8175049e 0x3c416240158246 0x23407b88ad06aa) (w 0x1bbc1a7820907b6 0x2e41278175002a 0x5601184b10246 0x1be447684690089))))) (q (q (q (q (w 0x48c0d98017006e 0x1cdc01180b7018e 0x264385845d0a1e 0x99c3458031122a) (w 0x542ee800d0cbe 0x51433b401781fa 0x5e0918031002e 0xa340ac81d701f5)) (q (w 0x35c27a807d0502 0x27c10a839b0062 0x143c39b88450a96 0x6aa01bc0eb0132) (w 0x1be41ac811708ce 0x197c48a82fd006e 0xde34580c7001a 0xd54018806901dd))) (q (q (w 0x44408f80e701ee 0x1bbc01b8677048e 0x48c00a85dd002e 0x8c13380fd016e) (w 0x3b41dc88ec802b 0x82c06e8006802f 0x45c03c807300ce 0x11341c983950df2)) (q (w 0x1a2c10a87d105d2 0x2ac2a386210182 0xe432f80090bba 0x54350800d0192) (w 0x59c08040238e16 0xd6c04e83cf07b6 0x304054805511da 0x3141a78209070a)))) (q (q (q (w 0x242ee80230dde 0x54350800d0cbe 0x45c40740238072 0x5c00280670a8a) (w 0x32432f83d1018a 0x1600a86a1001a 0x3d40af80af00e1 0xbc07c80350502)) (q (w 0x1d4476401780ce 0xae401686f902a2 0x1f44295856b072a 0x24c405584d90e42) (w 0x84c06480090bba 0xc4a016c00d0cbe 0x31c05080930662 0x5c01686ef070a))) (q (q (w 0x11341db804d000a 0x197c00485dd05d2 0x34011870b0406 0x147c31080150d42) (w 0x37c081400580be 0x48403181f1013a 0x92c100837f01f6 0x1433b80a7021e)) (q (w 0x177428f862100be 0x1a84006865f0012 0x141c0104005802a 0x22c08a84c9015e) (w 0x5f406680950036 0x2042e8872d11ba 0xedc02687370e42 0xba422685270a52))))))) (q (q (q (q (q (q (w 0x147c43e82830c42 0x177407586b70b62 0x1c2c101865f0012 0x1a8400680c90046) (w 0x16002868b002a 0xba422683710c41 0x1c2c00286770a8e 0x5435080090bba)) (q (w 0x2ba002c00d0cbe 0x1a4036400980d2 0x142a38058801b 0x1a4074806c800b) (w 0x5600180fb012e 0x1a1a00dc09d07bd 0x3e2010c65b04d6 0x19c01a402380ce))) (q (q (w 0xcf41ef402d805e 0xc620f8004805f 0x1201ac4310009 0xb94002403788f2) (w 0xf623a80048073 0x12026c74b0009 0xb9c002405590b2 0x16e219800480b3)) (q (w 0x12031c2250009 0x4e400240658226 0x7600e800480e3 0x12012c0250009) (w 0x9940024077841e 0x106020800480f3 0x1203ec7d90009 0x8c4002405d80ba)))) (q (q (q (w 0x22e43b80048103 0x12048c1950009 0x13c002409381aa 0x2560598004809f) (w 0x12021c0430009 0x46400240198032 0x13e121804e800b 0x182045c08b0599)) (q (w 0x1cec04540619202 0x18c01e805906b6 0x136012804d00e2 0x16601b803d0685) (w 0x1e603480a500f1 0x23403980050109 0x41c3264005804a 0x47404b800c80e7))) (q (q (w 0x196c4b4808d039e 0x28c016400d804a 0x21601280670152 0x12022c0450c39) (w 0x4242bd4005853a 0x22e39b854b09ea 0x3ec011809d0685 0x14c02580888047)) (q (w 0xd8c040404b80fa 0xd0c15d803f0646 0x12c02a8035007a 0x8c07980f106aa) (w 0x9403c801d02d2 0x7607e80b7009a 0x1c402c80ed0035 0x8c0788177069a))))) (q (q (q (q (w 0xdc1c7401b8082 0x6c00e8060807f 0x3ec1f980d88037 0xa04144815d0a96) (w 0x1d6c10c87810ad2 0x13041018353072a 0x134043864d0042 0x22c019401d812a)) (q (w 0xf6a010c08700ae 0x5c01585f3013a 0x2bc047803f0d3a 0x17c498850f0042) (w 0x1341098095010e 0x1d6c072401780f2 0x841db8017072a 0x24c428787210ad6))) (q (q (w 0x23c043801d0426 0xbf402f8255009a 0xa040114017800a 0x19a433982030432) (w 0xfc0088005002e 0x254026808f010e 0x4622e8652800b 0x2bc07680750d95)) (q (w 0x1a54023833f0eb6 0x23c043803f08ba 0x1d1c49884b4802f 0xf400880170aea) (w 0x21c0128005006a 0x17c03c804d011e 0xcf41838062800b 0xd0c07683df07b6)))) (q (q (q (w 0x7d407b800300ce 0x1401182a90e4a 0x182a002c03f00f2 0x1cdc022401188be) (w 0x1f44287845f072a 0x2ac01282131262 0x5c22f860c802f 0x21c00881050982)) (q (w 0x17c0308017809a 0x76002804d011e 0x1cc10282190019 0x23c043860b0c9a) (w 0x3b403d400d809a 0x8602180850966 0x2741db802707b5 0xf408283430106))) (q (q (w 0x3400b80010966 0xfc0118281011e 0x36026801b000a 0x20c04e802707bd) (w 0x12cc01e81050686 0xa401f804d0002 0x84006833d0022 0x1400e80230e4a)) (q (w 0x13401f801b011e 0x16012806e8003 0xba006c73b0121 0x27407d872503ea) (w 0xb34049800701da 0x9ac0358005001a 0x18c01b803d00f2 0x9c4012809500e2)))))) (q (q (q (q (w 0x2400140058002 0xe076809d07b6 0x134009845f0015 0x1fa000c001000a) (w 0x170a002c02500d2 0xdc400c40078092 0x90c03288348013 0x2e028804f035e)) (q (w 0x242006c2cd00b5 0x46040807106c6 0x2041b1818505a1 0x1f4016800f00d6) (w 0x17c082805100ee 0x940208095000a 0x30c023400f8002 0x3e026800f0027))) (q (q (w 0x1a64014809d0219 0x2540828051005a 0x193400780010082 0x4c02680830036) (w 0xc4a007c04d0036 0x1b4006834d0072 0xd9407b816f03ce 0x1740028003002a)) (q (w 0x1340128011076e 0x182002c001001e 0x14000800f0012 0x26004800a800b) (w 0x1e026845f000d 0x239c058800306c9 0x7c00383b700ba 0x204138821d009a)))) (q (w 0x18400080050012 0x600080050012 0xea001c0310685 0xd2000c001064e) (w 0xfc00080590006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h48 h52 h58 h60 h63 h82 h89 h94 h116 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455115 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1196,Z2420,Z3974⟩,⟨(R u71 Z367 71),Z1553,Z2806,Z4054⟩,⟨(R Z570 u28 28),Z1845,Z3452,(R Z4147 u48 48)⟩,⟨(R u65 Z849 65),Z2193,Z3892,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2523 121),Z3993⟩,⟨Z453,Z1594,(R u60 (R u57 Z3001 57) 60),Z4073⟩,⟨(R Z621 u5 5),(R u101 Z1892 101),Z3609,(R Z621 u5 5)⟩,⟨Z947,(R u60 Z2239 60),Z3919,Z947⟩⟩,⟨⟨Z180,(R (R Z1393 u89 89) u123 123),(R (R Z2642 u116 116) u123 123),Z4011⟩,⟨Z482,(R u94 Z1644 94),(R u60 Z3282 60),(R Z4096 u120 120)⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1999 71) 101),Z3665,(R u71 Z736 71)⟩,⟨(R (R Z1020 u82 82) u116 116),(R u37 Z2287 37),Z3939,(R (R Z1020 u82 82) u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1476 94),(R u60 (R u52 Z2667 52) 60),Z4029⟩,⟨Z523,Z1752,Z3359,Z4122⟩,⟨(R Z780 u48 48),(R u121 Z2106 121),Z3829,(R Z780 u48 48)⟩,⟨(R u7 Z1135 7),Z2366,(R Z3956 u120 120),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1209,Z2463,Z3980⟩,⟨Z386,Z1558,(R Z2855 u120 120),(R Z4058 u48 48)⟩,⟨Z575,(R Z1865 u116 116),Z3505,Z4153⟩,⟨Z873,(R Z2217 u123 123),Z3898,Z873⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1338 u82 82) u89 89) u122 122),Z2537,Z3999⟩,⟨Z457,Z1600,(R u60 (R u52 Z3069 52) 60),Z4080⟩,⟨Z652,(R u101 (R Z1904 u69 69) 101),Z3615,Z652⟩,⟨Z958,Z2253,Z3923,Z958⟩⟩,⟨⟨Z185,Z1426,(R u52 Z2648 52),Z4017⟩,⟨Z487,(R u37 (R u1 Z1672 1) 37),Z3319,Z4105⟩,⟨(R u71 Z746 71),Z2050,Z3713,(R u71 Z746 71)⟩,⟨Z1038,(R u101 Z2313 101),Z3943,Z1038⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1531 94),(R u101 Z2732 101),Z4035⟩,⟨Z535,Z1758,Z3386,(R Z4131 u63 63)⟩,⟨Z794,(R Z2140 u58 58),Z3858,Z794⟩,⟨(R u71 Z1163 71),(R u126 Z2371 126),Z3962,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1232 u120 120),(R Z2482 u128 128),Z3984⟩,⟨(R u65 Z418 65),(R Z1579 u63 63),(R u57 Z2921 57),(R Z4064 u63 63)⟩,⟨Z583,(R Z1869 u116 116),Z3564,(R Z4161 u63 63)⟩,⟨Z881,(R Z2222 u123 123),Z3903,Z881⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1365 u28 28),(R (R (R Z2589 u82 82) u116 116) u122 122),Z4003⟩,⟨Z469,(R (R Z1627 u28 28) u30 30),(R u126 (R u94 Z3204 94) 126),Z4087⟩,⟨(R u94 Z684 94),(R u101 Z1934 101),Z3620,(R u94 Z684 94)⟩,⟨Z969,Z2260,Z3927,Z969⟩⟩,⟨⟨(R Z296 u69 69),(R Z1443 u124 124),(R u60 (R u52 Z2656 52) 60),Z4021⟩,⟨Z497,(R u101 (R u65 Z1703 65) 101),Z3324,Z4109⟩,⟨Z758,Z2064,Z3724,Z758⟩,⟨(R Z1072 u69 69),Z2329,Z3947,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z335 7),(R u126 (R u94 Z1539 94) 126),(R Z2748 u125 125),Z4041⟩,⟨Z544,Z1765,Z3432,Z4135⟩,⟨Z801,Z2152,Z3862,Z801⟩,⟨(R u71 Z1171 71),Z2377,Z3966,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R Z2486 u128 128),Z3989⟩,⟨Z446,Z1588,(R u57 Z2928 57),Z4069⟩,⟨Z596,(R u37 Z1880 37),Z3572,Z596⟩,⟨Z917,(R u60 Z2231 60),Z3910,Z917⟩⟩,⟨⟨Z155,(R (R Z1389 u89 89) u123 123),Z2594,Z4007⟩,⟨Z477,(R (R Z1632 u28 28) u30 30),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4092⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1971 7) 37),Z3645,(R u7 Z713 7)⟩,⟨Z1004,(R Z2274 u124 124),(R Z3931 u120 120),Z1004⟩⟩,⟨⟨(R u7 Z314 7),(R Z1469 u30 30),(R u60 (R u52 Z2662 52) 60),Z4025⟩,⟨Z512,Z1735,Z3333,Z4115⟩,⟨Z769,(R u121 Z2093 121),Z3754,Z769⟩,⟨(R Z1102 u30 30),Z2356,Z3952,(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 Z343 7),(R u126 (R u94 Z1544 94) 126),(R u126 Z2796 126),Z4045⟩,⟨Z550,Z1814,Z3437,Z4141⟩,⟨Z805,(R Z2168 u122 122),Z3868,Z805⟩,⟨Z1182,Z2411,Z3970,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1197,Z2424,Z3975⟩,⟨(R u71 Z368 71),Z1554,Z2843,Z4055⟩,⟨(R Z571 u28 28),Z1846,Z3469,(R Z4148 u48 48)⟩,⟨(R u65 Z853 65),Z2194,Z3895,(R u65 Z853 65)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1312 u28 28) u58 58),(R u121 Z2525 121),Z3994⟩,⟨Z454,Z1595,(R u60 (R u57 Z3002 57) 60),Z4074⟩,⟨(R Z646 u69 69),(R u101 Z1898 101),Z3610,(R Z646 u69 69)⟩,⟨Z948,(R u60 Z2243 60),Z3920,Z948⟩⟩,⟨⟨Z181,Z1422,(R (R Z2644 u116 116) u123 123),Z4012⟩,⟨Z484,(R u94 Z1646 94),(R (R (R Z3288 u48 48) u62 62) u63 63),(R Z4101 u63 63)⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z2000 71) 101),Z3666,(R u71 Z739 71)⟩,⟨(R Z1021 u116 116),Z2299,Z3940,(R Z1021 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1499 u89 89) u125 125),Z2700,(R Z4030 u120 120)⟩,⟨Z525,Z1753,Z3382,(R Z4124 u120 120)⟩,⟨Z788,(R u121 Z2109 121),Z3830,Z788⟩,⟨(R u7 Z1137 7),(R u126 Z2367 126),(R Z3959 u63 63),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1213,Z2465,Z3981⟩,⟨(R u1 Z389 1),Z1559,(R Z2856 u120 120),Z4059⟩,⟨Z576,Z1866,Z3512,(R Z4154 u120 120)⟩,⟨Z875,(R Z2219 u123 123),Z3900,Z875⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1341,Z2541,Z4000⟩,⟨Z459,Z1603,(R u60 (R (R Z3075 u28 28) u58 58) 60),Z4083⟩,⟨Z661,(R u37 Z1910 37),Z3616,Z661⟩,⟨Z961,Z2254,Z3924,Z961⟩⟩,⟨⟨Z186,Z1428,(R u60 (R u52 Z2649 52) 60),Z4018⟩,⟨Z491,(R u37 (R u1 Z1677 1) 37),Z3321,Z4106⟩,⟨(R u71 Z748 71),Z2052,Z3716,(R u71 Z748 71)⟩,⟨Z1054,(R u101 Z2317 101),Z3944,Z1054⟩⟩,⟨⟨(R u71 Z330 71),(R u126 (R u94 Z1533 94) 126),(R u101 Z2736 101),Z4037⟩,⟨Z538,Z1760,Z3390,Z4132⟩,⟨Z797,(R Z2141 u58 58),Z3859,Z797⟩,⟨(R u71 Z1165 71),(R u126 Z2372 126),Z3963,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1239 57),Z2483,Z3986⟩,⟨(R u65 Z431 65),Z1584,(R u57 Z2922 57),Z4066⟩,⟨Z593,(R Z1870 u116 116),Z3566,(R (R Z4164 u63 63) u120 120)⟩,⟨Z882,Z2223,Z3904,Z882⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1373,(R (R (R Z2591 u82 82) u116 116) u122 122),Z4004⟩,⟨Z470,(R (R Z1628 u28 28) u30 30),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z4088⟩,⟨(R u94 Z690 94),(R u101 Z1936 101),Z3632,(R u94 Z690 94)⟩,⟨Z970,Z2262,Z3928,Z970⟩⟩,⟨⟨(R Z298 u69 69),(R Z1446 u124 124),(R u60 (R u52 Z2658 52) 60),Z4022⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),Z3325,(R Z4110 u120 120)⟩,⟨Z759,(R u57 Z2067 57),Z3733,Z759⟩,⟨(R Z1073 u69 69),Z2336,Z3948,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1540 94),Z2753,Z4042⟩,⟨Z545,Z1788,Z3433,(R Z4136 u120 120)⟩,⟨Z802,(R Z2164 u122 122),Z3863,Z802⟩,⟨(R u71 Z1172 71),Z2382,Z3967,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1248 57),(R Z2487 u128 128),Z3990⟩,⟨Z450,Z1589,(R (R u57 Z2929 57) u58 58),Z4070⟩,⟨Z597,(R u37 (R Z1888 u5 5) 37),Z3574,Z597⟩,⟨Z940,(R u60 Z2233 60),Z3913,Z940⟩⟩,⟨⟨Z161,(R (R Z1390 u89 89) u123 123),(R u52 Z2604 52),Z4008⟩,⟨Z479,(R u94 Z1633 94),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4093⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1973 7) 37),Z3649,(R u7 Z722 7)⟩,⟨(R Z1017 u82 82),Z2276,(R Z3932 u120 120),(R Z1017 u82 82)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1470 u30 30),(R u52 Z2663 52),Z4026⟩,⟨Z514,Z1749,Z3337,Z4116⟩,⟨Z770,(R u121 Z2096 121),Z3756,Z770⟩,⟨(R u94 Z1117 94),(R u126 Z2358 126),(R Z3953 u48 48),(R u94 Z1117 94)⟩⟩,⟨⟨(R u71 Z361 71),(R u126 (R u94 Z1545 94) 126),(R u126 Z2797 126),(R Z4046 u120 120)⟩,⟨Z553,Z1817,Z3439,Z4142⟩,⟨Z811,(R Z2169 u122 122),Z3875,Z811⟩,⟨Z1184,Z2414,Z3971,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1200,Z2427,(R Z3976 u120 120)⟩,⟨(R u71 Z369 71),Z1555,Z2847,Z4056⟩,⟨(R Z572 u28 28),Z1848,Z3488,(R (R Z4149 u48 48) u120 120)⟩,⟨(R (R Z859 u82 82) u89 89),Z2195,Z3896,(R (R Z859 u82 82) u89 89)⟩⟩,⟨⟨Z88,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2529 121),(R Z3995 u120 120)⟩,⟨Z455,Z1597,(R u60 (R u57 Z3003 57) 60),(R Z4075 u120 120)⟩,⟨(R Z647 u69 69),(R u101 Z1899 101),Z3613,(R Z647 u69 69)⟩,⟨Z950,Z2250,Z3921,Z950⟩⟩,⟨⟨Z183,Z1423,(R (R Z2645 u116 116) u123 123),(R Z4013 u120 120)⟩,⟨Z485,(R Z1657 u128 128),Z3317,(R Z4102 u63 63)⟩,⟨(R u71 Z740 71),Z2011,Z3670,(R u71 Z740 71)⟩,⟨(R (R Z1022 u82 82) u116 116),(R u101 Z2307 101),Z3941,(R (R Z1022 u82 82) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1529 94),(R u37 Z2719 37),(R Z4033 u63 63)⟩,⟨Z526,Z1754,Z3384,(R Z4125 u120 120)⟩,⟨Z790,Z2112,Z3833,Z790⟩,⟨(R u7 Z1141 7),Z2368,Z3960,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,Z2466,Z3982⟩,⟨(R u1 Z398 1),Z1564,Z2883,Z4060⟩,⟨Z577,(R Z1867 u116 116),Z3528,(R Z4157 u63 63)⟩,⟨Z876,(R Z2220 u123 123),Z3901,Z876⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1363 u28 28),Z2573,Z4001⟩,⟨Z460,Z1606,(R u57 Z3123 57),Z4085⟩,⟨(R Z673 u30 30),(R u101 Z1932 101),Z3617,(R Z673 u30 30)⟩,⟨Z964,Z2256,(R Z3925 u48 48),Z964⟩⟩,⟨⟨Z187,Z1434,(R u60 (R u52 Z2652 52) 60),Z4019⟩,⟨Z493,(R u101 (R u65 Z1692 65) 101),Z3322,(R Z4107 u48 48)⟩,⟨(R u71 Z749 71),Z2055,Z3718,(R u71 Z749 71)⟩,⟨Z1060,(R u101 Z2320 101),Z3945,Z1060⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u126 (R u94 Z1535 94) 126),(R u101 Z2738 101),Z4038⟩,⟨Z540,Z1761,Z3422,(R Z4133 u48 48)⟩,⟨Z799,(R Z2143 u58 58),Z3860,Z799⟩,⟨(R u71 Z1167 71),Z2373,Z3964,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1242 57),(R Z2484 u128 128),Z3987⟩,⟨Z440,Z1585,(R u57 Z2924 57),Z4067⟩,⟨Z594,(R u37 Z1873 37),Z3569,Z594⟩,⟨Z884,(R u60 Z2226 60),Z3906,Z884⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1384,(R (R Z2592 u82 82) u122 122),Z4005⟩,⟨Z473,(R (R Z1629 u28 28) u30 30),Z3257,(R Z4090 u48 48)⟩,⟨Z700,(R u101 Z1937 101),Z3635,Z700⟩,⟨(R u52 Z986 52),Z2264,Z3929,(R u52 Z986 52)⟩⟩,⟨⟨(R u7 Z304 7),Z1447,(R u52 Z2660 52),Z4023⟩,⟨Z500,Z1712,Z3328,(R Z4113 u63 63)⟩,⟨Z761,(R u57 Z2070 57),Z3745,Z761⟩,⟨Z1076,Z2347,Z3949,Z1076⟩⟩,⟨⟨(R u7 Z340 7),(R u126 (R u94 Z1541 94) 126),(R u126 Z2784 126),(R Z4043 u48 48)⟩,⟨Z546,Z1799,Z3434,(R Z4139 u63 63)⟩,⟨Z803,(R Z2166 u122 122),Z3864,Z803⟩,⟨(R u71 Z1174 71),(R (R Z2406 u48 48) u63 63),Z3968,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,(R u121 Z2516 121),Z3991⟩,⟨Z451,Z1590,(R u121 Z2942 121),Z4071⟩,⟨Z598,(R u101 Z1890 101),Z3578,Z598⟩,⟨Z944,(R u60 Z2237 60),Z3914,Z944⟩⟩,⟨⟨Z164,(R (R Z1391 u89 89) u123 123),Z2632,Z4009⟩,⟨Z480,(R u94 Z1634 94),(R (R Z3262 u123 123) u128 128),Z4094⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),Z3661,(R u7 Z725 7)⟩,⟨(R (R Z1018 u82 82) u116 116),(R u37 Z2278 37),(R Z3937 u63 63),(R (R Z1018 u82 82) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1471 u30 30),(R u60 (R u52 Z2664 52) 60),(R Z4027 u48 48)⟩,⟨Z519,Z1750,Z3339,(R Z4118 u48 48)⟩,⟨Z772,(R u121 Z2100 121),Z3763,Z772⟩,⟨Z1129,(R u126 Z2361 126),Z3954,Z1129⟩⟩,⟨⟨(R u71 Z365 71),(R u126 (R u94 Z1546 94) 126),(R u126 Z2799 126),(R Z4049 u63 63)⟩,⟨Z559,Z1818,Z3443,(R Z4143 u120 120)⟩,⟨(R u1 Z814 1),Z2170,Z3881,(R u1 Z814 1)⟩,⟨Z1191,Z2415,Z3972,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1202,Z2434,(R Z3979 u63 63)⟩,⟨(R u71 Z370 71),Z1556,Z2850,Z4057⟩,⟨Z573,Z1855,Z3500,(R (R Z4152 u48 48) u63 63)⟩,⟨Z869,Z2207,Z3897,Z869⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1326 94),(R u121 Z2532 121),(R Z3998 u63 63)⟩,⟨Z456,Z1598,(R u57 Z3015 57),(R Z4078 u63 63)⟩,⟨(R Z651 u69 69),(R u101 Z1901 101),Z3614,(R Z651 u69 69)⟩,⟨Z952,Z2251,Z3922,Z952⟩⟩,⟨⟨Z184,Z1425,(R Z2646 u123 123),(R Z4016 u63 63)⟩,⟨Z486,(R u37 (R u1 Z1666 1) 37),Z3318,Z4103⟩,⟨(R u71 Z745 71),Z2048,Z3708,(R u71 Z745 71)⟩,⟨Z1032,(R u101 Z2311 101),Z3942,Z1032⟩⟩,⟨⟨(R u71 Z327 71),(R u126 (R u94 Z1530 94) 126),(R u101 Z2729 101),Z4034⟩,⟨Z529,Z1755,Z3385,(R Z4130 u63 63)⟩,⟨Z791,Z2117,Z3854,Z791⟩,⟨(R u71 Z1161 71),(R u126 Z2369 126),Z3961,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1225,Z2470,Z3983⟩,⟨(R u65 Z415 65),Z1565,(R u57 Z2919 57),(R Z4061 u120 120)⟩,⟨Z580,(R Z1868 u116 116),Z3563,(R Z4158 u120 120)⟩,⟨Z879,(R Z2221 u123 123),Z3902,Z879⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1364 u28 28),(R (R Z2588 u116 116) u122 122),Z4002⟩,⟨Z467,Z1616,(R u57 Z3124 57),Z4086⟩,⟨(R u94 Z681 94),(R u101 Z1933 101),Z3619,(R u94 Z681 94)⟩,⟨Z966,Z2258,(R Z3926 u48 48),Z966⟩⟩,⟨⟨Z189,Z1437,(R u60 (R u52 Z2655 52) 60),Z4020⟩,⟨Z496,(R u101 (R u65 Z1698 65) 101),Z3323,Z4108⟩,⟨(R u71 Z751 71),(R Z2060 u120 120),Z3722,(R u71 Z751 71)⟩,⟨(R Z1070 u69 69),(R Z2325 u125 125),Z3946,(R Z1070 u69 69)⟩⟩,⟨⟨Z334,(R u126 (R u94 Z1536 94) 126),(R u101 Z2742 101),Z4040⟩,⟨Z541,Z1763,Z3427,Z4134⟩,⟨Z800,Z2145,Z3861,Z800⟩,⟨(R u71 Z1169 71),(R u126 Z2374 126),Z3965,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1244 57),(R Z2485 u128 128),Z3988⟩,⟨Z443,Z1586,(R u57 Z2925 57),Z4068⟩,⟨Z595,(R u37 Z1879 37),Z3570,Z595⟩,⟨Z887,Z2227,Z3908,Z887⟩⟩,⟨⟨Z141,(R Z1388 u89 89),(R (R (R Z2593 u82 82) u116 116) u122 122),Z4006⟩,⟨Z476,(R Z1631 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4091⟩,⟨(R u7 Z710 7),(R u101 Z1939 101),Z3641,(R u7 Z710 7)⟩,⟨(R Z991 u28 28),Z2267,Z3930,(R Z991 u28 28)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1468 u30 30),(R u60 (R u52 Z2661 52) 60),Z4024⟩,⟨Z503,Z1726,Z3331,Z4114⟩,⟨Z764,(R u57 Z2074 57),Z3746,Z764⟩,⟨(R Z1098 u30 30),(R (R Z2353 u48 48) u62 62),Z3951,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 Z342 7),(R u126 (R u94 Z1542 94) 126),(R u126 Z2788 126),Z4044⟩,⟨Z547,Z1813,Z3436,(R Z4140 u48 48)⟩,⟨Z804,(R Z2167 u122 122),Z3866,Z804⟩,⟨(R u71 Z1175 71),Z2409,Z3969,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2519 121),(R Z3992 u48 48)⟩,⟨Z452,Z1592,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R Z4072 u48 48)⟩,⟨Z609,(R u101 Z1891 101),Z3589,Z609⟩,⟨Z945,Z2238,Z3916,Z945⟩⟩,⟨⟨Z179,(R Z1392 u123 123),(R (R Z2641 u116 116) u123 123),(R Z4010 u48 48)⟩,⟨Z481,(R u94 Z1635 94),(R (R Z3263 u123 123) u125 125),(R Z4095 u120 120)⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1997 71) 101),Z3663,(R u71 Z733 71)⟩,⟨(R (R Z1019 u82 82) u116 116),(R u37 Z2285 37),(R Z3938 u63 63),(R (R Z1019 u82 82) u116 116)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1475 94),(R u60 (R u52 Z2665 52) 60),Z4028⟩,⟨Z522,Z1751,Z3351,Z4120⟩,⟨Z775,(R u121 Z2102 121),Z3823,Z775⟩,⟨(R u7 Z1132 7),Z2362,Z3955,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1547 94),(R Z2802 u120 120),Z4052⟩,⟨(R Z569 u28 28),Z1822,Z3445,(R Z4146 u63 63)⟩,⟨(R u1 Z817 1),Z2191,Z3890,(R u1 Z817 1)⟩,⟨Z1193,Z2418,(R Z3973 u48 48),Z1193⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
