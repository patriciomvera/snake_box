import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2458062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15638257833) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 3424567) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860061) (lf 125356808634426) (lf 68723570860061) (lf 68723570860061)) (lf 12617996332616565440534)) (node (node (lf 647175) (lf 69826438324327) (lf 647175) (lf 647175)) (node (lf 89462576903014139050622984) (lf 3514795) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644392003) (lf 68725718605909)) (node (node (lf 7822230220957885309060) (lf 136905775325369) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 10200743941) (lf 4228243495) (lf 4228243495)) (lf 1044953874766004360) (lf 122610245099679)) (node (node (lf 120409073901723) (lf 3326217) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 12080021521) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 59930430971973))) (node (node (node (lf 1597587) (lf 59930565173291) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 3547567) (lf 29139809902627) (lf 29139809902627)) (node (lf 16980091061) (lf 123159664394326) (lf 16980091061) (lf 16980091061)) (lf 15101272279)) (node (node (lf 139273) (lf 17114718383) (lf 139273) (lf 139273)) (node (lf 58826892337187) (lf 3359083) (lf 58826892337187) (lf 58826892337187)) (lf 11953868503918561476612) (lf 139103322218715)) (node (node (lf 963857191877664902) (lf 139104127525053) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 26941189365801) (lf 15301640197) (lf 26941189365801) (lf 26941189365801)) (lf 129207314768067) (lf 12987084341976450695248)) (node (node (lf 10805813403) (lf 3326229) (lf 10805813403) (lf 10805813403)) (node (lf 3825541145) (lf 15704342545) (lf 3825541145) (lf 3825541145)) (lf 5704933443) (lf 1062977070778040516))) (node (node (node (lf 581639) (lf 1071986469458690250) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 3211601) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 128657893703776) (lf 12819325087) (lf 12819325087)) (lf 9150593986187843240088)) (node (node (lf 5570256915) (lf 15906513073) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 3473779) (lf 129205167055019) (lf 129205167055019)) (lf 12027664488512300269574) (lf 9298167940976811344028)) (node (node (lf 119307280507029) (lf 140204310388927) (lf 119307280507029) (lf 119307280507029)) (node (lf 483379) (lf 10200743943) (lf 483379) (lf 483379)) (lf 7315628109) (lf 8302034753247350751392)) (node (node (lf 2080595991) (lf 3391779) (lf 2080595991) (lf 2080595991)) (node (lf 16711622809) (lf 126454038577176) (lf 16711622809) (lf 16711622809)) (lf 14698569875) (lf 13208364209916567142438))) (node (node (node (lf 630813) (lf 15906726093) (lf 630813) (lf 630813)) (node (lf 6912532515) (lf 3490135) (lf 6912532515) (lf 6912532515)) (node (lf 12416589985) (lf 138555109113976) (lf 12416589985) (lf 12416589985)) (lf 121510733439179)) (node (node (lf 46732801155093) (lf 1859763) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 3408255) (lf 11611234469) (lf 11611234469)) (lf 14027382921) (lf 69825364451359)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782372) (lf 15301640199) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 15772459235)) (node (node (lf 8191210140627843104918) (lf 3260715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 139649252048936) (lf 105016045559963) (lf 105016045559963)) (lf 119311307415701) (lf 66527500755045)))) (node (node (node (node (lf 548871) (lf 16712016101) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 3211577) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11658900734477227884572) (lf 138550948364346) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 118211661586583)) (node (node (lf 9961593105864873607174) (lf 69826438324271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 3457381) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235326147) (lf 53332555767885)) (node (node (lf 2080579607) (lf 136905708208312) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 12080021509) (lf 11879702699) (lf 11879702699)) (lf 58829979639883) (lf 140202699579551)) (node (node (lf 981886983952629915) (lf 3260685) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228276247) (lf 14227767313) (lf 4228276247) (lf 4228276247)) (lf 14027448525) (lf 13134568226422340206660))) (node (node (node (lf 73733) (lf 58830516477995) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 3342661) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971869) (lf 136353804124246) (lf 139100905971869) (lf 139100905971869)) (lf 14564384921)) (node (node (lf 1187977) (lf 140203773485263) (lf 1187977) (lf 1187977)) (node (lf 58827831861283) (lf 3539307) (lf 58827831861283) (lf 58827831861283)) (lf 15369543875) (lf 121510733455517)) (node (node (lf 13745439023113) (lf 139104060407996) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702697) (lf 15704342533) (lf 11879702697) (lf 11879702697)) (lf 1053962173263995074) (lf 12987084341976450596896)) (node (node (lf 10805813397) (lf 3408153) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 16912449553) (lf 66524279119913) (lf 66524279119913)) (lf 5839151123) (lf 1062977070777794724))) (node (node (node (lf 1630343) (lf 1071985919098699946) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 3227987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866543) (lf 126459138850916) (lf 140200551866543) (lf 140200551866543)) (lf 51133398278219)) (node (node (lf 14161191059) (lf 1071986469257216176) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 3449251) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15503777987) (lf 1826911)) (node (node (lf 119309428007063) (lf 140204243271870) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840787) (lf 12080021511) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 1013430876934635680)) (node (node (lf 6375596055) (lf 3178789) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 139648178307096) (lf 34638710399003) (lf 34638710399003)) (lf 51132995624981) (lf 131407143526599))) (node (node (node (lf 1679505) (lf 130307900350637) (lf 1679505) (lf 1679505)) (node (lf 127004935774371) (lf 3440987) (lf 127004935774371) (lf 127004935774371)) (lf 104466222547104) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 16712130791) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 3539327) (lf 12685025453) (lf 12685025453)) (lf 15638077637) (lf 105785658228184424664121374)) (node (node (lf 50031738724379) (lf 3260675) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 15704342535) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989319) (lf 15504007363)) (node (node (lf 10625473221738958618640) (lf 3440943) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911276699) (lf 119858847760436) (lf 105015911276699) (lf 105015911276699)) (lf 990910679573217428) (lf 1621361843598311524)))) (node (node (node (node (lf 9518817198302440767492) (lf 16712016041) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 3391803) (lf 15235063971) (lf 15235063971)) (node (lf 16980091067) (lf 123159530176596) (lf 16980091067) (lf 16980091067)) (lf 9076798002144061571222)) (node (node (lf 1302663) (lf 16040943847) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 3408231) (lf 128104984289445) (lf 128104984289445)) (lf 14161633475) (lf 68725987057693)) (node (node (lf 5838725143) (lf 70926889492573) (lf 5838725143) (lf 5838725143)) (node (lf 11745452199) (lf 14227767301) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 9371954918371161129118)) (node (node (lf 1946378261) (lf 3211535) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973103820822) (lf 14630469649) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 15101206735) (lf 13134568226422339960868))) (node (node (node (lf 1122437) (lf 13355929156955920744490) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 3342663) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 125358956118106) (lf 4228341791) (lf 4228341791)) (lf 123709622493337)) (node (node (lf 1204243) (lf 9372022478413690945710) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 3342701) (lf 96218878664867) (lf 96218878664867)) (lf 14295867589) (lf 139103322218709)) (node (node (lf 10330320810210796666888) (lf 70927023595583) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11879686313) (lf 16912449541) (lf 11879686313) (lf 11879686313)) (lf 5167996997) (lf 123710025212065)) (node (node (lf 14832345237) (lf 3162395) (lf 14832345237) (lf 14832345237)) (node (lf 12416622761) (lf 92369177608216) (lf 12416622761) (lf 12416622761)) (lf 14430150867) (lf 57731273252903))) (node (node (node (lf 11342651529) (lf 59930565189677) (lf 11342651529) (lf 11342651529)) (node (lf 1368103) (lf 3424597) (lf 1368103) (lf 1368103)) (node (lf 12819341489) (lf 139653278580836) (lf 12819341489) (lf 12819341489)) (lf 12765570287955625001034)) (node (node (lf 14161240211) (lf 811091) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 3391869) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 69825498701911)) (node (node (lf 101715094446217) (lf 1148553160883421374) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824099) (lf 14227767303) (lf 12550824099) (lf 12550824099)) (lf 14832738501) (lf 6778806339)) (node (node (lf 12819112095) (lf 3375401) (lf 12819112095) (lf 12819112095)) (node (lf 32439015923739) (lf 117659019165736) (lf 32439015923739) (lf 32439015923739)) (lf 1531274456545771540) (lf 135805189808295))) (node (node (node (lf 1417373) (lf 15906676941) (lf 1417373) (lf 1417373)) (node (lf 1035920284480454790) (lf 3277149) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4765294659) (lf 990912328639266970)) (node (node (lf 117110136283283) (lf 16577781975) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 57349) (lf 15906349229) (lf 15906349229)) (lf 15638143185) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 16912449543) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 8634112179769926238370)) (node (node (lf 10805829785) (lf 3375413) (lf 10805829785) (lf 10805829785)) (node (lf 855787295844155546) (lf 128654940913716) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 136904835916005)))) (node (node (node (node (lf 1204359) (lf 61030211084387) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 3178813) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021037) (lf 136353669906516) (lf 139100906021037) (lf 139100906021037)) (lf 123709622509781)) (node (node (lf 1695903) (lf 17114718439) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 3178857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 105181121531399715726917660)) (node (node (lf 118208171548823) (lf 1711438235534458972) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 14630469637) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 70925010329693)) (node (node (lf 4093911069) (lf 3326223) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 15301640209) (lf 1515577) (lf 1515577)) (lf 1843409) (lf 125909316706469))) (node (node (node (lf 1105927) (lf 130307900137643) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 3260747) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 138553095848026) (lf 8523341871) (lf 8523341871)) (lf 16711950553)) (node (node (lf 5570207763) (lf 16040927441) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 3482023) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 139103053717709)) (node (node (lf 10330428900450345582600) (lf 1720445434923302974) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 434227) (lf 139271) (lf 434227) (lf 434227)) (lf 6241787981) (lf 123709890961617)) (node (node (lf 2214846491) (lf 3326235) (lf 2214846491) (lf 2214846491)) (node (lf 136901614280873) (lf 117657945423896) (lf 136901614280873) (lf 136901614280873)) (lf 14698602707) (lf 61029808136231))) (node (node (node (lf 630801) (lf 68726792429613) (lf 630801) (lf 630801)) (node (lf 3154452519) (lf 3359063) (lf 3154452519) (lf 3154452519)) (node (lf 12819243169) (lf 139653412798566) (lf 12819243169) (lf 12819243169)) (lf 12765570287405265141786)) (node (node (lf 46730922074131) (lf 2023651) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 3506557) (lf 7315234853) (lf 7315234853)) (lf 14027382981) (lf 52232909938767)) (node (node (lf 6789122479188201341064) (lf 70926889590881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 14630469639) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 6913024035)) (node (node (lf 14966579355) (lf 3522857) (lf 14966579355) (lf 14966579355)) (node (lf 11584825526706189451290) (lf 126455112319016) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 121510599237843) (lf 9076843046387410583718))) (node (node (node (lf 253969) (lf 139104127590605) (lf 253969) (lf 253969)) (node (lf 57727112241189) (lf 3375457) (lf 57727112241189) (lf 57727112241189)) (lf 5033746499) (lf 53332555817037)) (node (node (lf 117110136348821) (lf 70376865202232) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 139269) (lf 7449485359) (lf 7449485359)) (lf 972891882010476680) (lf 140202833862863)) (node (node (lf 120407060603027) (lf 3383707) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 10200743953) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 57731139264549)) (node (node (lf 15100813465) (lf 3506485) (lf 15100813465) (lf 15100813465)) (node (lf 33539064504365) (lf 116560715481146) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755446358086) (lf 1908967))))) (node (node (node (node (node (lf 548869) (lf 16712016101) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 3473719) (lf 6644080675) (lf 6644080675)) (node (lf 68723570810925) (lf 126456320278586) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881991)) (node (node (lf 385055) (lf 61030076833871) (lf 385055) (lf 385055)) (node (lf 89464347826477860678582308) (lf 3375461) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13356277955) (lf 51133398294557)) (node (node (lf 1237015) (lf 136904835801273) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 10201636888) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 140202699612367)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228325427) (lf 12080783412) (lf 4228325427) (lf 4228325427)) (lf 8781650092566125297862) (lf 59930430971941))) (node (node (node (lf 1597603) (lf 59930564976683) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 3178821) (lf 55528088969251) (lf 55528088969251)) (node (lf 16980091053) (lf 125358687682646) (lf 16980091053) (lf 16980091053)) (lf 136904298930391)) (node (node (lf 270353) (lf 140203773485287) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 3391851) (lf 58827831877675) (lf 58827831877675)) (lf 11953940561512599404548) (lf 123709890977949)) (node (node (lf 963857191810515078) (lf 16980476124) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1369121227842879504) (lf 15301910628) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 981897982156300482) (lf 12986944728738600452128)) (node (node (lf 10537361557) (lf 3211543) (lf 10537361557) (lf 10537361557)) (node (lf 8120639529) (lf 15704662122) (lf 8120639529) (lf 8120639529)) (lf 5704933395) (lf 1062977070778040484))) (node (node (node (lf 1122439) (lf 1071986469458690218) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 3260753) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 136354475212896) (lf 17114325179) (lf 17114325179)) (lf 1794139)) (node (node (lf 10134659219) (lf 15638077617) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 3506547) (lf 129205167022243) (lf 129205167022243)) (lf 12027736546106338197510) (lf 9298167940976811278492)) (node (node (lf 88520954929289) (lf 140204310257855) (lf 88520954929289) (lf 88520954929289)) (node (lf 417827) (lf 10201653272) (lf 417827) (lf 417827)) (lf 14027432139) (lf 1013431976714764448)) (node (node (lf 4228112411) (lf 3424547) (lf 4228112411) (lf 4228112411)) (node (lf 136901614182553) (lf 128653061865496) (lf 136901614182553) (lf 136901614182553)) (lf 8043744303020015894674) (lf 13208364209366475784230))) (node (node (node (lf 9887797121271134814212) (lf 15906726061) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6912598055) (lf 3539287) (lf 6912598055) (lf 6912598055)) (node (lf 855787295642878112) (lf 139654620758136) (lf 855787295642878112) (lf 855787295642878112)) (lf 121510733439131)) (node (node (lf 46732801187861) (lf 1728691) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 3441023) (lf 12684992683) (lf 12684992683)) (lf 15638143175) (lf 69825364418639)) (node (node (lf 7969822190145161560200) (lf 3195139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 15301927012) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5302214727) (lf 15369789635)) (node (node (lf 1318945) (lf 3309867) (lf 1318945) (lf 1318945)) (node (lf 103916399648923) (lf 102266661453876) (lf 103916399648923) (lf 103916399648923)) (lf 121510330671253) (lf 57731273498665)))) (node (node (node (node (lf 286739) (lf 136904835899561) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3277113) (lf 11208532131) (lf 11208532131)) (node (lf 12685107381) (lf 139650460008506) (lf 12685107381) (lf 12685107381)) (lf 122609976533143)) (node (node (lf 1302673) (lf 69826438291535) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 3506533) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 68725987057749)) (node (node (lf 47830836387863) (lf 1121531562716496056) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 12080685108) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 9371954918371161194702)) (node (node (lf 981886983818403986) (lf 3293453) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3422871575) (lf 14228267092) (lf 3422871575) (lf 3422871575)) (lf 14027448525) (lf 13134568226422340206628))) (node (node (node (lf 172037) (lf 13355938164705535475786) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 3162439) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 138552827412566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136903762043033)) (node (node (lf 1319057) (lf 140203773485231) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 3178861) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 139103053766861)) (node (node (lf 31337759301653) (lf 139104060407996) (lf 31337759301653) (lf 31337759301653)) (node (lf 11879702697) (lf 15704563818) (lf 11879702697) (lf 11879702697)) (lf 1053962173398212802) (lf 12987084341976316379168)) (node (node (lf 12684894365) (lf 3424537) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 16912621692) (lf 66524279119897) (lf 66524279119897)) (lf 6107586627) (lf 1892455))) (node (node (node (lf 1122313) (lf 1941613) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 3277139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866527) (lf 128658162139236) (lf 140200551866527) (lf 140200551866527)) (lf 51133398278171)) (node (node (lf 10403111059) (lf 130857723101360) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (lf 14430101703) (lf 53332690034775)) (node (node (lf 88520954912905) (lf 140204243140798) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550840499) (lf 12080701492) (lf 12550840499) (lf 12550840499)) (lf 14027432133) (lf 1859683)) (node (node (lf 6375858207) (lf 3195173) (lf 6375858207) (lf 6375858207)) (node (lf 33539064487963) (lf 98967321215016) (lf 33539064487963) (lf 33539064487963)) (lf 46734814781461) (lf 131407143526567))) (node (node (node (lf 1286277) (lf 139104127639757) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 3473755) (lf 127005338443943) (lf 127005338443943)) (lf 104465954111648) (lf 999920078253867210)) (node (node (lf 117108257235091) (lf 16712130775) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 3178881) (lf 15906250925) (lf 15906250925)) (lf 14027366537) (lf 123710025195735)) (node (node (lf 50031738740763) (lf 3326211) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995749) (lf 15704580202) (lf 103915996995749) (lf 103915996995749)) (lf 7449731143) (lf 15504007331)) (node (node (lf 10625756950164884652048) (lf 3178801) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911211163) (lf 123157382692916) (lf 105015911211163) (lf 105015911211163)) (lf 972894631594852500) (lf 1621361843598311464)))) (node (node (node (node (lf 1204357) (lf 1908905) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3440955) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 125358553464916) (lf 103916399665325) (lf 103916399665325)) (lf 9076770979996205891734)) (node (node (lf 1433735) (lf 17114718443) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 3424615) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235375299) (lf 68725718556749)) (node (node (lf 84023517438318590189256710) (lf 70926889492541) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 14228168788) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 9371954918370892693662)) (node (node (lf 4093878299) (lf 3244303) (lf 4093878299) (lf 4093878299)) (node (lf 1396146674166186006) (lf 14630920282) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 15101206733) (lf 130307766132963))) (node (node (node (lf 1220741) (lf 13355938164155175485482) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 3162443) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341883) (lf 126458467762266) (lf 8523341883) (lf 8523341883)) (lf 16711885013)) (node (node (lf 1543675923) (lf 16040960233) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 3211631) (lf 102816082665643) (lf 102816082665643)) (lf 15369609413) (lf 123709890928797)) (node (node (lf 10330428900450345598996) (lf 69826438225983) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1450157) (lf 16912523388) (lf 1450157) (lf 1450157)) (lf 6241755211) (lf 123710025179345)) (node (node (lf 14832607389) (lf 3195163) (lf 14832607389) (lf 14832607389)) (node (lf 12416622745) (lf 98966247473176) (lf 12416622745) (lf 12416622745)) (lf 14698586323) (lf 61029808365639))) (node (node (node (lf 6198790635083801870468) (lf 68726792478797) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841275035683) (lf 3473749) (lf 25841275035683) (lf 25841275035683)) (node (lf 12819341473) (lf 128658296356966) (lf 12819341473) (lf 12819341473)) (lf 12765570287955625000986)) (node (node (lf 7748434236364146507923) (lf 811059) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 3416479) (lf 4094042157) (lf 4094042157)) (lf 127008023044291) (lf 53332690001951)) (node (node (lf 119307280490633) (lf 70927023841401) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 14228185172) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 6778806307)) (node (node (lf 14966595743) (lf 3408169) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455804051498) (lf 119858042454056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531270608053633044) (lf 9076870068535266394310))) (node (node (node (lf 1679517) (lf 15906676909) (lf 1679517) (lf 1679517)) (node (lf 1035923583082487942) (lf 3342685) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033730115) (lf 999919527894007962)) (node (node (lf 99516339658901) (lf 1144050661371723990) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 1105925) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564335753) (lf 123710025162959)) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 16912539772) (lf 103916265447573) (lf 103916265447573)) (lf 14966989007) (lf 1876069)) (node (node (lf 15100813471) (lf 3391797) (lf 15100813471) (lf 15100813471)) (node (lf 846779546229620890) (lf 136351522422836) (lf 846779546229620890) (lf 846779546229620890)) (lf 52232641470535) (lf 15638257893)))) (node (node (node (node (lf 1335431) (lf 61030211084363) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 3277117) (lf 15235113123) (lf 15235113123)) (node (lf 139100906021021) (lf 138552693194836) (lf 139100906021021) (lf 139100906021021)) (lf 14564384981)) (node (node (lf 1695919) (lf 16040911055) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 3211625) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 105181121517887267174711324)) (node (node (lf 118208171532435) (lf 1711438235534458940) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 14630821978) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 53332690051105)) (node (node (lf 4093878293) (lf 3178773) (lf 4093878293) (lf 4093878293)) (node (lf 3825639465) (lf 15302008932) (lf 3825639465) (lf 3825639465)) (lf 1728595) (lf 130307766132933))) (node (node (node (lf 73735) (lf 131407411962059) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 3293515) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341855) (lf 139652607492186) (lf 8523341855) (lf 8523341855)) (lf 15101272217)) (node (node (lf 1812127763) (lf 16040927409) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 3359091) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 139103053717661)) (node (node (lf 88520954929301) (lf 14093889002892771967038) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 1187847) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 123709890961569)) (node (node (lf 2214846487) (lf 3178785) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280857) (lf 119856968712216) (lf 136901614280857) (lf 136901614280857)) (lf 14430134467) (lf 13208364209916567371846))) (node (node (node (lf 237573) (lf 13429720636300764741676) (lf 237573) (lf 237573)) (node (lf 56628003282983) (lf 3408215) (lf 56628003282983) (lf 56628003282983)) (node (lf 12685090993) (lf 136355146301546) (lf 12685090993) (lf 12685090993)) (lf 122610379350227)) (node (node (lf 46732801122323) (lf 2023635) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 3539325) (lf 7315365933) (lf 7315365933)) (lf 14564253893) (lf 69825364451415)) (node (node (lf 7969714099905612644488) (lf 1729453183866994808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 14630838362) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 7181459523)) (node (node (lf 12819095703) (lf 3162411) (lf 12819095703) (lf 12819095703)) (node (lf 11584834533905444192282) (lf 128654135607336) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 119311307530389) (lf 9076870068535266164902))) (node (node (node (lf 385041) (lf 139104127590573) (lf 385041) (lf 385041)) (node (lf 57727112241161) (lf 3408225) (lf 57727112241161) (lf 57727112241161)) (lf 5570617411) (lf 68725987057755)) (node (node (lf 6641530511650192507012) (lf 8590925880) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 1187845) (lf 3154468903) (lf 3154468903)) (lf 1044949476048404616) (lf 140202833862815)) (node (node (lf 120409073885339) (lf 3178761) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 10201735192) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 59930162520133)) (node (node (lf 8264866511433774596240) (lf 3522869) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064504349) (lf 117660227125306) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358038) (lf 15638257833))))) (node (node (node (node (node (lf 155655) (lf 1908965) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 3506487) (lf 2886000675) (lf 2886000675)) (node (lf 68723570810909) (lf 128655343566906) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881943)) (node (node (lf 647199) (lf 61030076833839) (lf 647199) (lf 647199)) (node (lf 89464347826474012186542088) (lf 3391845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624713411) (lf 68725718605901)) (node (node (lf 1677910035) (lf 136905708339416) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 11274616837) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 140202699612319)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228325399) (lf 12482723857) (lf 4228325399) (lf 4228325399)) (lf 1712209) (lf 57731139018789))) (node (node (node (lf 873787397950718084) (lf 61030076801099) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 3195205) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980091037) (lf 126458199326806) (lf 16980091037) (lf 16980091037)) (lf 123709622509721)) (node (node (lf 401425) (lf 131407411994831) (lf 401425) (lf 401425)) (node (lf 58827026554915) (lf 3441003) (lf 58827026554915) (lf 58827026554915)) (lf 13758931139) (lf 121510733455565)) (node (node (lf 1253401) (lf 16980476092) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 15435874309) (lf 11879702701) (lf 11879702701)) (lf 1053955576194228418) (lf 12987084341976450695200)) (node (node (lf 12684861595) (lf 3227927) (lf 12684861595) (lf 12684861595)) (node (lf 8120639513) (lf 16643981329) (lf 8120639513) (lf 8120639513)) (lf 6107619411) (lf 1044961022799544484))) (node (node (node (lf 1237127) (lf 1071986469458493610) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 3342673) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 138553498501216) (lf 17114325167) (lf 17114325167)) (lf 52233044189267)) (node (node (lf 10403094675) (lf 130857723298000) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 3539315) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893165251) (lf 9298154428528259072156)) (node (node (lf 101715631349911) (lf 140203773386943) (lf 101715631349911) (lf 101715631349911)) (node (lf 417811) (lf 11274616839) (lf 417811) (lf 417811)) (lf 13758980293) (lf 1013431976714698912)) (node (node (lf 6375596059) (lf 3457315) (lf 6375596059) (lf 6375596059)) (node (lf 1116994424494424216) (lf 136349643374616) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1744981) (lf 131407277777123))) (node (node (node (lf 1286289) (lf 139104127639781) (lf 1286289) (lf 1286289)) (node (lf 88859811084653856798556166) (lf 3359067) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466222612656) (lf 139654889193596) (lf 104466222612656) (lf 104466222612656)) (lf 121510733373595)) (node (node (lf 83417800140907063963435012) (lf 135255098540210) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 3473791) (lf 15906218155) (lf 15906218155)) (lf 15637995657) (lf 69825364418591)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 15435874311) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989323) (lf 15369789603)) (node (node (lf 53328528793625) (lf 3457325) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399583387) (lf 116560312827956) (lf 103916399583387) (lf 103916399583387)) (lf 990910679573217476) (lf 66527500754985)))) (node (node (node (node (lf 548883) (lf 15638241449) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3309881) (lf 11476967587) (lf 11476967587)) (node (lf 12685107373) (lf 117661971955796) (lf 12685107373) (lf 12685107373)) (lf 9076798002144061571270)) (node (node (lf 1433745) (lf 69826438291503) (lf 1433745) (lf 1433745)) (node (lf 92919941079177) (lf 3539301) (lf 92919941079177) (lf 92919941079177)) (lf 14161600707) (lf 53332555767837)) (node (node (lf 5838675991) (lf 136904768684216) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 12482723845) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 8265145767599913156766)) (node (node (lf 1286173) (lf 3326221) (lf 1286173) (lf 1286173)) (node (lf 4228177943) (lf 14362001425) (lf 4228177943) (lf 4228177943)) (lf 15101206735) (lf 13134550210374361710628))) (node (node (node (lf 303109) (lf 13355938164705535475754) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 3211591) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (lf 15101272277)) (node (node (lf 1450129) (lf 140203773452495) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 3244397) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 139103053766813)) (node (node (lf 31338296188951) (lf 2089087) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450159) (lf 16643981317) (lf 1450159) (lf 1450159)) (lf 1679437) (lf 123710025212121)) (node (node (lf 14832378013) (lf 3490073) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 17046683665) (lf 66524279021593) (lf 66524279021593)) (lf 6107586579) (lf 57731273482311))) (node (node (node (lf 9739988966106397196292) (lf 68726792478821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 3375445) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196232862) (lf 136354743648356) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 52232909905995)) (node (node (lf 12013723795) (lf 130857454665904) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 3219847) (lf 3020251173) (lf 3020251173)) (lf 15503843527) (lf 69825498701915)) (node (node (lf 101715631349909) (lf 140203706269886) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170915) (lf 12482723847) (lf 12148170915) (lf 12148170915)) (lf 14832771277) (lf 6913040483)) (node (node (lf 10805829787) (lf 3227941) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115755) (lf 102265856147496) (lf 34638576115755) (lf 34638576115755)) (lf 51132995510293) (lf 135805726941351))) (node (node (node (lf 1417349) (lf 139104127639725) (lf 1417349) (lf 1417349)) (node (lf 127005338427555) (lf 3490139) (lf 127005338427555) (lf 127005338427555)) (lf 103366442483872) (lf 999920078253867162)) (node (node (lf 99516339626131) (lf 17114783975) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 3211649) (lf 12684992677) (lf 12684992677)) (lf 15638143173) (lf 123710025195727)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995733) (lf 16643981319) (lf 103915996995733) (lf 103915996995733)) (lf 7449862223) (lf 15772442819)) (node (node (lf 10805829789) (lf 3211569) (lf 10805829789) (lf 10805829789)) (node (lf 855787295844221098) (lf 125356405981236) (lf 855787295844221098) (lf 855787295844221098)) (lf 990909030104334484) (lf 1621361843598295080)))) (node (node (node (node (lf 1335429) (lf 16712016041) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 3506491) (lf 12013854883) (lf 12013854883)) (node (lf 103916399665309) (lf 126458065109076) (lf 103916399665309) (lf 103916399665309)) (lf 9076798002144061472918)) (node (node (lf 1695879) (lf 16040943823) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 3457383) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8338874188302428700867) (lf 68725718556701)) (node (node (lf 87421443301523) (lf 70926889361469) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 14362001413) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 9371950412022486253726)) (node (node (lf 6241361947) (lf 3260687) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973103722518) (lf 15033171985) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1712333) (lf 128108474425541))) (node (node (node (lf 1351813) (lf 131407546245323) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 3195211) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705583) (lf 128657491050586) (lf 69823216705583) (lf 69823216705583)) (lf 14564368537)) (node (node (lf 1812111379) (lf 16040960209) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 3285391) (lf 129204361732267) (lf 129204361732267)) (lf 15369674949) (lf 139103322218701)) (node (node (lf 10330428896601853558792) (lf 1720445434923434078) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1450153) (lf 17046683653) (lf 1450153) (lf 1450153)) (lf 7315497035) (lf 123710025179297)) (node (node (lf 8117414157133615939732) (lf 3244315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622837) (lf 102264782405656) (lf 16711622837) (lf 16711622837)) (lf 14295916739) (lf 61029808365607))) (node (node (node (lf 237585) (lf 68726792478765) (lf 237585) (lf 237585)) (node (lf 2751782947) (lf 3490133) (lf 2751782947) (lf 2751782947)) (node (lf 12819308721) (lf 136354877866086) (lf 12819308721) (lf 12819308721)) (lf 12765570287955624935450)) (node (node (lf 1220629) (lf 679987) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 3441021) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 69825498701903)) (node (node (lf 119309428007061) (lf 70927023841377) (lf 119309428007061) (lf 119309428007061)) (node (lf 837768498751226002) (lf 14362001415) (lf 837768498751226002) (lf 837768498751226002)) (lf 15906611405) (lf 7181492323)) (node (node (lf 10671579287) (lf 3424553) (lf 10671579287) (lf 10671579287)) (node (lf 11584834534455804051482) (lf 123156577386536) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12544200348022960848916) (lf 9076870068535266394278))) (node (node (node (lf 1679533) (lf 16980484301) (lf 1679533) (lf 1679533)) (node (lf 1035923583015338118) (lf 3318163) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5570601027) (lf 1810525)) (node (node (lf 117108525703317) (lf 2039929) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 1089543) (lf 1433647) (lf 1433647)) (lf 15638077577) (lf 140202833862871)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 17046683655) (lf 101716973625493) (lf 101716973625493)) (lf 16040730831) (lf 59930430972003)) (node (node (lf 10805813401) (lf 3424565) (lf 10805813401) (lf 10805813401)) (node (lf 855786745484361882) (lf 138550545711156) (lf 855786745484361882) (lf 855786745484361882)) (lf 52232641470487) (lf 128108608659625)))) (node (node (node (node (lf 1597575) (lf 61030211084331) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 3277119) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685058221) (lf 139652204838996) (lf 12685058221) (lf 12685058221)) (lf 136903762043093)) (node (node (lf 927837191354318982) (lf 16040911023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 3228009) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 123709890978005)) (node (node (lf 711652314142883974) (lf 1711438235534327868) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 15033171973) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 70925010329633)) (node (node (lf 6241361941) (lf 3227925) (lf 6241361941) (lf 6241361941)) (node (lf 3825639449) (lf 15435874321) (lf 3825639449) (lf 3825639449)) (lf 5839167571) (lf 128108474179749))) (node (node (node (lf 188423) (lf 131407411765419) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 3342667) (lf 125906229436579) (lf 125906229436579)) (node (lf 11732696719070832476190) (lf 125359358771296) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 136904298930329)) (node (node (lf 3422740499) (lf 16040730801) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 3391859) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 9298167940976811344076)) (node (node (lf 84122774184073) (lf 1720444884026638398) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 1105937) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 123709890896033)) (node (node (lf 4228128799) (lf 3211553) (lf 4228128799) (lf 4228128799)) (node (lf 12416524441) (lf 123155503644696) (lf 12416524441) (lf 12416524441)) (lf 14430134419) (lf 13208364209916567371814))) (node (node (node (lf 368645) (lf 15906726117) (lf 368645) (lf 368645)) (node (lf 6912548903) (lf 3424599) (lf 6912548903) (lf 6912548903)) (node (lf 12685090977) (lf 138554169589866) (lf 12685090977) (lf 12685090977)) (lf 122610379350219)) (node (node (lf 29139004497941) (lf 2023603) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307651620) (lf 3359103) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15637995717) (lf 52232909938719)) (node (node (lf 7969822190145161576596) (lf 1729453183866994784) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 15033171975) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 7181459491)) (node (node (lf 14966579351) (lf 3195179) (lf 14966579351) (lf 14966579351)) (node (lf 105016045559987) (lf 136350717116456) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237829) (lf 9076870067985174806694))) (node (node (node (lf 647185) (lf 9298226494919463764140) (lf 647185) (lf 647185)) (node (lf 57728185999397) (lf 3440993) (lf 57728185999397) (lf 57728185999397)) (lf 6644359235) (lf 53332555816989)) (node (node (lf 7822122132367603810436) (lf 8121024568) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 1089553) (lf 4228243499) (lf 4228243499)) (lf 1044953874094915720) (lf 122610245099727)) (node (node (lf 102815008776339) (lf 3211529) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 11274616849) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 59930162520101)) (node (node (lf 1335331) (lf 3359031) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (lf 1540278906820018198) (lf 16712016103))))) (node (node (node (node (node (lf 286727) (lf 15638241449) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 3522871) (lf 6644129827) (lf 6644129827)) (node (lf 11658617006051033448476) (lf 136351925076026) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 135804250415255)) (node (node (lf 647215) (lf 69826438324303) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582280) (lf 3424613) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14161584323) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 136905708339384) (lf 47830433718291) (lf 47830433718291)) (node (lf 91277957943850287122169894) (lf 11275378728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829174300739) (lf 140202699579599)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825524759) (lf 12483436602) (lf 3825524759) (lf 3825524759)) (lf 1513254010252525584) (lf 59930162274341))) (node (node (node (lf 1089541) (lf 61030076801067) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 3227973) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971885) (lf 128657222615126) (lf 139100905971885) (lf 139100905971885)) (lf 16711885015)) (node (node (lf 663569) (lf 131407411994799) (lf 663569) (lf 663569)) (node (lf 58827831894059) (lf 3457387) (lf 58827831894059) (lf 58827831894059)) (lf 14295802051) (lf 139103053766869)) (node (node (lf 18143619768341) (lf 16980345020) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702701) (lf 15436128358) (lf 11879702701) (lf 11879702701)) (lf 1053962173398221003) (lf 106390194929471084095471648)) (node (node (lf 14832345243) (lf 3375385) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 16644186232) (lf 31339638497305) (lf 31339638497305)) (lf 5839151171) (lf 1062975421309026468))) (node (node (node (lf 1368199) (lf 1062978719843958954) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 3162451) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 139653010145376) (lf 17114325151) (lf 17114325151)) (lf 52233044189211)) (node (node (lf 12013707411) (lf 130857723297968) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 3252619) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430036163) (lf 9298167940976408625308)) (node (node (lf 119307817394327) (lf 140204243271902) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840803) (lf 11275395112) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 1013431976446263456)) (node (node (lf 4228112407) (lf 3522851) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 138548666662936) (lf 1531963) (lf 1531963)) (lf 51132995625029) (lf 131407277777063))) (node (node (node (lf 1417361) (lf 130307900350669) (lf 1417361) (lf 1417361)) (node (lf 96218610196643) (lf 3391835) (lf 96218610196643) (lf 96218610196643)) (lf 104466222612640) (lf 122610245066907)) (node (node (lf 83418980732527781374738436) (lf 17114800375) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 3506559) (lf 11879686309) (lf 11879686309)) (lf 14564335813) (lf 105784551419033653416149022)) (node (node (lf 32437673631771) (lf 3227907) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464594523139899412) (lf 15436144742) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731147) (lf 15772475619)) (node (node (lf 53328528777241) (lf 3522861) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276715) (lf 117659824472116) (lf 105015911276715) (lf 105015911276715)) (lf 8117540287063797563540) (lf 66527500738601)))) (node (node (node (node (lf 548899) (lf 2040041) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 3359035) (lf 12013838499) (lf 12013838499)) (node (lf 12685107357) (lf 119860995244116) (lf 12685107357) (lf 12685107357)) (lf 8191327264458147414166)) (node (node (lf 1695889) (lf 13503516619794991923246) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 3359079) (lf 97318121808009) (lf 97318121808009)) (lf 15235342531) (lf 68725987057741)) (node (node (lf 5838659603) (lf 2072701) (lf 5838659603) (lf 5838659603)) (node (lf 16040468655) (lf 12483338298) (lf 16040468655) (lf 16040468655)) (lf 12175328513094859710530) (lf 9371954918371161194654)) (node (node (lf 2214830107) (lf 3162383) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973103820838) (lf 14362484822) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1712335) (lf 13134568224772871192612))) (node (node (node (lf 565253) (lf 13355938164705535279146) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 3227975) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 123159932829786) (lf 4228341807) (lf 4228341807)) (lf 136904298930389)) (node (node (lf 1712273) (lf 140203773452463) (lf 1712273) (lf 1712273)) (node (lf 10994736881380318609451) (lf 3309933) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125908377182403) (lf 123709890928845)) (node (node (lf 31338296188949) (lf 70927023726655) (lf 31338296188949) (lf 31338296188949)) (node (lf 11879686313) (lf 16644087928) (lf 11879686313) (lf 11879686313)) (lf 5436448843) (lf 123710025212113)) (node (node (lf 12684861589) (lf 3522841) (lf 12684861589) (lf 12684861589)) (node (lf 11511308765289616048152) (lf 17046839422) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 102157552558725185994768402) (lf 61029942616103))) (node (node (node (lf 9740061023700435124228) (lf 59930565189709) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526040113757855876) (lf 3391829) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819341497) (lf 138553766936676) (lf 12819341497) (lf 12819341497)) (lf 52232909905947)) (node (node (lf 14161207443) (lf 129757943038128) (lf 14161207443) (lf 14161207443)) (node (lf 4094009387) (lf 3375485) (lf 4094009387) (lf 4094009387)) (lf 15503909063) (lf 53332690001999)) (node (node (lf 119307817394325) (lf 1148553160883421374) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170899) (lf 12483354682) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 7181475939)) (node (node (lf 10805829783) (lf 3211559) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115739) (lf 116559507521576) (lf 34638576115739) (lf 34638576115739)) (lf 1531274456545771588) (lf 131407143297191))) (node (node (node (lf 1679493) (lf 16980484325) (lf 1679493) (lf 1679493)) (node (lf 783718705347707014) (lf 3195229) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 17114783959) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 3277185) (lf 15906218149) (lf 15906218149)) (lf 15637979273) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3416479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 16644104312) (lf 99517816152213) (lf 99517816152213)) (lf 14027448523) (lf 15772442787)) (node (node (lf 123705863954589) (lf 3309873) (lf 123705863954589) (lf 123705863954589)) (node (lf 855787295844221082) (lf 126455917625396) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573102740) (lf 15638257893)))) (node (node (node (node (lf 1597573) (lf 1925227) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 3522875) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021045) (lf 128657088397396) (lf 139100906021045) (lf 139100906021045)) (lf 9076798001593970114710)) (node (node (lf 1433759) (lf 16040943791) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 3539303) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 105180088500219139439820828)) (node (node (lf 118207768879251) (lf 68726792364093) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 14362386518) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 1843297)) (node (node (lf 2214830101) (lf 3293455) (lf 2214830101) (lf 2214830101)) (node (lf 1396149972701069334) (lf 15033573472) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 15101206733) (lf 130307497681093))) (node (node (node (lf 1613957) (lf 131407546245291) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 3244363) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823216705567) (lf 136354072559706) (lf 69823216705567) (lf 69823216705567)) (lf 136903762026649)) (node (node (lf 3422724115) (lf 16040960177) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 3309935) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 139103322218653)) (node (node (lf 10330428900450345598984) (lf 1720445434923434046) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466419) (lf 17046741118) (lf 1466419) (lf 1466419)) (lf 5436448837) (lf 123710025113761)) (node (node (lf 1302559) (lf 3277083) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 116558433779736) (lf 101716973658265) (lf 101716973658265)) (lf 14295916691) (lf 56631493189671))) (node (node (node (lf 368657) (lf 68726792429645) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 3539285) (lf 56627600613411) (lf 56627600613411)) (node (lf 12819308705) (lf 138553901154406) (lf 12819308705) (lf 12819308705)) (lf 12765561280206010400794)) (node (node (lf 29138736029715) (lf 203416228479026) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 3473789) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 69825498701855)) (node (node (lf 119309428072601) (lf 70927023808609) (lf 119309428072601) (lf 119309428072601)) (node (lf 1482805) (lf 14362402902) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 6913024067)) (node (node (lf 12819095707) (lf 3457321) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455803985946) (lf 125355600674856) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1531274456545656852) (lf 8781695141208057757862))) (node (node (node (lf 918828892453732484) (lf 16980484269) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 3342687) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 53332555817045)) (node (node (lf 117110136316053) (lf 8590925928) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 1106053) (lf 3288719399) (lf 3288719399)) (lf 1044953874766020804) (lf 123710025162911)) (node (node (lf 102814874558611) (lf 3547567) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 17046757502) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 57731139264581)) (node (node (lf 15100813469) (lf 3473717) (lf 15100813469) (lf 15100813469)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (lf 47834326425623) (lf 16712016103)))) (node (node (node (node (lf 1335443) (lf 59930565173323) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 119861129461846) (lf 12685058205) (lf 12685058205)) (lf 119311441764505)) (node (node (lf 1187857) (lf 17114718415) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 3309929) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 123709890977997)) (node (node (lf 963853893275631750) (lf 1711436585126035516) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1450033) (lf 15033475168) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 70925010313249)) (node (node (lf 6241624093) (lf 3277077) (lf 6241624093) (lf 6241624093)) (node (lf 8120639541) (lf 15436226662) (lf 8120639541) (lf 8120639541)) (lf 6107603027) (lf 130307497435301))) (node (node (node (lf 319495) (lf 129207851638955) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 3178833) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 126458870415456) (lf 12819325103) (lf 12819325103)) (lf 16711884953)) (node (node (lf 3422773267) (lf 15906709681) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 3424627) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 101715094462613) (lf 140204310388959) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 1187975) (lf 3557187603) (lf 3557187603)) (lf 7315497029) (lf 1013431976714764496)) (node (node (lf 6375612447) (lf 3277089) (lf 6375612447) (lf 6375612447)) (node (lf 16711622825) (lf 125354526933016) (lf 16711622825) (lf 16711622825)) (lf 14698569923) (lf 13208337187768711561254))) (node (node (node (lf 630789) (lf 16980484331) (lf 630789) (lf 630789)) (node (lf 3154436131) (lf 3473751) (lf 3154436131) (lf 3154436131)) (node (lf 12685025441) (lf 139653681234026) (lf 12685025441) (lf 12685025441)) (lf 122610379350171)) (node (node (lf 46731190542357) (lf 1859795) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 3383707) (lf 11879686315) (lf 11879686315)) (lf 14564335815) (lf 69825364451407)) (node (node (lf 7969822186296669536392) (lf 3162371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286613) (lf 15033491552) (lf 33538930286613) (lf 33538930286613)) (lf 6376005711) (lf 15504023779)) (node (node (lf 14966841503) (lf 3244331) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559979) (lf 138549740404776) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237781) (lf 1908841))) (node (node (node (lf 253959) (lf 1957999) (lf 253959) (lf 253959)) (node (lf 57727112224777) (lf 3490145) (lf 57727112224777) (lf 57727112224777)) (lf 5570650179) (lf 51133398294605)) (node (node (lf 7822230220957683957892) (lf 136905775456441) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 1187973) (lf 7449468971) (lf 7449468971)) (lf 1044953874766020744) (lf 140202699612375)) (node (node (lf 120407194820755) (lf 3227913) (lf 120407194820755) (lf 120407194820755)) (node (lf 846776247694688404) (lf 11275477032) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 55531981545509)) (node (node (lf 2617548835) (lf 3408183) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860077) (lf 123157785346106) (lf 68723570860077) (lf 68723570860077)) (lf 1540282755446259734) (lf 136904835915945))))))
set_option maxRecDepth 524288 in
private def p2458062 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32442924da18762078c6cfc33508d536765698ad09b3725bc568891c9b0323ac6c04d8f9aaa27c21b5cb1506d62cb468e812d0206363a6ccc61d1211346e017802b1a35365e3fb89049b1f23ac6c78b091ac22c146cb8b251b320e3c46988d5076a366c3ef89069b3723ac017802d005600a414289d312de293c54285d30f1a2c44590861d0fe2242a6ccc8eb005a00a44fe897913a20a143ef8d269b2f23ac6c988eb005e00b40158029050a27444e9897912de27f45478a4f071e234c46a87bf0ba612ec588861d0b62184a6cac8eb1b271f7c6c8c6271209363e016802b06720d941c78d8d990227c26c5c44318f536264b78a9086d72c5468e812d0382040c1b54d878d9218426bbc5b10c321bd4308436b86d62c146bb88f1164a35fe3f288fc9aef0dac582805b15f20004636897913fa2b741c7834102de26c44b089bb11fa1f7c3f287e7164a2c843af84cf03d61f4c43f8899166a255c49b4c6d95f62bcc017802d005600a44e88a4d050a1f7c3f287e7164a2c843af84cf1a321f4c588889d1136174c2cf809d0b362c64380861686d7016c57c800106d623c44778b25166a31b41a0816f136225844dd88fb12ae07aa636c1e3071e27f44bc89f111fa1f7c6bb436b83c605941b5833906822c2458683b1081636124a7c41712490dae0f1838f13fa25e44f8836b1afe2c940138af304d231b4135802d00560d9447d8b090762253c59a8953166210846c2c33508d9253e57d8af3129e1c1c384809c929f2bec579861709aa1f3c04e8447129d35fe47e87df03c635de3f08b21066a35bc58e8d0b805a00ac1b288fb161225641d88d0a86d723f43ef81e315e600b401580271ab22c941b28b0907620cd4267846d052a1f641b5823506ee237c3b480d30049356647e87df005a00ac3f08b21066a356268ec10d1a3935b6290867293f725dc4fd4d1d9ada2c5468e8b05025a040c1c5838d1aee35fc5964d83877e35226c0c623120935fe47587df1afb0efc4834d77960a35dc4788d73164935ee44c89469af3228404e4d778fbe2c141288afb15e635cc59284cf0fb234643ed874b11be2c4443f889b113a226430b809d166a1b24380893d16322b8c67a8971157d35d643788ce9ae71f7c12881e315f600bc016802b004e1f8459083351ade2c746ab8b0906ca27e44ba8a5511f6256438f8b310bae21bc5888923124a233c35d854d1ae3108c03b4d6f95f62bcc01386210b3223343a38749119e1bcc37b887110e6027403b831b036611a26b6cb151a3a2c1409688fd165a35864088d609ad725d452a4d6995122ae45294d6786ca359652a8d63950227e26b0c3bf1ab9357e5698a4e9abb23ac4834d5b996a27da6acc3651612355e1d882430529355656f8adc9aa72c84579802704860de4470834f069a1e9425480249aa30cd414a4d4f8dfe185a6a6c9591a9719ec48e4d49866a0a6a6a3c74d0f1934760868d1c99a7249c1f989250d6e15546694d1d9a3a2c54688c2511a4a2cb4081825d1a2134d669a89069a4b1f946928b249a3b043468e4d459006241a6a1c3d31a8325e45074d3f90de249269ec02d00560d9269dc4cf1a3134e625d8d189a6f12d42804d35876a0d945844d338fe2241268ec103025a094412e8d1c9a6321944924d2f8c662412696c4bf0bf215b43dd4d2b94ba34a65648ae29a4f0ed44834d258fbe23c43f38b210ebe348e26787d89a3b2c5468e8b24945f2b1c5174d1d9a0e3472690c75511ad347e2d286d9097e17e268ec8fd1659346e2cf85d29a3316c430d86129a2f21bc4954d1591322332689c6210dea1d1a688cd071649343e044898f12c227ac1914d0d884211b2685c46d08422cc2684c4211249341e47884cf0ffa189c3ec88df0c25278655a89e09a0b0cec1fe83609a07254c47c4d0186720e6c12e83650f7e33fe4f88cfd95be2a3a67dc8dd11b617a42f5837b0366154403b4cf98e9a1e2a2f0c4b70bc20dfc20f8cf7883a01da67ac59f11ad33362a38ccc99e716c430e861099e311cc298850d094633be5198acb144533b63d287a30aa621cc03b4cdb8afe336a675c2c3109133a644d809c99cf22444244ce591d22392671c953126d33863a7884d1055337e5678cdd95be2a8266dc31b01393366473894699af1dac0124cd58a92334e172807699a30af41fa4ccf8bf604345de4ccd8a92248a665c89f128d3326088810f197d331e5de80e117d533161c787bd1987280c660cab9152932fe130826318eb31d40084cbd81aa174265dc3ef03be19b265cc1830cd932de22083ee996b25cc5444cb3821a0e42658c25d071d32be31f8bbc995b17ec2e88cab993e2962654c5551081329e1f788dd129132964b789f306c5328e476876711c9328646c8840993f25e45264c83802208b46414c9d8d5601da64dc41b10d932661a883530049325e421884905e2152403b4c958c52184a649c8931085324645588a90139323e4c88c8d80c625944c24c8b92be0042644c76d0a42211a643c76d0ede0092642c0111907018c4af8acb1305320656f89fc98ff21dc03b486d90da21ac03b4c7d8a3e1c0c3354c7b8696102c1f74c79886624da63bc4cf0c1931d60448963159a2642639c991011131c64b88ad498df1224242884098db16ec2de802498d709a43ec4c6981ee17aa633c033018a068c0c2808b00ed) (ReplayFast.packedGroup 6 0x7ac4de896514de35dc5928d3b1c0e2c426bbc7df1afe1f845828b211adf0cd46b74d598ec221743d145618abe158202ecd0b165a2c241d28b1515f600ac014802700ba237447888ef164a2cd46bf8e0b160a04e41d881e31ab22cc42108925124e11b41bd8555065e06c403b4d599a162cb46a9c3a51a27254c47d405d8206342c5968b09074a01747078b351a262cc46a98b25162a2bec5798d59088a111c6de8d7a9aa710846a988fc9a270e9458a802b005235dc09c8e151a262c7270bc3b11b3d344e0f185991a2538561d28e1392b223ea6bbc02f0056269c4d4897912de283c52788fb12b2374458e842d088635dc5868b1106820f5448a85d69c1f342c5968b09074a2c540928afb15e600ac01480271c1604e40f18e0f12a6255c5988b1d0842384458280531afe2c9447e87df0c42166426784fe9c230ec46c24e0f9a162cb4706c3a511f5382e017802b135225bc52788fb12a6255c5988b1d0842382c58885d70cea249a705cafb004e16c430c86b10bd224ac07c8de69aa735fc58283b11aa527ae017802b13d538261a5840b06f1368e1d88da29c0f175c68d8698933329dc4b6c08912da2662685c10d1a1538161fe83d49c07169436586529c0327ec1b44dff91c2210a6e9c5b91ba5342e58a8d0b073223ac483881107422c1269aca4f15a629ea685cb151a16188c30e8b1d162234d46e2cafb005e00b401580270bae19d43458b31124e248c1fb8421084a108c4258b0900ee0da443c85d313ee2c84468897315121e3a69aca4f14aa25bc4ba89f911d636dc4838d35076a37126dbc9d3005a00a43ef8dc31b6d371619c8b089a172c54475802d0056334c58489d1867227441c6836513e625bc4e98d0a93a337144e84dfd911624d26fdc6c9127137e66ed8d469bef21c403b49d98842249a4bbc97713b1275656489d49beb35545414df39bca24726f8c9f106c90176086805c9a8f00bc0168d469bdf21bc6f6c4b50f4137ae43a88ce9bd321c44674de790ea31fa6f2cc7113e9378e6388a509bc31d343df4ddf9b622c426eec6d11271376e6dd89d29bb322b44a34dd7899e1f4a6a9c7df0fc2354a6eacd5514f135e618b809c993f327c56e43878dbe221c49e405d962a01740b2802b00520e1c2168385071204e44d4896f13e635e459a8dd191de35626e0c6f5129535e62168433161a00b4015836518f62c226accafb15e635e22b0c5611269286650c84089a1723ac482802d00521f7c6db4cd3876a24221c5cad313e50e1e02e8125020600bc015802919a609441c3838b027226a44b789f3149e356459a88ef1b822cb468586f51aee2c442e9859b1a4b18843084d0b91f62c744ac8b3115f600b401588fd06ca34945848b050762108419a8465124e342c22381ad03f537064778dc31a6b00b40158d349ab337045968dd111e22c9412e8b0504a235626e8c8fb12ae2c74310802f0056374458885d31a36166c58c8dd38dd618426e0c8eb0c4e37044824dd18b62094457d8af3004e3464308857d099e1b2437b8b25013a097458283291ba2254c59886b10b32204c3a485e5119e07dc2588c7e9ba324e456e897913e200b401588f906ca1f7c3f08b091aae2c826e2c8eb1b89334e02e81650206334c1cc83a1074a2c145968dcf91d6373640889069b772b4c5424cd3805e00ac0148139134e26a44bc896f13fa293c1c788d506720d042e98b09161a2c442058dcd165a334c6c58b3499a700a40158139134e25e44fe838f06822c3419b8dbb12ae254c58e8cd31661373630e89d1805a00a44758909120a0ed41df87df16122c1419c8285071e32044e849ad950226b26ddc02f005600a409c89a7135225e44b789fd15ba293c6dd4cf391d633ca6e5c80f1209372644087c29b8f12c42f24dc184a2341c6e049b1959626c26e2c9051b871fdc6e0cb25102a09745824dbf927215b449b4dbd8e0e02726ddc939071e23ec36488d5165a174c4758cf3162136e60448171132226ce56689b29af325244a587090e0e35e202ec10d00b936de1428db590222c126d9c5f90ad624d26d8c02f0056369a669cafb004e334a6d7c6f9199536b640189049b5712dc03b4da78b3a174a4ebc97313ad365646b8d1d93e22b7c55d4c918dfa147c3394c6d8956179238fc87b00ed0dae4778d7680bb0dac58a871f1a3a04b40e08103071201724f5c68b0bad0176216816500ba016c57c802d005600a40008c91166a10cc21c8b0d02de26c44b089eb18da2c1463d8b0906ca27cc4b789d306460a02648c8eb03c600b4015802919222c646368b051b4e2c241b289f312de274c6ca82849b4f23ac0168029076a24246ca861d050a2c444ec8d1b12ee295a636c1e3077e367a38fc36b162a3474096871f164a23c4596842d03c605940818afb15e6369c5828c6d11fa25e43ef87e715ba2c843af84cf0fa621fc44e889b1132027459a81e10d921bdc49a89571639369e596842d03c623ec6d38b350866254c5868b31082236a619a84689b4f23c46d0c89912911c7e0968b2d1afe2c141c48b2d085a078c57d802f005a00ac0138da116120d9447e89f90fbe1f844ba8b2114aa0cd46b788fb163a1c7c4ac84690bae2cc42128423162221bc03b8da58d72248a6d1c33508c536862168da099232bec57985b90dfe19b4339861703c2254424585470aee)) (q (ReplayFast.packedGroup 6 0x3b1c769849d1d953b1e0aa8ec706fd3b8e5c78eaf16fe3b345d387e71d4a3b8a776c84d12353bae210837e9dd309743df4ee39d5e2dfc1158b8315a2087c5d18ee31756213430d862917163b741fb891f0c421a2c5cb4ee39dc63b9e3148b7a9dcb16842d18c849dc73abc5bf822b1706087c77184210702177c4934ee3824a08ac5c1821f08423b7276fc74f109e127c3c44edd80ca2bfc1bc8381069e03f2767c74f0f12175c2e7884f1dbd3b367578b7f04562e0c55e8a4f043e3b347678edd1dc3189c5c74edf8b423b2276ecba31da63b6e3198b8a9db31fdc4834ed7826e3b564fe8adf134d3b4e3a7859d1d6e174c06a837c9d9f240c319862717162e3c2ce8ece9da33ab45cf4ecf97461d3c3b980ad0ba63adc06a837f1d862e1c20b8e4e9d9b3abc5bf822304522af45278ba30e9e2cec57d809f0c4e2e3c31986390c7e2e2c5cb8b7b093e12742ce8ec90ba21a34031898312c2257c765c011068a235a764cb3b15f6027c06c80df19093b1e20b8ec3170d3b163fb8eac9d870d0446b4eb7866e235a757c21f015a02a47578b9f1d6e2e9c3ff83bf05393ade7578b9f157a087c5d1874f015a02a43fd829d1d5a2ebc7418957172e0ec45c1833911ae18843168eb69d1302bc0568e8892c72b344b14c8f991e0222760c10d07253afe419882d0a6a1432759c3b905393abe52780af015a3acc7578ebd90963aee40988ce9d7310845c14eb7971616745c74eb581ba0d8a759c21f015a02a43ef87e10f0a0a745d383b90c66189c31f8b8317162e3c5bd8da781c2369a757ca85043e2e8c3a78789092e3aba758c3b117053abe3d580af015a02a4047808d167e204c14b84fb053a0e6447e8ba70c4e09d401184d69d5b02bc0568d149d5722644654ea98d9219b2753c98300c53a961cc88fc9d4702bc0568ea18fbe233a74fc6c90e893a76364893c9d231b243668e909d370eac47d4e99888611a274bc6270c7e2e3c5bd8e958b3a3a4e07085d09d2319ac5c94e8f8976125c27d4c8b92c2322a746c3f708d13a2e1d288fc9d13212c4674e878fbe3a160568e4e9d070e6447d4e81815a02ac48c891f12a60fdc1fe8baf08d2110c5c34e7f81c20d8a73ecd690b9d32462dc8c909cbf0224447899714ea2ada330c8e50922397c33089229cf70a8c15486530ca205a40b6850b0a0a321273ccd5b0f1528ce5658a329cef12142a284b89ceb16cc3364da59ce635c443a8da49ce7249c49286bb1bcd39c63a6874f18aa224462d4e6f923a2b3c4bc8add18f139b61b2836707320fdc2364de98b2e37a2735c0cd023935c62128d709cd3153c2a587a09ccf227413687d49cc33984732c6b510f2248a730c71f1cc1398e0fb86b70e85398649189250d6e35c272fcccd0a4539764a3894b088e336a707c4d51c1d396e2aa80770d6e21f272cc8f10046134c3e987d9113a09ba72bc6270c72308272ac5510971394e44e88cc9ca302ac0578b8f172e188c3a34e4f80ce01a4057887d119d393648388eb162e2e3c6168c1f12aa39246154e479c8621e443d8e469c971d7c3d24e499c8621dc43a8e47993a01dc722c425124d390e491892508463272720c1cf03b611a264ec6ad19392a862bd856f1199193648f8acf12f22a8455d882b0c9a235a71fc89f1c7b163c4664e3b877a38e60fc81609c6f18ec3a34e3588420dea719c4cd0fa538c646f85ea9c5f0fdc470837a9c5b1bcc39f4ce9913a33a2715c7f90fa938a60fc8d849c4f03dc318815c98ff06b42aa8c7e9c4b0cd42324e2389521e92710c59909fd387e467830f11893876409829c9c3708d470cc2670531385610583789c1f226c3e94e0790961e826efc4331bb936d6594884d16413446176807699f71d2c12887d493e70eec48449d1965a27441cc8ddf1c0e27cc584839b1b6927ce4758b1500b62c04688802f005633ec588859d13e6174a705c97915ba24f2703c05b1602377c6888df987322422688c6370c562c446888b149bbf0e6402d8db71601374648c8a6f9aaa2b3a4e8cb2d14de2c2402d8b01005a00ac4e88b150782377c4748b2506720d944fb89f912e625d45448a551ba224343ef8d4710122c826efc05b1602274458a83c1120e24244f98dd18c6e377a6e2c89319b127465378b0900b62c04016802b0c5627426e1cadf150536f669585f89adf2b2452e4a6f94de016c58083bb005a00a46db87df1ade334c4748cfb164a2c446d88a4f14a625bc4b989d31512351c590880b160a09741424d6f80b62c041dd8db70c6e18f45888b1d1ade37126dbc63f121935de65585f89ae72b7c52c4d6f949e25bc6db4d119b6227ce5298973151227ca67dc8dd15f6009c07b8cfb06f60bb41be4a6f962a23ac02d8b01077618ac537890a9a1733f454149f38fbe1fdc40189f3164929be4088b050fbe00b40148dc30fee200c1428b251bf22c8202dc10d00b527ce6a38b2092cb236412188070f4522b643b805f884e249202ec76111c9016e58a805d1a162cb41d5802d005600a419c836513e227cc4fc897912de25d44fe89a914aa04e447e88fb03c61f7c02d88f111de2c9459a8d7f0fc2255c5828b211ade2c7202dcd0b165a23ec3ef810902062bec579805b166a37442168445088e0e3c04e82511a222c146b984cb164a22b43ed405b83c6017c02d8af9005e00ac4a98957163a) (ReplayFast.packedGroup 6 0x2af45518a5912f22a0c52685cf092e1e9c5cd874f19ea20b41a3878110a23b1a791c59d1cd90346045806501a2061a790cb8b015602a40458b3f1e423c8c7924f21971e02ac054808b167e3c84792c15b019f033c0914f218b3a02ac05480d51e41293e05780ad149d3c867838373149a05844bc81031e413c8e0328aff019203fa743ce8714993c8652c85fa9e273c4c1b14f1f8046007c32d806900ca1afc37a85c29e3b113c4844eb7815e02b4449885f11952a3e5d1874f12be203c744878b150625e455d8a8f1c9e239c3b980af015a02a40348aff1d5a23345cf887f0f7612ec31984fb171612e4243859d09123adc4724e4f9c9e18e45cb4e4f975e2e8c407895f0e9e02bc0568e890f162a0c4bc8a5915762b74466887f0c662e2c2ce8e4e9e3721fc4644f158b3a173a747c21111c92a264078e8f1e2a18cc5c5859d12be2e8c3a780af015a02a4744878b15062a244bc8973151e294c2e9849709f612ec75688cd173e3c6643f87ba9e2b18fc5bd895f0fbe3a3c4738f150d923ab4483894b173e0e6421687e316fe0ee45c1810d06720d9478bcd8d07213c563ef8e8f11ce18cc5c5859d0c7e2dec4af8ead120e2e7c1cc87e316fe0ee45c1810d06720d942fd8f139ae627c2747c639172e2ebc3688633171616744af8ba30e9e02bc0548e891e262934529897912e6296454485f91d1e1e3a789c633171618e45cb85f1011e022c389859d015e02b4054808d00d2019478385d30cea1a2c33b849717562e4c27d88cd124e22c426485250cd619bc20885c103093b8674785f89d0f25e452c8e6d821a17ea727c6d111ae24f468ec3890bf52a165428b7b0c7e2a145bd8ee1150a2dec7278ba71746257c5428b7b0c6a2e2c06a8e87175605543a780ad015616747898957175e11b4235844308422e1c5c1833b1d8634747364f13950a2dec31a8b8b0b3a03540aa8773015e02b40548b3f00ce2bfc47b87df0fce1f8477f8b7f173e0a6c756820b175e093436880e9004a132427d84970ba629344bc8a5915ba17ec6ee838511f53a1e4268e870c6a2e2a743c63f174e3a1c770c63b172d3a1e4ac868b12322b544b88a511e0e393e3148b8e950b1dcc5428ee11d0e393c5d34f0b8772241a783c59d0ba13b3e0f287289c9f02b4055846d1206393a743c773015a02ac7438ece9da31f7c3f08ed09dc31dcc0928a851dc23c1c5d3806515fe249c2ef810101fa007c01080c9069e3c2c47288ed173e3c461d28f0f8fc223f2785c7710ff23ab2783c06515fe239c49385df020203f400f802101920d3c4728ec50ee13b865d1895f1dc21d3c0928a851e163c3c78389269e1302bc0548f089e0f01a40328f069e1f2e8c3a7895f024a2a147708f0b011e022c034806515fe249c2ef80fd0042032406285250ce61c4c7878627174d3c3e5cb8baf12ae3832785cf0b17263c3635089269e1702bc055808f0116190c78585df0c321c543a24f0b8c862ebc06a8773015e02ac054808f011601a40328aff171603f42cf8021097218845c787150db61d1433a85d1149a294c4bc897314b22a242fc878b09763c263ef84fa9e0f177c35f4f058a4a19ca770ca8510962e8c426892517552a165d18a85109a2eac2108ee09a9f23bc6a74ee1950a3b845d38b83075623f43ef8e88950b3b845d383f7024a03544af8ba30e9e019457f8a85170604041d5836913ee25cc544878b0fbe1f845cf8ead0c5a2ebc5cb8f0392ae23ea542c3f717461d3c1bb83731dfe1e2c543897115aa10845428bab0cea247a77fc0ad01521f7c3f3829d16fd3b8677f8ee09e0314943384eff824a203c2f88773015e02a40478b3f00d2019457f8633020203f41b98021120e12e447484d709f53bf644087ba9de71b4449a4ea39bc6247a4afcea3174e257c1df83b516fe08ac5c1495f9d462e9c10f8ef316fe08ac5c18e0912be1f7c77e495f843e3a8c5d38ef316fe08ac5c18e0912be3bf605680ab011a022c483846b11ce11324afc21f1d462e9c7798b7f04562e0c3b980ad015601a4033846d084221f43fb895e9df704345bd4ef986820e424afcb7f12be25bc5488ba30e9e02bc0568b9f11963bde43f8ef584ba1ef2779c0ad0152204414e4c7198e22a1a751c95f12de2a444ff8ea29ddf1f9c5bf4ed38fc223da751c21f1d463b4c5bf80ad015602a47778399076223f45c187df0fc20ce414b8b9f04a23ab41c78baf1de310b4219846908222e1a777c0ad015602a414e87df11fa3b8e2368421073e2e0a76fc8810f793b4e05680ab04561f9c5c184211d9f23f41cc846c9d47087c5d1874f0ee601a4033887d1d9a2dfc75180af015a02a447e839905260a7412887fb11962e7c43f87bc9d9b1f9c757c3a311f9257e7668ba71d5e2dfc3f38ea512bd3b2e2d38c8a92bf257c7668ba71dc617c47578b7f0fce08ac5c1821f1d9602ac054808b167e03dc1be8159069e048a542c773174602bc05680ab00d2019c5d5887d1dda25644a98b97175e1d142358a4f928a232a4afcecd174e3b8c7578b7f0fce08ac5c1822304522af45428a4f17462e2c76f895f172e18ec765cb7b1d930eb447e4ec79dbe3b3c2e8849d1d91260e3f38ea492bf1d3c5c5859d1d6e17c410f87170c82257c2e880d512c30ecc1be495f8e9e167475b8b3b15f6027c345868d1756018c4c1896112be))) (q (q (ReplayFast.packedGroup 6 0x23e27b9c87f1096232a7b3c0af015a3d9a774c74d1dd13dc630e8f40827f022c59f813f018604727b7c34b07dd3db605780a90fbe1f9c28084b517353dae05580a907320e7c1d28b8316f6187c07b81629ed329bc48e4f67919e2334425887f1ecb24647b1ca6f12693d8605780ad120a1f7c3fb88cb10062e7c425897317353d7e6ce8a7a9ebb033c047808b0d4e1ac43884f5b82ca194a78cc42d1291370e25d8f1892eb03544ba4d7581e20dfa656c0f716f525d624b85ea92e708ac67c40d180d21bfc03286f50d863adc5d180cf11de02bc05680ab01a23d4446589490fbe212c490886f085a110c2368b87073225cc5cf8f4f12e92a566e189fc92e70d045cd874f0732204c5cd87df015e02a45bf825d0c360e3c4fe8a0312f225cc5418a95195a1e22068c6ff00ca01a437a86c31d6e2e8c05780ad015621fc4a2889908d611a45cf839907ee248420884210eaa233c5c38b830fbe0cec068897591fa2e9a068c7df073220444018b7f173608ac12e836119fe1ef2067c06900ca033c06886f50dfe1afa068c0d1019e25d46ba8b9699471f7c47b8ca29eb308ac3c64f578c5627ca7aac0af015a233a7a6c243053935d66ba8baf12ae3d327a9c80f1b213d4605780ad11993d3e05780ad0fee23326bacd751e9b2e9c7a5c80f1dcf23ac6c84d7591ee1f7c6ba8b9b0fc22e7c2678ee69aeb02bc0568d749e93212c3c44ee7815e02a447b88fb0fbe0e9477384fe9e8f02bc05484cf0ffa189c27f4f4581c20d927a1c7df101220545cd8b7f0e9a3bd24bac0cf0e5a25d45d38f4191d6372a79fc3391b13097446b87bd1b122af279ec38f1e772b8c79ccac914013cde4018b9a9e6b2b8c795cac915253bbe219893c92eb19d45c580d1019e1bac5c9859f1e562e0c1cf833912ea3bbc5bd4f2d90be22c2777c0af015a02ac47e87df119e2484437846d17360ef47774975815e02b407088fd0ba21f7c5268a5512f225d455d89f911ae0d943bc8d7517353cae06880ab0ee21084708892516fe21bc5cd8f298fce23f23b8c0ad01560e6468640d1819e01a403286c70dd61b12067c08f0116033c0688712819f01a403280cf0d8e1bbc36240cf81a23cac06788e71286190479480ad01560ecc23540cf8116034479586c9167e033c3b88ba70c823ca41a781231e6a3cb447e4f35815a02ac054839902b20db42364f2997063ca45d347718cea1dc4799c80f120d1dc631f87709d2f21bc3d147c580ce2bfc10782468ee32e2c5c78b7b149e16747438e96829329845408a04819f033c472874b0116023c068870d0cbe3cac36480ad01562cfc57f87c5173e1dc43b18765004a3ccc5d38641029211b42108b831e530e7c794414982aa05240694f33971e2e2c2ce808b167e019457f8f3307820ed4090810101a53cce05680ab08d611b4483842d088610844058b8717062dfc12e839b06763b1e761838f157a2b4c4ff47719d8e1dc4651c80f174d1dc60688f2b11ea190475b8b9b015602a45428771194605641cc8f289e630ce4797c9791576235a651c08b167e048a3b8c01f00421dc23e2c8e50e962e2c5c7859d19461d7c66b8b9b150a034c0818ead0f8a25242218b870bf63b0c792ca5b15a62af2763c0af0152354c247848909f5354e05780a9011e2cfc0348aff09ae12e427d4a898fbe1f8c4838b7f1d6e0f0c1dc8a8916f603845c14cd7967e2bfc3b48cd681a31cb406846618fbe2334467889910de2e7c3f08b9a81a33cac5c58b8f0cc22e9c06886c90cea01a40328f2516f6354c37783a50d8a23f47638f2d8fbe02bc05680ab084211a44a288cc9aa7023c0458baf0e2a1a846a98baa9e572e2c5c78661174e03443648675011e022c03480650e261b1c7928b7b074a3ca605780ad015623f43ef88cd119e251449084689e4b167405780ab015205840ad839901aa3c1c526897914b217e447e84bb0fbe13fa330cb8b015203440558f2502c22dec4848b8f0b3a1b2433a80ad0156023404588dd11ce39b452c8979149a3c1c0708661170611ac793c40b08993c965c78b8b0d9219d478f83c116f53c861b289f912ea29547834d779aee3c1a78fc3b51d8f25bc5c14cad8f7e125c25d84f8949f0ed45c1496f8b3a0dc60708e871e0d03460818b8b171e16743648675015e02ac05483711706293c5d385fb01a2296406a80e112f22dec52681630b9e0e6424b896e949f2e2c33a86c906e22e0c0818b8f0b3a293c5bd80e11959293e05580a901162cfc09180c30782058a1b8c0ab0152022c59f8371149e2e9c09083bb02c5293e0818b8f0b3a02bc05580a901162cfc2fd8a5912f229342e784970242058c1cc896f91fa1f7c280437182062e3c06a80d18b3a32b2067cb8f011e022c59f806900ca196c36287150d7e3c7c39680d106e2033c05780ab01522cfc57f896f16f6056c0648025091a121c27c496f92de02b405584690732238c364808d00ce10b45278a6112ea281408683911d6e0d0416383f3170d293e7918b8a92df02b4055846c8cc30354070837b17050dc632d806900ca1afc39686c50116023c38a8f1f1726238c46f88db17162e3c3648675015a02ac4908a4f1e422dec235894910fe023c3308f2314b225e452683711d2a2e0a1b8ca5b12de299c2ce8b3b15f6027c0468067082e0dc45c382c5108e2e8c73d8a5b12de) (ReplayFast.packedGroup 6 0x2340338aff167e023c0348a07022e239466b8c87173e2e8c7de8b9b10fa213448c8ad515922a4c458880f11912a4e5c78ee3174e23ac06789051f5221fc5494a0797060ce447585b90c22040c046808b00ce2bfc59f808f00d22dec08e839d01963fb45d78fd7072227fc5038ad314422b4457480d11232247449b8b8710960fdc43f8e811faa3ee27ebc08f00d23f5a7f6c8eb0b72184406588e51fb219cc41d8fa89fd73b8c5d38feb171d3f5e21684331fae2e1a7f5c8eb19a53f5e74083f511ca20fc3394f6b819e02bc055806500d21d1c3634f598e9a1f8c7ac4ee3971e3b8c7b54efb8c363bea7b5cfd7175e2eac4a988fb019e02bc055806500d23dac1d286c716f618943a34fe9815e02b442588cb119e22443f78ba3109a2e6a7f3c1990e493f963aa88811de93f8e078837a9dc734a43508b97171e3f5c5d780ad01563c0c1cc8ee29fc328845034fb991ca2104421852104323ee27ebcfd71fbf19843b84fd797563f7c5cb89591fad3f7e06780af01563f7631087469faf019403486c71fae23da7edc11d1fb300840658f049faf3f147eb8b9e9f8b1f845cd861b1f893f5e06788991f513f56339883f07e53efe41f83f49ef3090c1494f61877a118a694c0cf015e02ac03280691ef234a43a386be9a533de40678f611a522e3c77dc8f11df534a66948ba71f7e1ac45cb80cf1ec235ec5d7895712f234a45d38fbf0d622e5c5c986cb0b4a3d847bc80af01523d44756887f175e255c49a8ae3159229742fc84bb09fd3f4e2fc87bb1fa3330452f4fb1815e02a459f808f09fe140425384d69ec334a45d38b9f1f622e6c3f08fbf0ee31dc447e4f43873e23f278ec95711ed34a67df8f79019e34a45d788e7129624144a388b31e3a2492549ca931e853cb605780ad011a023c7a88f2d119d34a67bc8fbf0d622e5c6cb8fcd17261b344968ef1127a34a47b04d9791d2365a7b0ca871f7e3de405780ad1ec23f3e40788ce9ec334345c180ad01560234047892110be11b445883bf1ea22dfc47f8f609f9b02bc056887f11963d3c42f8b9f11022e8a778c0ad01563bc27e5cf3512693f2605780ad10962134464889117453f1e13487d49f7f033c7bc806500d23efa7e2c7df1a6d3f0e1a5805c9f831fc43ea4fb19ef23ec40348065019e3efe05780ab0e8e1b0a7dec8091a6d3eee1218b829a6f02bc0548d369f7332641624fb791de18327dac8051bd93ece43780af015a200c4674fb190de02bc0568f9e9f1716c43064f799ef23e2c7d7c621171d3eb63af82430fea1e926b1ca551ac60d8a7d5c4970b9d3ea647789469f4f21bc05780ad11953e960a483909f173e2c5d3806900ca3de431786c50c7a2dec5c58b930b4a19d47d28baf0db60dc46868b829f4b3de47c58ba70c7a2dec03480650c5e1b145c580cf0cea239c4a5842d1a1a2e0c1ce8fa09a1b02b405583b51a193e8e00f80230b853e8608680e106723c1c1c88f8d990229327c5cb931ef201940348f8b0db63e345d74f9f900a233a7cec74f0f1535ee4768d7a9f1f0e44664838e9327264c0444f8b9ef22e4c2d28f8f175e3e2c47d8953175618ec5bd8f7b1f3702bc05680ab119e3d44490887f08d210b449e8f9995c63e5e5648a5d1cd93e563f787a09f270e947c8c63b16f51dc61cf877117053e3e7bc806500d23e367c588fd0cc218b43624f8b873e2e0c3b88f7900ca01a43628631074a2dea7c4cadf14b218ec7368b7a9ef32e4c03280690d7e1b0c31a8f789f0b23b44a34f799ef218cc5d34f7996f63de45d783a511fa198605780ad0cc13dfe2d286cb1cd93de62ee861b172e255c3668b7b171e16947bf8ac915c63de27bfc0af015229742fc84bb12f213ea7bcc9571bba10b405680ab1d362e0c21084689eeb02244ca8ab5137e07a26eacdd50e493d76219834112723cec1c84a7f950229fa77dc5b118ed3a0601081831e09337e66f882c994716947364abb8b362392507c39907823bec1c849fd90961e8a396c3f7123903461fe891c819f033c7ba8f5d01a22e3c33a872c92e335cc53c472d815e02b4055872d12e211ac4a28ca3119925e63ef88f692e30e641da88fb174d1cb65d580af015a02ac033806517061cb44a28943088623344658b870856212c1fe846d123e2b547418971174e2a1c1df89031ec22dfa396cb8306722eac05680ab08d611a41cc83f7123a2b3c7418979174e27f447383bf078225245bf8b7b113204345cf825d0725033e7ba8bab1eba03445c780cf0d9219d47bc8ba712b22e5c34e872d172616945078e8112f216947bf8aba9d030e6405780ad159e3e145c18e8110963e1e7bd88ce9f0b0e641d88b7f1eda23f255dca651576194c46b816506720d045c18f839b162e1a7bfcf7f1f0322644498b9f0eaa2e8a7bfc399015e02b47bec8cd1ef71f7c47e4a0f8d9202bc05680ab08d611b4216894508860fdc4658b8710960d0448f8acf12f2283c5328abb07a6194446b829f1052140c3a5884917453de67ae88e7019e3dde3198dca9eeb0344067808f01161a9c358870c9ebb0344067808f01161c4c34e871481a3033c0688baf1eba2eac7ba895512a62e5c5d3862f1e813dd60678f771eea2e9c6ccc8eb1b313dd60688f5d17562ebc06786c90cea3dac7ba4f7781a23d745d58baf019e1b2433a83991ee22e9c7bacf670fbe)) (q (ReplayFast.packedGroup 6 0x408619a8465077e3064741846499331e843d184a9046e32648108024a0ef0e641cf907693eb2b244fa50a391e22392551cad31545264619a8990a11f0684233499190fe413c3ef8b8b16262644207840d20f201da828c8e7129126465898b53209e1f7c43f8465077e30641de8991183a423c8288b8b204e411a828c8e111ba4142847c87f0fbe305444087e1118e305c42e8c12932311a43ef8b8b194e409c8164985a122221c0448991159a2614847885510a6018a850c4b30f51427e43388410a8a1e8284ec1cd07dd426e0ec83eea13316946064c7f924a31fc493509790c2218c03b498f931e022284ac5131081424e17282c69b8323bc6e050918d22101448e508f9236246420284030d1e018a846c30506060e3a845c43b21131b5c49c508781ba10141b15085833a0d8a841c66b181d262e0318a751315420636d907f8b4a17e283ec67b181d41ee3358549119d41e6463854f119941de81d8be4a0eb074c2355073867204341ce8393029217fa838cd9d14b541be2088925124e119423382eb0aaa06b403b438d871a04ca836c95312ae306c6088411124a10446f3906b83ee11a2831c74d1825413e8278399077e418a4b1c9630021411e8238468a0cb1e8425986c69bff37fc1f64a27958e289a827c335209e40ec5f29065176e0e744068b8b16261194235840f081a01dc25988fd183240ac48688d911ba18e43d087a5205a07ec433823707ea025c163504fa0ca2edc8278e8b183141a65208a25959a2892827d065209e23745a98b8b162623a440a890d0c720cd481bc46508d6102c207840d205a07ec1fa809720be40dc14a5065866a4192833c411124941966db8c1908ca102c7a18be49b6f20546db504f866a413c5db846508162f941ce8dcd20c723f460c504f866a1194235841103f2306c608904f183241864ac88f6a09f2054827505f841a093282ec05102b1416e10a821307d9416647087610eca0b1c1f6505780a218fc0b050558cf62462829c10d176d414664c84c90fa5413e31f890aa09b0b841f6504b84c21d643de50499ba618442de8186a08f40b41f75045910224d2821c2c307d9183e46d860ea083087c1b0503f91d6242a81ec4a90f4140ee1218e08a07316644675037842609d281ac4c70c1940ce37f8950a06316e4472502f8b3207dc811502d839a06840fd502b9016241a814c5a5181d409e2cc88cca04b163c27d50239bee233a810c17707dd407e25987a0a03b0fd41f681a5192d37de4398df694572b2c515501b868210cc1ea50198b661a9c4938e75202f19ac17881a5199a01da80ac75f202713343ec4fe795aa29f43488fe71239404621d86e51271403e18a82c6a01b1aec35c8076a0171ad435b8076a0131f8447c500786fa0de40d780fca00b00dc3d2500390223c2a800cabd11ad3ffe12e8cc58eaa33126bcc2370f4529560708a550ba133d60238d7894ab295467a8a8115853ff6450844912913fee19588a111993fe63b58ff7808e0c5c1374ff5806600dc2f54ff390061ea27f8c5b10c3a17a27f7c54d12453fb61158fd912e53fae5b7809c9fd3076c30b4fdb91ce23bc61444918cda19bc24885249e4b1d343a78c529d873b0c7928e6c931f2b2c4c74fd99ab60d827ebc4850a493f563198c369ea300cc0d78de69dc3235c79285f894bb00cc01b85ec94a3293c5d38a071a52033c05780a90cea1a843538b97171616747ea8b9f1fae3f643ef8d7b1ea22ebc43f86d1126a2b8c5648a5114ba3b842e74fd9819e293c5d38d290d422e5c5cf88f71faf255c6bd8bae9e5b12ec7964fd5949e2e6c5d387e10ee13ef619d83609f73173c6b4878c9e5b040c2fe4ee392ae3b4a75bccc3071d293e6948ee30d4e2e2c5278b9f140e3ecc5cd8f2d11ce3adc7d08a89151d3cb67718a4f101e3cb27d0c8e71b953dae56a891e9dc73b8c3198f6a9f37239c4824f6b940e293c77185f11ecf203c7d84f1f909a2462771c0cf015e02ac03280690d8e18e43a34e5187ee247a52ccadf14b217f26fcc8910fa5335e3198fbc990f2b245284a939146251a527c7f7149e23a44824a4f901e2a4c5274a8795922a1a527c8e9120e2eac5038d29015e02b433a8fe9119a22645d78c87172e1a7431e8b8b16f6167478f8cd712322b545648a510ba203845274cd7873224c41da8fa11705321e5038bab0cea1b444aa8f669527203c7568baf1a521a845cb8a070da21a9c5c5859d0c7e3e6c5bd4a07971e3b8c5d38627140d26ae56489aa940f033c6948b8f0b723b8c5d388eb140e1a9c5c586110c1a12ec0458b3f011e01a46868909120a2e0c1e083bf0fbe2dec08e8e6b16fe03847ec88e50e961d843b38b9b173e08ac6804a07971e3b8c5d388eb1a5216e4067808b167e023c0348bab152618445038e5112aa2ebc7d4890911260f047ed4a939dc62e9c5c7806500d2187431186c6940f2eac5c78ee3174e23ac69485b9019e019c03286750c22040c7b58feb1706281c5498b870856034456a8ac91402321c5d78cd7085a252a66bc3391bf20e42643cb8701a22b545648a01067202b4055808d011624b4219844d07220e642314a939a523b8c5d380cf171e23ac2dc86110c1a02b40558aff167e326424584830ce617ac1f183e9027e118a503c6751a523b8c5d38bab019e2e3c47585b90c223dac7f580af015a) (q (ReplayFast.packedGroup 6 0x9255fcb4b00492ae65a18024956b2d9c0124a9d96c60092540cb47004929d65a7802494db2d6c0124a67967e0092532cb3d0049024e049802481230244012404980920092023c0470049010e0218024807300e40124a1f95e6009204ac09500490116022802480c7287c0314011943e00424c0ca1f1301268650f89a09373287c4dc408994ea022251dca751475262655a898892d72ad44b54969956a25a2521cab5148528e655a8a3893872b1c4e14967958e259a530cac71539273656389cc934b2b1c4d2499d958e26724bfcac712fd28d65668a3493bb2b344ee49cb959a272a4e2cacb1389276e56589da93cb2b244f2499595922652525cad32001265e569899694932b4c5334a1195a62842510cadf14c90b7651082dc931b28844c64a179442285a4d7ca21135d291e5408a6c93d32a0453049c195722702104cab90411235e56288d693cf2b0c46b49e5957e235a4e3cac111ad16be52585ae938b291c2d749c3949216ba183c9e9060d0b764f382dc9383279416e4209938a08224cbc9c1041126564e18208931b271c1044089932e02224c4c9950111018e4c68062930f261c031496b9312018a008c96b002125a64b4801092cf259c0084ceb8ede33aa2f0c0370bc1396600e8e58999300f46644cbf807e32fa841c8fb188531fe0558c7ea0ef0eac47e4e818b823a0272ec0491cb941b63b0909e9ecf18cc7b34dc98eaa37226dbc3c31b6d36864768da0a02b1fcc80a4d7d901635f282bc3c320ad25ce3f189729ccf1dac7334113807a044a191c0a50645339e3b38ce683d3028c0f441eb814607aa073c02b01cd08be016822e846300b41184265807e0992260c0410981130e02084c2894700bc2514cf1805e33c2250c02f09410136014804c8b0f029c2c3404f8052013a072c02b01c9417e170905ea0770ed4704502d876240ea72ac0371ca939ae0228e6a9a7723c469d44d78092135a07dc03301f503f601980fc81ff00cc07f40538086014a0fdc0ab03f5336e0248cda823b011408e4121808a048208fc045023d09ce023827284df011c1374123808a048a080c0330201093e01a824e84e3011c1384275808e09d225cc0370971093601a824c849300d4124424b806a092a123c035048d3f5e055902c9cef15147eb4e3d806e39da500c235047e0b1a41bcb8b162620dc2218c1d14020cd471e8c1b0822249c49290b11bce0efc35b8c1912ae304271ec95312aa30646088ce9877e2044568c6391219280671e8c191d060cd45c58b13140242c460d4a01866a280446d8837088630745a98b8b087e110404e842d20da30544788ce90ff6303446388cd1542413c425859115a23042836ce3d20d9408602881609f0f147c3354e9d8a3e211a71eca0111b620dc2218c1d16a62e2c21f8441013a10b458983bf11d6303419a88111542411c486884b209e42c460d8ad10c723042568cddd15c22b4c56889190cea19ec8414a01906e2d4c5c5843f08820274500833519d21fec71e4d2189aa1f72500c837088630745a98b8b087e110404e842d182a0cd4810907707320efc1de8457076230645db8be512a6255c19c8c1b182216446908ac914020e440868c0d0de61d1435b90b511f934864a98c1b2172255c6088b8b16262b8c6908de70d6e3a743a24d2187323e1a55ecad3157a348285cc87f1102232c42f8c16a0ef408419a8837088630745c58b132172304485490771832254c60d84111bce249285cc9571b9a306285bc6f30e8d42d65c58b130fbe1f848238df7182541de20781f708d9408683b8399077e4082859c85f124942c62088c7f08d942be28f8840a0ef30546e6906d983241b4609907711f541be0fa846ca0db3b4c60c504f8b0215cc4665047918e15d446750379cda2eda817c51f0b0526461ce8cb2906f0cd44c88b8b162620dc81788ed11d230748368c18a05f20dc4c8904f0fbe2e2c5898d7d183236848368c1c906f264482787df17162c4c41b88dd206e41bc60c90af077a411c2cc902f119e11a42078df6a08f2e2c60890b1208d42be5c58b1308ca11ac208902f18362564608506f9322413c3ef8b8b16260efc83788e7121a306c60e863912aa304281bc83711ba305482787df16a62e2c5898c130fc230641df8db7121a18e481b4837982a264482787df215e35f460c8837183a254c60d84111a7d20de82787df132235f460c8b5317162c4c4a488a1113e252c04e86fb182220dc858c9590822306a857d04f18261f8460c90a9877e3732553cab9154d2646854840b17ca26448538c19215b0e7c47d50ab899e188427b50a99322429c71283992041408e14684faa04323ec60c4c99887224da56ec05102c526468108991209e1f7c5c58b13182a32641fb840b0822103c2068be5183601dc56e8c190fc20cd42ca902318252b7619c87df16a62e2c1df8dcf181a0cd42ca846b119e21c42a4855510c2304c60b8eed15aa2b3c5648adf157e2b74690859b0b4a303c33586c90b02074c49a809d1142307264ccc152042413c3ef8b5317162c4c8548c190fc20cd46098469205e20de23283bd208e238423283bd08d240b482383f106a20c5464c8837212542a61df8e2499331e843d18c990966090403b4e0f91e2383a810c335204210345c58b13081e01dc82787df20f1375e4788dd6a14f0efc852c8e91b99) (ReplayFast.packedGroup 6 0x29e449c89350e4a06f42b38305225344a40b751738bf217ec8b681c1149605bc19e8967136945c65fc8bff17fa167c33b8b85169a296c53d8ae10bf217ec3908725127224d42ae81bb060a25b44c48a45136e27043298a69190e173c24f8586938306ec05d818f02dd1dfe42889c0879f446c3bf8bf717ca2f2c5f58bed16122d245c08be917ce19dc2cf91511abe29242e786530ca2127c24e816b02d205b48b785f913d22b9c49c8935086a0f3c2b38c7314961d4c4b1516f9b76158c8b68a4b068e259c8ae8a37130e1f8c287885115ed45b63a6875322b91dfe19d911b0efe30746098c0d1836303c2d28b5117122c445898b8b22a22924525874d0ea21d4c3a78c17225a19d4329865102d605b44b1915d0bf227a45738939126a10d42b38c72a25b248c493842510d91dfe19d911b0efe2c845b08b99187a31446118c310cee16948a88d5f1492292c2e78f070ca6194423b80e101b605ac298912d0bf245662b191538946288c5158c8b0eb2130a896c9e91ae62b9c53c8939086a44b23bfc33b2236454c2cf915917aa2f845be8b05168a19dc8a88d5f1496173c3a6877f17b2453c8b2c8e922c945ae864916994962b828acc22b0b3e446c47a91591472311c622915122cf2e5458e8b5d0676357c1c58a4b0e9a1d443a98c3f11d2458c8b2c3991db1458e19d83651f7a038c06d83f707f2259c49389870cea452a51cc59f0cee28e452d8a7b0bf217ec390872513a206ec1cd80a70aba0104115859f22c61d443a9915b149a295c51089fb0ca619447de816902da14bc89a515b8ea61d443a680411e0e036c8ad5163814e08ac2cf833b13ca279c46b8a691ad627ec32986511e0e3ef40b4852f01c20fe48b0c1e922bf25ac4df4a398cee167c19d8d5f1492292c68d85cf1e0e194c328874d0ea21d4c3a7849f01c6038406d816b22ba17e46b98a790e421c942ad81e90a1e28e44df515d8082158c8adc4c3002228c28acc22b0b3e30b4610915122af2d545c68b150676292c8a7874d073230948aac8e91db1454e88d8c3b185e2f4c60f839b0b3a08ac5c88b591632453c8a8cae12191453e19d8d5f0716292c1b28fbd0ea21d4c07180db07f2322c753914d8d12452e24f85cea1e743cc4a6887f224230645ee8c4d186e301c5f9859f0676252c4768c550e9a1f8c6c45149a2862f5a8a3c50f12ce28da8a2c74d1495450e1d488faa2832fac89fcbe90d962f9a89ecc11181e1b2c606513b8e9a1d3c89986cb227330fc4518c40a267309c4518c24a1e7446c8908c19165a310c5b68c4d186e301c6148bf30cee167c19d90f315c62b845738c8713ca292453f91331e0d3c860708f20a26f318c87e88f6a26b0fe464251338ea21d4c898c6530e4a02d40c880e1191605ac897c9bb03d144b62cf86770e421c942b08989137e07a40c781970ca617446438a68a257363c49c5129936631ca893c3a917da44963f388f6a24716942fd512191f6447e1d1839f1795446e88d911d185e1b6c610511d8d9a1b4460f511b988e30b43658c3aa2330d041c75117856a211288acc430cf630da889c7070e120072888c5730afa13fa887d0e5091e184a886c2c32039442e27384ed1191442607c9107883e0dea882c10d0bfd440e1d283a31761440646d85e3090a19c287fcc470cf630ea87ecc510fce2f8287dc1d303f543e66fb8077096e1e9a87bc3150632087287ac26d0fb943ce60390c918c543c61619097108543be84b8840a1db20143d050eb813615e44248b3f058943a63fc87d2a1cf01bc03586c314b9439602480450c25438e0ee8120a1c343245da50df999e308286ec5790a55436e2be84d69dbf1d5476f50d9988219ec61a50d3a1a6435e62f884d18a143560ec8184a1a7317c8658c50a1a3023c0458712a19f3c94866c84d0f11432e3a78788a00b00d480250c9886624e2774cc5117c23ba462c50c7812e1c4a862c03500660df2387c76f069a2392385c70f01321c2a861c09501221c4a860c5b50eda239285fc149072542f625884f8a177129c27c50b983ba048a85ac7690fa542c61a688e504220de284fc37b07020d34124505f89de058a800c20914053fb6009801506a92dde0868bba96672ccc5bb89189de717ac0d885e49cb30d3c2db88e496a7033c3528b5296ef246c1fe8beb0cf62fa25b9c2df10852dbe536867b158d2d3e00f834f169d2dae039818496cf00d4019838096c7012402387dc96bf17dc1c94b3d841a2cf25adc76110861e8c10c8b3c96af08ac6824b538cba1aa459f8076969f03c45a5c37d06f60bb41244b33966624625a3c7fd12152d0e319880912152cfe42082e510912cf6170824696672ffc33d8bfc95ef08a467c4a8991ce2a22579c7e31fd92b7e3b48e5895a725547794025962e0092565cb1315952b265998ac8958f2c7c5634ac5965e2b12561cb3715852b065958ac0957f2c2c55f4ab996062ae255acb2715692a765918a9c95032c1c5404a75961e29d2536cb1b14d9027657f809c94cf2bfc5334a6595fa2992021c031008500e657a8038943f009c50f4acd806a417a029c03100a50136050804c809f0284027404d80760132027c03b009d027657b809c803b007404e401b8036027200cc019013900965ab802495972d4c0124ac996e60092563cb5f00492b165b7802495872ddc0124ac196d6))))) (q (q (q (ReplayFast.packedGroup 6 0x16945718ae11ade29242fc85fb0ca619444e8816d22b9449e19d85a50b8a449c79789e714f227c44f4913922c617ea893c6790cfa19d411585a50e9a1d443a9912716e22ea45988c6518ae37744748ae3230627d46b78bc70bf644d61d38107226a3ef2893c74f224e08ac6ee8ae313ea249c1fb916ea30718dc8ad51418e9a236c4748a5d173e45028c0cbc316f62c0c2e65157867616942e291571e5e279c53c89f113d2291c89c85fb22c608ac2d28653079245be1cd8fbca2c723d44e8822b0676169433e8679073639b40878fbd06ca039c1fc899d130d454e0e39139008210d449a856b1312263c4cf89bf22c6194c392816922a5458e19d867d0cf23a9c1fc83671f7a02cc1d380e6a2af455c2198c64a2af1d3c219913aa2a70f240f483a71f7945062e68f24a2772cdc5d785cd18bd2ade55b888ea273029c0518728a24f317c521c85f12451dfe6238c45163e2e5c5f5833b0b9a31043a7916a8b9b44b435d86b910da35c449243cf879e10b489385cd179a30045f1877f2286301a3bfccd90efe2fe45fe859f148644de19c8a4a948733643bf8bfd17fe2fec3658bf90b3e19dc52d8a7b0bf217ec3908725067215745fc8bfd0b3e2ffc33b8f2f13ce293452385cf0ca6127c4e089b71486161a3bfc74d0e9e300c4518c048b9b1dfc89e8a370b9a45048b691530d9630a48a18bd0946f30f461186cb186117364739141067610b42e68bd1183e308466c822b0b3e19dc89d91571e5e27fc52691628b9b0cec216859d0b9a1b2c58c8b5917222f4c61c822b146d173619d842d16ba311458e8b9517aa43cc66c822b13fe44dc7978a83149a27c42e685cf093a44e251ccb93003a006400d8a6c8eff1dfc51c916ea2ff29fc2fc917da2661c8251cca39179e2f948bdd143183128e651c917998522f448a18be69473454c51c9173979644945f94a39947245b65e99143186d28e651c90ad17b928e68a18a38a2cf31548a18bd8a2a72f54621914317d51dfe3bf8c1316422f5c5b08c3d17da308c6188677067616748b38d5f1492292c2e885cf0ca2120406d853122da17e46b98a790e42156c8a9517189460044514516d8cee173c29885d101b612045b08b210ac6454a8b3c59d067619dc5cc8b611642296c53d85f90bf61c84392855d0376459c79789e7138e293452385d10b9e194406d84710a6e128c5118a33131e322c287825904420a9410451678cee1c842ae8b61164211f48998a4d1442194c328816d0a5e454e8a987590eaa451a8a9cd7b189144ce23e855d0ba2173c06d853722a51dfe216877f179e303c6068be50b4a0cec66c9133149627fc1cd838f04ba35ec60a51338e9a1d3c60a88a3182d1dfe473842d0efe2f4460f8be718423364115859f067619dc8ab89ff22c62934797874d0e9e44ca8b1c5d101c22ee431f8909120a0e643fe8cb118491dfe216859d0efe2c645ac8b9117a62fa461c822b067628de66c8a371e5e235c5418a4d13e217342e7849d0736458c12a91599fc20e3a51bc74d0e9e30cc4518c348eff1674473842d22b2459c5e58cd910fe45c43bf834114951dfe5c08b49161219dc2ce8a5b14f62a442fc85fb0e421c942ae81bb22da29345298d6b1442194c328816902da11e429789e7068e0f2c1e8896312ce31cc51b89870a1e0c84114877ea2e31d343a78bef11462fc28b6cb49161217442e780b3024e065c24e8bb301ca18fc4cd89051456322c3ef904b0985459e33b859d11ce23d419d8a3919b245b452589e71dc227fc53d8d6b0e4215748b3516d8e9a1d3c5ec88a317b5459e5a28b0516fa16742e885cf01c212745d8863f121224141cc87fd1f1e2f628acc59d085a2d746228b1d172a2f545f58cd904560cec87989ff14b617e489b89e7138e235c6b58a47196a27ec2e6865108f244e61cd838f04aa458a2e6c6751246249c42583f70f1e17341b351378e9a1d3c89c5127a236459c8ac913712722b8c5708ae7190e35bc53f917122e645bc8bc85a50bf217ec8b68bcf224e30628b6ca491a3619dc2e886510b9e1c843928197016611e429880a722d945e6614912717a145be626912717ad45b6020916f22da2f2c8bbc33b149545ce5e98c37224f449c47d517197aa310c8939082a2cf446c5ff8bf918162c345a68c0117c62ff45fd8677127245c42cf8ae31abe29246b78f151e0e194c328849d01c6036c8b95159a23645645c58c1d1626304c5888c0f181a2f9460d89390b4a0cec5718ae11ade2794524874d0ea21d4c3a78c17225a19d4329865102da45742fc5159a23645646118c2d17a2307c5f38c21127208ac2cf915715c1456e1e08908a2b316748ac8c3b185e30c458c8b5917222f4c5f4893904562b841cd914ea2b316748ad8b2116c230f45f68c510cee0cec49c8ae315c2321c6b789e51492173c78385f908fa194429880db22b1456e2ce915b17ee2f2c5f58b0916922e0449c867715c62b845738c871ade292453f85cf1e0e17e42fd86510e4a127c24e8197016645ba8adc8f522b624e46238a3917c1456e19d859d15c62b846438d6f13ca292468d85f921e619dc328856322b543ce6228bd50456459a1e7d0f3079e45d6473894a879f446c1e78bff17f2302c5868b4d170a30045f18bfd17f619dc2cf91711abe29242e78f070ca6194424e80e301b645cc4f48d7315ce) (ReplayFast.packedGroup 6 0x465e2d8861b1fea1fbc8cb51af87f2089c1b051ad816645fe30e88eb1b5937be2d685ab02d631d2129ca331d4d02ce88d82530ee637bc0598c1b187231145fa8b71166230ac6328677067645e6864916d8b3a2b8c5738c871ade45fc4f240b3816645b46318be122862fda8b6c0b322f202cc8b6918797962fcc8bec3a311f545b688d80b322da0c1c19d8773219216945718ae7190e35bc4f28a7f0bf201048c388fb07522f3c582917ca30f010460c8b2d22fb19dc8be51318ec221944208923124a33348c340b3a23602cc6238c2d183a30ec5fb86770b3a0cec40191a918be44c43aa8ee114963cbc25d8a5b14f629342fd87210e4a17442e78585024e125c27b91738c7e2f22898c33b185a30742ce8c470cee2cd462c88e9120e0f045e480e11e0e29346b98a211e5e17e42fd86510eb61d74083915c9343284c5348e7b07a502ce88d80b3181a2c545aa8c1f17ce30842cf833b0cee200c8d48c2721922b8c5708ae7190e27945248a7f0ba21d6c3ae913081671dcc88d8803235245cc5f88be517d62fa42ce867721922b8c5708ae7190e35bc5248a7f0ba2173c2fc85fb0ca2194c39280b308e214140b48127094603944d08a28a2e70cec8d4911b235a16948b98c1116ba2c745ca8c41233230fc4748907073243245718c8713ea35bc4f285fb0eb61d741e08bbd01c2041c783836319161a0c33f83f91d4d46b619d8c0f186a16748cc8c3311d2241c1cc83c1177603848648ae3190e27d48d5c5d306ca125c10f8e4aa2e70cec8d4911b0b4a45cc8cc913b17b546a63b08865124624943d08551230f06cc35f5173a23645cc4f48ae7219145ce3b9917311d21d7c2d285f90976461c3ec831904de1d7c1058e96a2e7169459290c91b7a010419d8c150cee45cc86451a79a5624d28c9c0e10cee17428b9cae315ce321c4f28a7f22f937be129911b22e637bc61c8bf518562f7c63285a52325469689d8c56a327200c864913b15c6315c6b788e91cda241431b8bc6a2774324219839b04ba46926f7d11b1bde30b461d88030b4a44ec8c98c590eaa3b0c5e490df8c6e467a6f7d11b1bde2fa486f8be6a34b3cec88c50df8b4a2e0c58585cd17e243241a08ae3233235bc5f78e6d11d2460c5d94defa2360cec6f78c2f1842169486f51a390061e8a86fcb97163e17346209199187e23a48c190c91a56437a8d0c4331961467e1e0890c9bdf446c6f78bd121922b8c79c919f067610cc1cd8cb0a33f30943f8919391d234ba6f7c33b1bde2e4c58d85cd186a43245718f391e56464c61987f111d2241c8c1839916ee46762198390a3272f4c404919304ba37228c9cb9311ea12ec7ea91929bdf0cec2d28def160e2dfc2e68bdb23322f6447491831762466e7cc90c8a3331d544408a4b22a72b8449a4defa2a61d2c6f75197973e36928c9c4b5232537be4018deea327243427e83c100a5454e2d2833b11ea17147708a4b1e5e279c52d8a7b15c227c452385fb127227448a9821f232546565938b9f0b9a314a8c9c86f096a3fca8c3c75f0fe223a43e95173a2e6461c8c8cb0b170636928c7cbaf166e36928c3d187224344845ee518d90de1e828c3d143230d462e4ed8c8b0eb60ab28c3cba7165e36928a4c7ef0fa50f3e6aa90c884a7446c38583c7079e094c6278bed18a2308c618833b0b4a452462690c915c635bc4f28b23173617346258755189223a48c191279cda2efa129c70b078e0f3c129912722e72fd48b1cc6122862f7a893d17922e6446c893916322d9460621b8435191d458e8b18c6322862f828b1c33b0b4a45aa89ac5cd1869449e3a791270abb2dfc583855ca24f1d3c8a1877f965e2e9c2e68c5a860f2f548a18c4284a7171488d8253162e30b46158bd1162a2e3c5c68b55183e2f9c610822b06761734613874f21922b8c57389f51e72279453f85ad0b5610cc1cd838f07223ef41b2825507f60fe44b38c8b130e266c33c80e7024e1c92129c5c504a630ec58c8b5916362f4c5c98be9187208ac19d85cd186a1d3c8648ae313ea3ce44f285a70b5210cc1cd838f07223ef41b28255021a0fec0738969133d094e2d288f50efe0c1c216825317ea2dc45d48b3117be319419d822b1bba2b8c4fa8d6f13ca17ec3a687510ea6458c62b867d0cf223a489a9183178d094e21685a504a62fdc6ee91872311094e21685a511ea0cec8938f2f13ce292c4e38ee1150629e44f48a4715c2010489c85fb1272274459b8baf17c208ac89d91810cea403432887250ca639ec165850908f214140dd816902da32344c3896718e6094c1045181a30223a44918c59109625ca8c0d183228339b45e45127a24e1d3c89d822b0ea61d4421685a511ea37745718ae722c627d46b78a7f0cea19f433c85f90bf644e402089d1226a1d3c8a0918323010c1e2d2830717ee2fd48c384331bba4626571834113c9461e5c18b0b0e9e17345f8518582da3212183c30717be2dfc8abcb071b49449e5838b7f0e9e15762e68bda860f0cec2d288f522ae449c1838c651bba2b8c8b189e4860f0cec2d288f5230a3cbc4f38a4b13ca3b8453c89e9148e27fc5708a13008244e439087250bf6194c32889390aba14bc0f181bb13a205a40b68479227639ec1e983f707f2119c2348ea707320c7c4c78c8b211a094c183518591ea1d3c8b189392275458e3a987510e9a)) (q (ReplayFast.packedGroup 6 0x249c49182f11b2601a48688ff105ba319c754512b8af239da868c6a7124e0fdc5c790d11cea3bc40b290199bba45441ea4d938d4e249c49182f10b66297480c8d93035e01dc6668671018a43526c9c5b30d4e157631985e885bb0bc41fb8a5d11d618747f885e5121203540d78553073201dc1b18ef1225502ce2ae80b317ee2fd48c38be517d62fa433b859f05ba2fb48a183411b25450e5f58be90d9a43226c9cae3190e27942e7874b092e200c8c642dd86820b7268bca3f0b0d0b763668b491612432433b859f15c62b845738c8713ca292453f85cf0ea21d4c3a786530ca21c8424f816d0ab6451a059c2dd060e157416e8c11185e167c5ea8c45188e0cec0598d931a2e450c61e91cb177a03848d489f113f23cbc6b5874b0ba6174424b8675148631043aa8c3f0fe246328d4c59f06760d941b1821f07ee34c462091a90ba22934797874b0eaa30fc3f88e96a3530cec1b183fb0dc21b7c33f8647172a2c745ae833b06ca0d8c11383f7191a34c46398c41086a0a9c44483db126e454650b8ae8a2872f5419d914313e227e47978d6b0e9a1d3c61f8c41148619d47498bbd0c56365a8a1c22b1b2623ac19d836501c246a45de4d9391d60e641d389090c562ef268bcc4517aa0cec6c98c3d22862ef407090c915c6321c4fa85d10cea345a8a1c8eb0c5624143f8913b187d345e1b183f71a2d43ce24b85d29b2743cc8a842dd8aba02cc16e8be11876364c8a18c629f8b08ac8a74d93983a19dc2cf8be11b2646e46284d9391d60cec1158b9323522f2216ec55d01663f146c982dca3a71a343448c8ca3a30ea48d7c33b235d473e1b285cb91a2172c3c64d93a2863f1216ec2dd183630e463086cd1b2643228e6c62b1211364e47586cd0cee167c5988b7106762b8c5708ae7190e27945248a7f1d2619443298bc702d205b40b5862b1b2636b462742dd85ba43243668f4b186d472e475862b1b5944c611082271dc9359e6b285d697270e9c190c0e11ace3a4a16ecae714fe2b845248ae3190e0cec1e38b9318322cb45b68ba5186e167c33b86cd13ca3a4c32986510e9605a40b6816b0a06364c62682dd18b644c443289251246211c0d982e3062a1afc1628551041a1e9a16ec48115c229245748e7b0eba1414284881f12c6322c7538c7307f2089c19082dc9b2712043a7875312c600444de8a3d03d21c9c297855b0a1d2e4e6c986cd1725364e6c98b93981e2e4c61891b991d6189c6d651958b42168c6454b9397262c6c4758ae3190e0cec8ca88d10e9e30d489686751d262eec8d4c62b22b5465611588eb15c62b84525862713ea2a1c48289090fbe0e643c685cb06c9364e4758ae3190e364c8ca91b90b3e19dc74991bd0c562f0c8d48bbea37b241448483c1177e1fc489d8bc0a373304c60b91a9900646a28cac8eb15c6321c313833b120a24248ca859f0cee466474983c1177e1fc45e0519598261fc489d8c149b2723ac6c983990c4e24226c9c22b11d62b8c4fa8fbd07ee46e46c99194a37323ac313874d11a22b8c4fa833b06ca34f45708909237203841e08b791682453a8dccd97182946565718a87232a1e2a7e2cbdf1f8a44828c8c75f0fde375a7e2cbd30d9a2f3c33b859f168a2c145be833b1f8a2f6c8c88a4d1442355479786530ca224e449a816d02d6120421a887f0ace44c44c98bd70ea6259a8c8c8eb237224241e09190a37318ac8c8c5d101c22ec27e2cb45160a2df419d90c915c62b844f28a111492463c3ae8e7b0ca619440b4816d02d614142848967130e264c1fc843507a515760598fc50aba31145ea8c3d17d646448e48c42a3232e5c58f861d11d624248e091910b9a31028c8c7df0732187419d8bd50456311c2d8874f12ea27fc57090c908660e44364810319e515762ae919117e944d62d689668eff10cc88c825d1b2e2fba2aed1b91f8a02cc8de855d0efe44d48e4c3a9238f1f9c47c51bf8f1a31cc29f8c8ca32b212c4925135989e2e6c59185cd18951dfe3bf86cd16362e4c89a8c388eff44ec3bf8c61237e315a3bfc77f232a46fe30e8d968abb46f42ae8bdea37b46e47e280b3237e2f5c5bf8bd3238e1f7c8e08bdd0fc22f6430d8efb1a7646dc0ee87690ed61c448de8a80a38f1b348e28bdd0c3a23ac48491c71b2e2f628e3c39911d618743a7833b0b62220449a8ae31e723cac3dd84bb0c26040c8ce51c5a23e23e28dfd1b91f8a02cc8df8c39189e1b348e287df0fce470463051c5a35a318430e8d972349470630e88eb120946fe8df8f4b0b62186c7fa91c0a3872e745b28c8ea3832e9c6d251bf8c3646b43ef87e70fca3db46248efb1a7646dc0ee87690ed61c4454e91bda222045c02951bb845625d28dccfc501662fdc8dc8f7118c525d66dd838b0f1a25d41b251b997c243f48d6c3a911f13f1605991ad1f8a1b248dc8bd518862fac1d48efb232e30fa8dccfc50d9246b405991b90d9a2f4c5f48c3707523bec8cb8c32a3733f1436491ad0166318c5f08bf707523bec62c91978fca23e28c7c75b22cf16ac525515784b6095c63a4fc59f8a463c6324fc5a35a02cc7e28bf517be46943af87ef236d3f168c891671f8a2e9c59785b1096a186c2f286b9201a35c443d89249f8b23dc3f28fc522ad459e8cb91670ebe46de77d8d3b1bae16040ee8710a36b1e943d091b385de091a8d8c86f1189) (ReplayFast.packedGroup 6 0x47ee0718366a3e7321c90089390dae24dc17f8ddd13ea0cec7de8975235e0d8c11080e123e647ec8e9c5b911d618ac6c351218daa1b5c890864323a5480e19d897506c6036c0b851d38d16034456a89f5190e0cec1fe89eb23a60ea45b68ba518e626cc900817101c60d9c2e88221234948062d180db0ba1474e34580d115aa321c4f58ad914fe2b3c6aa89f506760ff447d8fbd12ea46bc1b18b6d174a088406d91d2a3ff33044e34db38dc636ca8fec56b0bf136f63718dbd1bf947ee5aa8b8d23a547ce5bc8b4123a70b747e6c6d51f990b764c791f318e502ce05982dd23a547e63a78bf0a3ef249c492887b193947d63fc8dd6a3a7474c5fa51f39d4e12644b151d397062c2c7244f998ea61d444b143cf8da2475216ec0b305ba0f3c6224e439102310238dc805118d0f3e5cb8b1f1c910b7605982dd079e2f7c6328e43178e3a6c63080e1074e2cc45d48b7106763e641b189f113f235046aa8d6b0e36088411390c90dae1b548e98c73086a0f4c17f8936a3a7474c74991a58b42168c4b1471b81c20cec1d386431d3631847cc836313f226b44f88d551a822ea45b8843307aa0f4c6ee8939126e071417f8c2b0d921b542dc88eb18e626cc38d81330206189c308471b838a079c38d81710b462e4a7ccd1a5086647cc61586d10b3a3e646ee51f3845646e462751e9892e1e928d2c3a701c20cec1b289f91ad627c46aa8c8107f20fec5988ba916e210cc49c89370dae1b541c8838f211a041412a898f18e6264c4b38ea723a612627e2c2130589390e5ef839b17be23ec63083c11c8608ac62791cd18561b44401890711d24692721cfc51c863ef27e2c8fb18c227c46aa91cd1bbe30aa721cbdf11f6390c6304d8793fe2b841c889390206361a721c3f907f62cc45d48b710676473461586d10b3a10cc49c8ae315c23ce46b789e51f8a17ec2fc916d08fa1a24753838f04aa043c64543cf85ba0f3c059469ba3d221b472143cf879e1a6a8f8c63f1b5947be2ce8c2ca3db358c78351e39e5e2a0c3c5469b975e2cdc72443cf8d36478c1e783a9237947ae31484cf0c25478e1e788fb2379477605080a5051146f65d38b2f1c91453e0b2866c85f30be4181828288ef11dc525513b931e31cc75391d3093e175a24cc5a10932173a7e6c5610e410f3e34d839b0d3644ec8ee83cf0da23f347248f4b162d0f3e1e791bd229e293c778892712720fdc57189f51f79453e34d83cf2192212c8f4833b15c62b845738a8713ea29fc69e836501c2478c3c588d10e9e44e48a78af510da2da21e7c92507ee3ef41e789f0a3cf189c6cb51dd843e08ac8ee91bda3b63f34724513b8d3644ec8de8c78a3cb1d3c61351bd95c627d47de83f7124e249452791e515c627d47de83f7124a212c4938a4f150e0cec1b28d3d15c2392457a8afd23cd44ee63c869b045644ec36886c906762b8c57089f5142246f48ed8e49149e2e3c49385b907ee19b40b28ef107a947a63568e44a37b249449183f70846293c1b18c9d01c2462e58b91cd160544ee34d833b126a2b8c5708a8713ea34f48d7913b00f201fc8c58fbd06ca0fdc0708927124a19d4527884b23ce45b48f48e47162e2c0c475862b237947a65df8c23239b0f0447591cca3cf03848f1878b11a2453a8c5c437126a020c03f807915c627d48d78975067634f45738a7f15c2284410f822b044247748f3892707ee0d8c1ea83d301b606e439286890b923a9c8c589e4a3cf08ac52791e590de2c8c72451dd9246293c8ee51df83820e4289dc4332275477649289230846327401b8ff3164544ee321869b126a2b8c5708a1113ea25d419d8d3d22760fdc7de836307aa08ac11080db02e226d4211842523ba2cec5278b9b12ce248c8ec8865174547768ee82210456087c57189f5067634f401b8af51646259c2d089e523be1d2c3d351dd9bce3274491513b8d3624d457189f512ea0cec69e8927124a19d452786ad23be0d9407091dd0fbe478c6f38035006e2c8c725913b164d478e3f18e4916062c9c8f0c63f1b2d4776070884b15ce29fc5718a8723ba1e4424f913922c21c928efc22b23bb379c8edc86f164547662d0875b13c9475e3b782b9108547562ce85faa2c716744f2497586760fec07183628d372c1c34d42dd81660b744ba9162a38f074c23451bf803a006402351b386c606441ea51a9a11a397a8c6c7a50f42082c8d94ea98ebe2174754517f8ec221a43d351518ebe3aa63f787a292eb25d4754514784561d344b9888d237d25d62d986a714ba25d48a883a9228d45464ba86a7124645448e3886f0b661a9c52e8b9b1c9145462d986a714ba451e5d38e48a0bf08ac3c849758d4e16cc52e869b96fe392216ec0b30c860b7460d8bdf18ca16cc34d86c90da230ac30e91c119e6040c4ba8803189d25d63ef839b067608ac219839113fe25d43a691468d372f7c1cd869b189e432460d833b15c63ce48bf8c2b086644ec1c88c5711d2460c0868bc68d372f7c1cd90c917be306c115833b15c62b9c4fa8f3914fe3ef41b283fb07f21a6c21980d503c645445e38637078217ac82f890c8d372cc45d487250e5214e40318a730d35454619d81270721451e3fb8c5685bb0f1c16e8baf1b26307216ec2dd1d51434617f8db8a02f249c49190170cd93aa65898b8b1c91319e436892485bb0cec1e385b30d4e))) (q (q (ReplayFast.packedGroup 6 0x1d2c1ea87a302da1fc44b38757187d4406617833b07fa1a040688ad5159e27d46aa836316ae24e40708c3d240e446a6dcc75f1bd92c6625a8e4a8373070405984332366270c58c8b59172223ec61b81b913e227ec6aa8adb245624e20dcc9c317222d6458c91b31b720cec1fe83c71f7a46bc5ab8221186244045dd922d12722b8c5708d9d14222ccc06881b907aa0f4c2a0859b1316482c4f289e30106487a880c9c322022b3c6aa8ddd2396307a880c637138606e446d915a832f263c0cb912ea1a316c42f54db986760ff421989c316322d645c88c0f0d1603445678d411aaa0f4c49b89391b7e0bfc36b91f2938719ec36680d114de24e22aec50f147a018c59c8010860f159c2408c748383270c5f0839b060d02ee0e080bb02e10c1e18389c3183a16cc5f0833b01660ff447d8c630aba2b544fa836316ae314406a8c1d0c6629c26ccc63714e312d42f5455d983a2f842d988fb18c60ff4068855d13ee32d460e86330cea179424b92151b2e31447ac8c5893fb1d343f1878c8abb19d419d836301aa15724e1c3070c8602cc4e18bd508660e6c5ca8b1d16ba0cec1fe88fb188629c456a8acf13ea35046aa836307aa24dc49c8dbf032202d44fe81c51b7129c619d83fd01a2246c2a092050d2e06540ce83d506c627d450946978d2e25ac53849c3860e190c19d80b307fa10cc4e18bcf16fa2c142d990d10732366449c8ae315c227d46ce8a1101a2424448d83d507a619d43478165053e0b444c3899d139a474c5ee910122f70e745d851018b6618dc48485e90bca236446e88e911d6440406a80eb1cea19c4540917b06cd474e1d591d311ed486600d8a80a3a70b4490c80e706ce08048e95219801602d41b391d38f0608c26ccc3990da22f4488f8d9917b943465828b7d06760ff48d990d112722b8c57089f51b3a28447de836301a20f541e982cd040202d43478987131625ac4e689e3136e08c40b88eed01060ab2868d1b3168a2df419d83fd0dae1b548e98ad5159e27d46a08d5506c60f541e98937016a43428e9c6d117a21b24068867511f62f747c5c8eb0c3a47042f284dd1f15270e1cd89c2a2f715e410f8713043a025c1394f1780362b124e1d17b0b66190c19d83fd2366474c0dc8ad5159e27d46a08d551a7a3ef48d7836316ae0f541e98ddd126e24e411080b505fe1b5c0b889b5136e26744f080e7055a220441389e5138600249168b8d17322e743f891c0837346cc19d83fd01a2246c34792051e2e24e45718ae115ce27d45088a7f1a7a0f5489c81b89e2f034433a88f506760ff43688f1724322e34475861d1fe2361c06a8ca49e2f274478b8d3ca4331b5c1fe891b240a034434791b3067648ac4b58005007a26dc1c8817113fe28441ea51b386760ff48d951d38c860cec1fe91d315aa2b3c4fa8d411aaa34f47de91af06c60f541e98ddd126e24e411080b505fe1b5c0b889b5136e26744f080e7055a209c4f289c3001248b474d8ba4a3a7190c19d83fd01a2246c3479205243248bc8e990ad165948be49c8ae315c22b9c4fa8a1114fe34f41ea81b9991a482c52080850372161c39451d3a45623ec5b6517ba2f60e6c19d83fd23a646ce8488ad5159e27d46a091b2a3a72e24588864306760ff48e9893915c62b844fa8f391b3a28441c880d107aa0704347920aa3a72d445c48b110c860cec368922b245a30346ce91d3176d48b636a86d706760ff49158ad5159e27d46a08d5506c60f541e9893701ae4342915c6d50dae0cec1fe80d112361a3c9028c8d131631cc557922b126e2b8c57089f51422482c1ea522b86760ff444482ff07a6216c50989f516ad481619d9204a453203c4865221991a488463952278666233a912c88118a9488e30e86371771488636a8fcd0ac21a3c8b08728a43f2084156405b805600a402d8134a43b18cc6cb521b896a1ea290cc8fb1749485e25a85eca42b12d42f252139f7a46bc908c2211909483e25785e4a41b36545ab520b867646bc1b1896b016a26dc0b8430781660c1c6238be124070e6c9015209837a1c92901c68b01a22b544fa8c8706760ff447d8fbd06c62d5c631821f01c231445e491cb185a167478a89e5092e1d2c890c8090f490c1e19d80b307fa10cc8908b1d172a2f5418392030106482c1d38bbd239a30842ce86e5241224e2905c33b07fa482c49c8ae315c227d46b78d9d14220d8c5ab80d107aa03842e48c3d03822ef42fd91cb1841482e19d83fd038a1b941ea8c21142627d41b18b5701c230f4903d1cb1779480e1838bd50c86481c1cd8b95163a0cec1fe89fd240624da4fec33b07fa222444682ff188230fc1e987670fee284c50b89f515b63ef45ab891b043e27f461e520797aa190c903520995c62b844f28d9d1422034448d83d30d261a54410820705a2262c4f182aca40f2d7458e8b9507360cec1fe91f31b7e480e5718ae113ea36745088975235e03441ea8693240626c475351f386760ff44c4898f136e47cc068891b0d261a547539205a35e0b446a1cd4313e147ce19d8ad5159e27d46a0920307a9448619d83fd0d1603445678d411aaa0f541e9893712720bfc890868b01a22b3c6aa89390daa1b5c49b83fd067635041e982ff07aa2b6453f8ad513ea321c6ce864313d648048f98b7d168a262463989b702e2038c1b385d1040246928f9c39b23e5) (ReplayFast.packedGroup 6 0x75408e529b8ed21dac56052998ad2072c639529787220c041c9529581ae0cfc1b14dab8bd217ac0d98daa99ef442467b5293901a4a4602884fca51f12c490f528d80360074022528b83f2058a944c6df1bf94a1e44887d4a50b087c6825283806600dc2f752818666091a716c5911c5949fe1e28464a4fb200c3d0527b896e3e527d3c08f011a22c47d352798db6308a6f8cf2f1be149de2cb8748a4eb0ccc23452738b3e194a938c333119549be10082cd055949b61018230a4d7038409a5269935e298a933c75713c949961028282a4c71a543499180a4c32b3c5108650a4bf285c56d525d8ba6496e6b589e6a4b31d3c4f2525783f21d0a92ac59d179d494e9298c72933316cc34e85e88dcf266437352539f323cba699c8e91a6549063ae89669a6334c44328a4f124544b689686b72481494665a89c6a49f00ec01f8b61249b08ac142524b815602bc50387448e3f21e438f4e639a6230d45958e469a6334c43b08865006a00dc3d340cf819e398a924c033006e2c4c35885ee819f02ac05780cf0e91491e2d885e8a48b1d3c7975241a25a319c211900a9cc702ac05787469637398c0098b1b0d4216e4920866d03e60612921c041007a17f217bc98f12f60132144c289050a0bdc19152418d421bac3a1523f80c629128fdc6590ca205b40b4867f1909398619d83fb23f534c669884251cc148f61fb8466a47718b434e85b3242931de3108c76968f23a45a352398d2248de200891ca46b35bc64391d5024e3c1a7afcf5f123148ce12e9118a4631d6412b87bc9c6318cc40484b51c621e92917c97f130d48b62cf85cea4571d6c4b3521f8b62186c2f24207840e487a905c5450ce1481e6f280d09cff0e9c73f52059bca0d8a901c5b10b66446a8f9c0d11ebe1c828e9c59d0bf1472e31f8b4688fb11f426151b3944229e28c3c6332429450e2bb852496672ccc335508590ba1e82841c21f1d2f1fbc3af8e969d6b19f475a4f8b98b61d3c6264d399a721eea75ac1690ca52d6e0ec80d296670764338477f8346031407d4507a34230ca0e0c33b03811206432892883830fec84241b986760fec75a40b3816606e45fb8bcb17d607045f2850717d219ec240914315c62b845738f3914fe1dfa240c1c117ca2f2c1e38bf322862b846ce84811665141e0dc80b317ee07045f28b8116922c245f58bcb0c8616cc8418b5b15c62b845738f391e5636745088aa314fe1dfc34786911f160d04219919d191a3a9c4d889db230e0e841c891190212041405d825504b20f541ed8c8b18e6245c156875b110e141c4155187868210cc8ce8bb30c6e47348c38be6a33b0ffc48d82d107a5461e5d9843306820f0448488e917de09741cb81110d1e2c245c086911d4e276c4d88c8d148226f421983411692242448688e90fbe2fbc12e83971dbe02ec0f483db0e52461c0438586a30f31cc156915f9116412a897c437086a31ca3bfcd9d123a24641ff8401225e457c3bf8be708660d041d08cb28eff23ac30e890907321dfa8afcb8116122ecc8e6918317ce23a41a0843317de09741cb81110e4a1c840f4853b22bd2d6e0dc80b317ee07045f290830b662fac5ad90c91f1719d436486d11f162f9a5adc1c117ca2fac5ad8ad51e7244bc864515b90b22bda897c6c90da22f9c475861d19e62424081839922030d048ce4b5ba1922d6c63c44819096120447b50838372461a6dcc939086a10dc48e89190e423f341ff853b191d191e1d688fa8ab720143d144818fbe1f9c3f28bed1b722fba16ec7e51a0507065c08b0917d60f1c34581c117d21b342cf914315c62b845738d9d149229fc599891d0ca6194416d853508020f2c03189e5147a120440f850f0ab61c820e0cbcb05ba0e843238bf317d61a2c5c08b091766420c5718ae115ce321c6b78d9d14fe247448c83ff080247345f386d10b3a0702841cbeb0c8e10cc5d98bf31bba47345f34b5b923a24641ff840116b5191e88f82dd97d623ec5f9843305ba2b3c6ce8d551bba2f9c2dc88eb0682189c6c342dd97d62f2c47d8bf308661a2c5c08b491612247448c83ff0802191c16e893915c62b9c6438f3914fe1c94390853b1d4e0d041c89119024e09548ca85d09b332e0c00c801d00362afa16ecbeb179623ec5f986470d16247420083ff123210cc5c08b4916121b5c36a834116b624dc5718c871e720e4488c810504aa096416e4b5b97d61b445f388eb0b721b5436b884b17022d24584887f1b3231cc646885710a62fb45f888030ec22d6c4724d9990fe22344448bef17e21d9c3fb8dd68c8f2ecc345891d08020ffc48c843317022c248e68be70da216746ee8ae315ce321c6b78a7f03833c542fd87250a7e25ac4df81bb03d106e605981c103722f841cd8be10c8e307487f80d115aa35bc4fa8c3b06760ff41b18b5701aa314447d8c6322b636645e488032382328c6164d999b32236c8c14647a406311a0dcc1c10166191c1cd81b8a0fb1a2c83e41b9838202cc0dc864797aa2f4c21989c28373070419d80b307fa06e46178433210627c44fd8d411aaa2b6c1ea89390c8e0342841c43321064404608833b07fa3ef48d7836316ae087c11080d5187a44bc5678d551272456e40191c1223544be6178b95163a2d7419d83fd078e2ccc068884b0a8219d434389871fe2446c61089390b4a2b8c57089e51422)) (q (ReplayFast.packedGroup 6 0xce41ce839304a24c6c58383bf102a0a6298dc25d11322c9a98cc03300624b92987c0e125454c361aa8033006a4c3a97ad2e125ea4c3498bc44712954bd62cd80370066005c00a801311ce23bc5628b17218a167497a530d802e005400987050e124c3298ac41107d94c4e1aa8033006a3baa862c35507320e7c862531186aa0e641cd90c5a18a2c2a987c3b506f94c3653685a5162d4c0e20583eca11310dc84452fd802e005400986750d4229b42cf85d0a5ef00cc01881f90c76056a29cc5370a723c52969c6290c21439e135832906393fb646e84430dde252a5b3cafd15ea009c49983051fce4c0c39249838582210a1f1c017002a004c33a868b14ba2b2a1aacb670732005c00a801307c62b1446e88e311c200dc019803525a62cdc1aa8acb0bda260c44c88a1113e2ad404e844712964bf40e9870521ce3fb449087a71e1e2c8a7f6c469116e24924c1c8dd002e0054009894712921b240ef842d1fda11141d9809d15721c1c97b8b1686ab2d9c1cc8017002a004c1f18ac511c200dc01a835516463dec3d24355802e0054009835515020f8c562898316cd0d569698b3716ce0e6446e833700d6005c00a801307620ef419a8abf1fda0d5455c894912964bf47fe889f0d9243ec04e84690e120fdc7898b16a61736743bd8918a613234457e8af5004e1a4c34a85c70f121e3442c82231dc94c163f39300a5a7005c00a801307c62b145b38399006e00c401a930512a6255c5648b1f25a621bc59188fd0fbe1f843f3859909f62c9c5838335052e1f3c813530596ce0e649825307912247d23bdcd5f14961dec2e75305802e005400983e311f62b12981c1bd191d4bce2d28650a00b254c47b4fed88863fb25b3d005002e005400983e3158a2d9c55f92f315024c061d488fca5e7204c973c031006a4b9a802c017002a004c1f18ac511c200c401a87df200a2c8c3f392f2a5ff166428052fd91ba25244a588a1113e1bec04e52f19ae61b248ea4b67a5e22cdc00b801500260f8c5628b67006200d42108ac912a623ec47b83a30fbe4bce9738b06a5e3237497892f30e0e1c2404e92fb91424be62228948a5e7237497952f191ba4bc4979c94b128e228444f844701394bc658b92f116ce2374019803100261b2485c92f325ee2c0c0ac845312924b8645092e0a5ef005c00a801307c62b1419b88e3006e00cc08683a5072228144f48e6d23aa4bd62d28acb11f629b42f686a70d3a2b244ac8b1ea5e71b2458b8017002a004c1f18ac5066e00cc018870503a629b40ac85a5157239b408683a51f494bc61a58b0f002e005400988dd006600c42168433166e25244a588991142227c44986c9156a027459587090e0a074c0ee8755162e29b40ac85a51d862ae2977c62319a54bb63e987d9113a09ba7a9c7510ea6322a1f1c3e311ba3d4a975c9af02714b4e9698924a54b237447186f525494ba64a487090e0e111404e52e7866a0a721f1c8dd25ba0f8a96fc639120949a693481349e2716740708f131cd94b7631c8dca9e67365c59343e387c6237479943e3962e0f8c47192df163e2c4c96e8675002e005400983c115724b9c1da8354a5cf005c00a8013069625bc55f52e58c7e056a971c25d15014b8644f809ca5bb005c00a80130d921b443658b3725ba29b296fc6331fe94b7646e88e3002e01bc66c8dc51296228444f8525013a075c33952db893e4b6624e8c8487c723741f18b0b25af0ed47994f019e5e2b3a1f1cb1f11c629745898013002a005c96b8ac925b61a2c58b88dd06ae0d541f183dd25b22cdc4a58f010d920f044b78ab89e03238c52e8b13162e23740198031002e01bc009894b12921b2485c858112de2c0c0ac81f1013a1c344558f00a5b71a2c58b88dd006600c400b801500264b7455f835525b62cdc221894b12921b2485c858112de2c0c1e0815908ca07c4187809ca5bb0ed45b352db962e4b66368868b12de2c0c46e83c10c7e242296bd2d3124d4b562bc8670a5a70054009842108220d52923caff002e0054009810d072228144f48e6d23aa16945658d9314d93e7630c924690d308b47ce486790d2219c03b52d181ee0dea967c07300e221f2966c5fd1fa21efa965c80f0a011236246857109ad4b2625e84bf18e910a6213842900ed344649289230f4606cc68852c79fc2235a47fc59f23250bde17b8c5111fe125c19c88e918b223ac6168399096a30742ce83c1077e2f245f0810d01c209741c98f8d0ba54b1642e88c4a58716740708d630ba50bde47f849711d223ac6168399077e0bda774c48309ad1b3e367910485ef31643a6877306722eb45ba8be104ba08ac3f189fd15062a3467e8c8112ee3ba43de8393050a12fc8468111021a0bda47fc3c111fd4b0654887bca57f069c1f952bb8722329665289fe91ff236c4808bc9257623ac616810d067223a462c839911fe27c4640839304ba0efc5f048ff867223fc46c839906ca087c3d28c51077e08ac5f052bd87de0b8c1fa52bb81aa03842f58c1ca5730bec10282aaa1273dbc1f9831321254ade12187a2a56b2a1c4fa878b11a60d82959c53109414ac69288788a55f2e5c00d8019158d4ab63a9833d13c9320e1128c829bf31d9c6fc52ab8806216448d52a98ea60cf452552a78082323494c52a59cba1832951c3fd0d024a861b18d650ba14a7e1d98e08a53b) (q (ReplayFast.packedGroup 6 0x35ac4fd85d306ca1e1447e4b2b9626004c00b801514da167c035806f124e249435f92fd10be21bc5268b2b248a2c8a712c9270d622c6e58f8b0f92ae3a6a581c03700661a9c57fc5b30bd9297636689391437194c216816507dd1026204896b14350c1e1de809d082200c400a8035066a4b9c71282930ff610fc13a409d80da2c3c04e830714ba2c0c59b8017002a004c5628ac926262afc1cf8aff1e062c7c1a08b1b13fe3ccc012862511fa00dc01887df25fd3cce01b80350b3a23f452587df0e961e9459187e7160e0ef49734b1b802a004c00b9313157e0e7c21983410722040c97b4aff802a004c00b9313157e0e7c59b8aff1e062c7a57fc013002e005456586312491297600b801500262b145648b3708660d041d28b1b15962bfc58f92490d62186452e8b170b3616cc0868a6d07221b6c50289e91cd92c6e59b8013002a005c5648ac5074a4c4c55f8433068200dc01a80e11e660e3c58d8b2310de45443d48ab5100e4b8a799c9ff1abe0e2c1b188fb07ee255c7998b1e963700c401a825111fa1f7c3f3932695ff2cdc4ab8017002a004c9898e9b157d0c1e0098015002e02745648b0f00da2cdc9898abf16362c7c57f90c5073a491c0128307159618742d88ff4860f0e74366843306822bf457a80270cee167c7498321149a35546408a211e5e24f41c88651040642340848105060d43165818f418c7e473257fc013002a005c04e8ac926262afc57f839d07362c0c6db8b0695ff004c00a8017013a2b240368aff14da364c5899313157e2c3c7a090c501c2462a945c74d1dc13d0600a8013002e0274564806d166e2c6c58f91cd1572491c7a08024a48f2c3c21983410da2491a8e6c0330062004c1e091cd02c6057c0f88122a18b2cdc862918b8c7e2c0a862c0150026005c9898abf14da10cc1a08355218a0d8c1fb89270cea462c7498a4d19023cbc1c8874b021a00944759030a317005c00a80130b3a4142862c0150026005c219834113e232041c8810d20a3189c0124b1b802a004c00b9313157e2c3c21983410b862dbc58d90c50c4618f48288b17157229b408680e11e1a0e441fb8ca4a18b0054009801726262afc5b785c313662ae40708d3113ce3cbc6b589f106c60fdc799d2fd124d34c600a8013002e43145608d3116461d3479950c58e9e1d545918d33164d414658784330682005c00a80130c4618f458b8ab90db6491a4d9c3c113652c6e5b78017002a004c2ce859f004a29b431186eb16352dbe00b801500262b2c3179248813b2c3c036809d16de2c2c828930d165d41460368b37218a344a5b7cb37002e005400985c316de344c5624b6f8b860ff459b84330682005c00a801316de188c317863d162e2c4c55c810d01c24aea5b7cb37086648a400b801500260efc1e08ab9101e005c00a80131502170c1ab8341006e36044828b1711b204348da8391164627fc1c58b56936700cc018928a8b8700cc0188399073a0e7c5818b2f07c718f4945409d80da2cdc587843306822bf457a8017002a004c58f8955013a2afc4e183fd14da0f8c0688e6f15aa2b3c4fa8f391aaa35048458ddd1b7e0f541e982ff18e626cc2e18b2f16de0e748c54b6f86c60e440c880ba8b87431470943e3802e0054009868b07c616cc565409d80da2cdc4aa83550066005c00a8013006a4c341be8e83158901b61aa806d0066005c00a8013006a4b8499485c3159241442168443088a111c4a182c5013a2dbc585844f86fa113c1bf4b6f8026005c00a870314da1c1c58b85a50df22dbc2bc857d161e0d04364931b07fa4c7c56090eb108a1d2c42589e51ed54c7e1a08afd15ea009c4d08f3913ca0e3c3a5875504a21f74593531992b242b2988c56725d311cc28650518026005400b92e120a22b14862931e8bb30cb423445c3a5c2170c8628b2f20a24ca400992e125d242e42e190c5165e005400b9313157e0e74581931926222c1c8538399006200d4222827508b20a4a2e1d2e126524ba458b801321721b2400b801526262afc19c932d158a4cac2cd88db129210b42228447013a1c0c2e185d915723e960868fa51cd917660198031265e249c2ec815f08ae056a997c0330062114c2278158a65b0054009801726262afc19c92e9162e1b24035806f11ce25242168443088a111c04e87030df2491c581918326321afc2298926a5d323bc974532ba6524b84995842d263f4c7c4a4532b802a004c00b9313157e0ce43648355263e23944a4874b088a111c04e87070afa1c0c58b8a6d0b4a235c7708fe1071e23f412887df0f621f6c5935329a5c2005c00a801319b2251c9958ac4a63f4c7c47e530f8b3e4c3a991c8db128d4c6e1cc839f07362cbc5838dcd91ce3732904c6d324114bd608885faa5c3005c00a801325c2111c97a931b158a4c8c99486fb12964cae98f90c511f94ca65858017002a004c98d8ac5163e005c00a8013218a4c4c7098ac8880f25ac50d8406a647005c00a801325c24bd498d8ac5012e00c401a93230fbe226455a82750fca4c9e5838335052d4c967258b26a63f005c00a801311b223b498f8ab4a647005400b801326363d0c56253218e0a19aa98fc037006a1f7c3f087a516454c7637d894aa637111c00b80150026239c4a586c90e1207740e98b1726322ae47368a631fc204340188017002a004c01a930d157e) (ReplayFast.packedGroup 6 0x379a9a3c5990c5a1cfa9a2c7fb268709ac3ea5341a682119c0f68076a6830ccc232533f8e124c5a97cc8af25f14bbe47592eea67b0cd44674aa9942e2aa299dc5990e911e46017802d0f214ce65808b7913154cde484834312cd4cd60318ab110b54b562d992d51ce94cce5bd801b003a006455c528b86724a2a246c501091a13f2998c1af01f54cbe67b838f072209740868bc099ef30949198bfa81930df406490068027004c67b4429802610a2946c01325191c7e009871e90cf004c4334c678026319a2e6c0130b9934460098d109b57004c6d550178026405a8fbc01323ed1a6e009869aa37f004c8df50f9802643e2878c01321e14436009910c8127004c04950c38026430a877c01321dd2d4e0098b528123004c04840458026011204ac0130129011e0098046a1cb004c8724049802601225b1c01316c5443e009910e98ff004c63f500d802640326fbc0131bed402e009900aa03b004c80e50978026425a803c013200d39ce0098e729cb7004c72d4de78026379a6d2c0131b49391e0098e469ae3004c6b84e498026392264ec013193933560098cd499db004c6764077802601da64bc013192d21b6009886c9937004c64d532d8c5a18ec5c58b7b0d023a52995c1b3034e0fc2994c6db12694c9e31a80faa64b18d40ad531f8a8a148a98dc1a503094c4e3588922a61b0b841625309884206b449352ff835211a2973d2e7076a2b141d88a8107321084492886f1e522a7297ec1ad03f54bde0d38186a5cf299c21092e7066a0ccc49280131bce21bc84f81b1124d4b9e009842118fe11b27bcc3b11ef14a0e3b388ed0fb949261bd837f07720922896c0132259484636887209907127c24e8c8285ab1d348ed8af7037e0b52903c5990ff213ea8e6c5fd0ad217ea57bccf915ee473216ad15718e60a0c16a8c8c837f096c17c87bc8267042c2fd81bf02651e4e2fd87930265476e11491cd844632128c5c225067a0d928acc10d0265434631c8d96a18b18e49145051902224327a0d2071a093c363b388a713053b5645189489d3f22d43a24e878b4a1b2c2fc4e7982161b748ea4e578b3213e26e9c33b15e5358e37089389a63101406e836896df1b8c6fe4b6783e611aa597c5a5165d2cde4408936965f1b6c2fd4b238b22231258fc6db12712c5e2d286cb0bf52c4e3458f14960716742fe4af58cd6286e2c08840936706f40df893892130d142d18a4a8abf1cac2af85868f27078c74f45c3893a173a1c6c6750e7d0d56340891c860f167c34085d0813b187c868406f930e2734118406d8ad21eea035c8d704ba456201ac2c108920fd2019c2272421009e3ff890a802f12744b3401581c2358c74a4013802e0054009803500da2cdc04e8307165e40ec55f8339004e2b2420889270cea00cc2e18b6f1e1a0e345368ab90b3e038401b802511d6188c4848d31077e3cbc54089f106ca08ac8ed40378b3e3a5436d8e86806702740098015002e009c5648411060e2cbc493867520ce00d481d8abf00da2cdc01b8033163e286c8e68ab900d617ac2d889b3162d01ae1ce8b1f0cea212c19c835500d6005c00a806f00262c4c35f80e115ea009447585b91212241447283bf0fbe1e4c3a58a81164608ac73c836494372c7c00a8013002e414420889270cea00540098017006a40ec55f918b13671b4419c8355002e0054009839d021a2bd45658b0314da16942fd8a5b14c63f841c88a491435009e00a8013002e0c1c597802713662b2a593ca5b1ade36745248ae315fb24741fb8a5c9367243c4d9863300d600dc019806f0bd64a0c2d986c2936700dc019862f0bd6236c6e54027860e2cbc0138b2313662bf458f4b07826a3b541c94afd806e00d440486390f4a236448249b3802a004c00b8035013a0c1c597903b157e26cc55c8027164601b459b868b15ea46e40124af58da225ba4d9c3071e822cba013c0150026005c01a809d060e2cbc81d8abf0672009c54689fb16ce2a041cd822b06ca03848624027860e2cbc01390c4871b18f44d94031878218fc9144027802a004c00b8035013a0c1c597903b157e01b459b8b07164e23a472b8a810ffa00c4013884b109a2b0444887672492210a018c0370062255458f863925fd009e19c839d01c208ac1b289f1190204244fa8ad513f226b46aa8afd15ea009c6e992ab1616246412c84050d161a4c4b58c8d137e31cc0f5838d1b7d395e1df87ff25cd374e00b8015002627c44fa8c8115aa0e4c48c8103021a1a2c3408025163e29b43118dd29617481448d4b0796162c1c5b3c3bf10224b9a585c74d01c20e7419c8037006208ac12e87e312e634041b2885910ae12ec4fb89f113f227d44078cc119023cbc53f84fd0f7a0e3c984859d1cae222c4978b66860f02741aa8033006a0c1c585840b06fd4b8e44e83110fa949261608891248f09bc3ea4307813a01b459b8017002a004c1838a81260a2c8c923924915914b86443898ea5771fbc7255249873e340c01b80350fbe1f949925247802e00540098a81260a10448edd1db124949161cf88f8a0bf1f9c7fac39f1a05072621d8391039224e2712c85720be14f448c4b2b816a05ba084c43b02120e42183c30700da2cdc58dc95321590c1e19c809d00da2cdc00b801500262b2420883071572389459589270d422c6a595cb1301c22caa799c9e711ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e065718d6f23a93ac647588e49ca302b4054829d04160a6a330c29d0536082c1264303860631ca067c661171618b406746618cc218ec0674d53927234a60e385fa99e31a5448e4ba3815602a4032816302c2030c07f4a898ca22464281884b108119863308bab015a3e249bc8ba712a62ebc5448b9f0ff222648134a8996f64de45d383a51ef62dec7c4866117564de45d38953175e0e94544859d015e02b405580a9204e233c43f88931f02212c5d18e850ee6354c3a286751a52190c0868e5119e227fc52d85fd11fa12ec3f287b109f62dfc1c9879f06723ac414e4cf19abe2a8c2e7882b0aca33c2728ce6d1d86296c5c38d9d1ca23a626a9c66117563e249bc8ba712a62ebc0568a89204e02bc467884b0b3a2dec05586c91aa6251423483f7123e3e5c56a4f8996f64de47068ba69e131fc44834a77a616128a374c96d14ee1ba276ec10b0dca17ea2b6c56d23f936ce6b98d551b6532e62e08cb89d7308f41bf4e8995c62b846438d9d1c0e173a5c1cde3060d2a265c78621019d257e5bd839907560eb45c18b7f04863b723cbc5210cd519860679379174e3e4c0678a891f5e19844938eb9173619844938797019e257c744862d1715257e1fb89f10822217c5c3895f1f793a262ce80af015619843a286c91f12033a544c86f0f2d121e24388e48f2f248c330c6a11a5101a67448b9f1e1201a43308fb30f2e2e9c54480af015a02a447b87df09f61f244664f4f86fa030c8034e898f2e2e9c5448f091e9d2a160f28724891f123c26b47cb94a22762330c661171e1f2c7848b9b0f2e2e9c5428fdf015e02a427f84cf173e1f8425d84970e9648fc5488dbb1d121e2291fcf0917361e5c5d387e10e9602bc05687bb195b21fc46647cb91be1f2c5d58f0914a23f7c2f48797174e2a243ef881316fe23e41d483ad195a2e0a330cfdf0f2e2e9c3e58bab15124dcc5d7866111ed3f7e3cb8ba7151218d47068b7a950b3c245cd87cb1756294446f85ed0bca290c5424f7983060fca7aac84d0f151f2e3e58f098eca1e5c5d3875f151223ec05680a9011a09d41d1839f16fe3de45c14ead901a0a72080c15502011f2e4878ead17361e5c5d380af015a02a403387df0fc21f9c5cf8b7f0ed63c2446487cb05360a5c1d8824c9e9f3b4c5cd4f0980ce01a43b3875f10f93b6e3238b7a9d5b1e5c5d38a8911ed3a4691f85869c9f29042c34d53811a022c047868b0d022e5c3778a388f2f02bc054808f1db6354c5cd875f0ec6189c40484d709f61e5c7aa4d539db618cc72787731db602bc05480691f66189c4078d529c9f3c2476d8a4f15121d2c04780690ece1da43fb895f1d5a3d3c2928e89175e21fc727878b171e2a0c3118d55172e3a4449a4f099db618cc3ef87731db602bc05480691f663c243138d529e133d3c3e48f089aa7354c24784fa9f67122425c4e9191be3a427c1c1830ce13b6e46c8dca9d573cd449b4e99815a02ac74c4a899d562eac7c18ba7149e248c42f8a88951f0e6c5794a899d562eac7c18ba7149e248c46c8fdf175e492c45989051db63b145cf8f4b171e3ecc5cd8a89151d492e7c18ba7015e02b47d34fdf9d562eac7c18ba71f6602bc05480691fbe1da46cb8f4f0fee1f2431984b909f53f7e7c18ba7125a02bc056808d011e22c47d3c80f11993e4619d83a715e53e0e7558bab1f063e443af87611f4d3e467c18baf12ae2e5c9b58eab17561d2c046808b011e2e6c5288927124627641fb84111096217c6cc8b8712be3f7c5468f9113f62e3c7de862507562dea7efc74b015e02b4054878b0f1e1f7c3f08497119a2e7c3e492069f230cec5418a8d1e5e27ec2ce8fbd17160eac3188b7a9f073aac7ef8baa9d5702bc056806700d2243c9bd8baf1f061d9c3af887d1d553e0e9bd8baf26fa2e9c4ac8b97019e492c7c18f90a4972e3c37a924a9f070e947c153878fca41da7c1c0cf0c5a2e2c2ce88d90e963e0c4a5842d08862e1c9c2c341265b292c4ff8cb29f0718b45c5859d0e960234045808f0d921bbc7368a3914b61a046af8a4914964cb49398341170605947c1537da6f62ebc46c937d25ae2e0a9bed37d1e962e3a9c1c46b088610aa9becb9f0be24df42ce8f6717154e0605680a904a209745bf83bf10220a6a9bec33911b21d2c05680ab26fa11ac4a589490782224c5bd8ba3157a1b249bfca5b1cd94df619c8357121e02b4055806700ca10b4221842b08da292c4ff8a0ea6f7254c4aa8ba7172e4de631c80cea2d316948b48b1ea6ef416c1374d378fe634da907c5b5241d4dd624b87a09c0f125c70389188fb723643ed5373a6d617c447d80ab0152022c1cc83a516f605840b180c302454dc607b85e8a6df1e344698364a6db13fc7748500a6d7255c0678b96a6d30cd44635367884a21b276ac8ed1da92d7e46a8b5ea6cb008407e53638586211a9aec37d06f206bc9ae536186960de420ac413082a01da9afc34d0eca0df41bc87a30f4a06bc2a9935d85e201da9adc7df1ab14d664a8935791b2210a9aac8dd07de0fd40d982e300ed4d4e02984faa1bb291c5734493892643729a8c7650f4d4d3e2aa81b300ed44d62d59134a69b292432892731272159c0e180b503220c144c4899318e626dc4b38f9902de0d1c5255349a6921adc8058de72697106449251298cb219440e1819522514d2649389230836) (ReplayFast.packedGroup 6 0x2394033859b07823a4c5bd415b92aa2462032c7c5174e023c046808b1b32031c09f8b8b019e2e5c345809f00d22cec57d8d6f0ee22e3c2ce8e951e0e3c545bd80d5092e056c03288e511d2239c5cf8baf06722554368907113ca45b4481c7b315a501962e0806482b72e3c04f8b9b019e2e5c03480ab01520234045808f14722c5c081815902b60f0c4818901236a3e8c47247718f8a2e9c047808d01163664063813f1716033c5cb868b00d223ac3b88abb1d251dc63e28ba7027e2dec3158770949f1f145d3808f011a022c6cc80c7027e2e2c0678b970d1601a41fe891f15aa321c4fa8a4f0b3616747588b8e949f341410f80cf172e1a2c04f8b9b00d2293c2e747c5819e384c5cb40c7819e2e5c046808b011e031c5d389590f8a42b46cc47c5819e2e5c4ac809f173602b405488fb11ee0e641d187df1e9a2dfa07fc3fd1615031e19b813f1716033c5cb868b011a022c04780ff018e0d4c066834f170e36641fe891f15aa27d43e28b7b14cf03841ce83628f8b02ac05492e481ff027c5cd880301fe237469340ff99ae033c5cb813f17161a2c04f8b9b00d20234045808f1b321f1407f8b7b01c234343d284971ace01a466b87c5013e2e6c5bf80ff16f604fc5c5808f011a022c6cc8d0d0f4a0cdc73f83fd170e0d442548a669a1b027c79b4a4f892e448207fc13f00cb0f0403280ff015602a40458a4e99af237404f8d7d173532b61ce8f44974732b41df8066949f2e8c91a8158940f12bc2f6413f813e2e6c5038ba7027e02344058a4f015a02a41df829b1ca209d2656c09f1736202c05680a91959281e0678b97011a022c047895919ae36645038e9b16f533ce36a8dfc940f04fc1de809f1736281c09f8cf3046e299c07580ab01523432679c13f077a04fc04f8b9b015a02a47564cd7813e2e6c25a809f173604fc121806919e5281e09f809f173601a40328021095e16d466b85f1140e17942f6861f01f6090c679c80d0f49335e04f8b9b095e293c09f8069101a1e947d8863516f63eec0678b9712b23a6a656c2431d6529461fe891a949f04fc04f8b9b019e2e5c046808b011e335c69b84b5174e18d47d6895916f63a6c6cc413f819e2e5c5bf8a51027e2e9c4ac8f6d0c6a3b6a4f9c8ed11c904fe0678b9716fe29449bc8b9f1d8a2ebc4aa88e90fbe01a409f8a4f04a21f543ec887f097624d45718d6f13e618dc30e8eb716f5293e52887df16fe4de45cf8ec5175e04fc05780ad195a4dea09fca4f019e2e5c36486d1171e3fc430e903f027e33ca9bdcb7f14a24de45cf8ec5175e033c5cb8955126a2b8c79c8d6f13e618dc30e8b7b171e0e847ef910493e729443ef89f2a6f3027c5cd87e519ae2e9a528c0cf172e29445d3895916fe4dce1d188f8a6d71fbc3ea524b842a09ba7efcb5f1cd9294604f8cd71735242e3f888e9121527ce04f8b9b015e02b4046808f1f3634cc46788cd10ba22c23b8c3c11745027e7ef809f175e1dc44738a5116f627cc5288b7b0c7e1dc291ac62b02453f7e04f8baf0ee2239c5288b7b23060f047a3c63f17453c4610682489da3105c4944e858586210a3b8cba7013e2ebc7688ba7019e2e5c3b890611755353e2dc8d4e80cf02b4055806700ca4e0c23647718ee22e9a68ac3b70c6a03dc56e4a51819e2e5c68a8b9f14a22eac7c98e85174d294668a8b9f14a23c445d34a51813e2ebc3b98a511246249c7a383f7109634545cf808d0116023c2108d9906722bcc5bf8dcd877e37327e4c8931f4f110c4a44f938fc24182742c80f013e2ebc3b980af015a23344498e849e8f0234045808f08420e746cc4ef1804612e268acf47174e027c5d78ef1015e02b447e87df1a293d9e19c83929e8f027c7628bae9e4f0ce456a8f3907253bfe3fd829a9de30e841d28b7f214e2e9a75bd105171d38ae47688991c551f2e208892a813f023c046808b0f96366404f8ba7019e2e5c4ab8e9b16f623dc3e5809f174e1dcc03387df0fce2dfc1de8fdf1dfd1f2e04f8ba7019e2e5c4ab80ab01521f2c5c588fb07320e945bd80f71a1b18d40b147cb8f962eac04f8ba7019e2e5c4ab868b1a1a2b846ce88f71da624643ef8fc9173d343604f8ba7019e2e5c4ab87cb175602b40558eb70816343474184629a1b027c5d380cf172e255c034842d19c637746864eb7819e2e5c04f8ba712ae2e1c0348c791bbe343643f8b8f1da647d45cf47cb8ee61f2a67fc0ad01560234045846b1e4e11b24c8c3391321283e8c18cd301f5065e01080fa813f027c5c581971e963d9a0cbc09f243a2e2a04fc0cf172e2cec04f8cff173e283c5d589551f261a2c48c8ad5159e2b646438d5514fe3d1c5c786d11bba2b4c78387251f9a48241829235032d283e67f8b9f11d20234045808f1a1a3bc48538d9916fe1fdc483822b07320f045bd83391e8a27c47a38c81141e2e3a67fc08f011a022c67f8bab1a1a36647788fa7125a02b40558eb708d611b4208844c9d6f0e641df8b7f27020ce43f18eb71f2d33fe7d380cf172e0234045808f0d16492c1cc83b5077e0f046cc8b7f16f60ce411593810fc63d1467f8f96a497033c5cb8955015a02ac235846d085a0fdc91fcf69126d3e9e05780ad10fe3e9a8fec68b12312d1e31b8b46a0e31b442ce868b0bf241c448c4fdf9ca209327d7c24906f13e5e3a687bc9f271fdc7e44f89821a)) (q (ReplayFast.packedGroup 6 0x37de0328df6a0170194805501d80ca407284bc065212d3d460328f509ce701947394e5b80ca396a6f3c0651bcd36960328da49c8f01947234e5d80ca39726b8c0651ae139260328e48993b019464e45e180ca178266ac06519a933b60328cec80a701940294cdb80ca336a03bc06500ed325e0328c9690db01944364c9b80ca326a9eac2db080d4bde1f983ed03ae4bda9e9c5a10b4632fa9e8c7f91136133436053cf80ca1dc400c801d0036012436053cd8e9a1f843c453cb90be21129e4c0650d521a9403b4f558e9e3d529e3c2ed04994f160328429124a0bbc1bf4f1780ca007478b4feb80ca1c0c3828feaa227019488987090e0e00629e1c6c90d963f6c4a5511380ca1c24383801b22262b129e0c06504864adc3d2855326b94efe12e8c3ea77b236446d9398882b019420a401380ca004c96853bb85e20bbc1c0509f81e60ecc84f53b98d163c7a9dbc06510da210a9dac95523f94866032801d24314ece032842910de407a9d8c57b0b7219cc6a7866b034e456a84dc0c3023928660ef909a85a70e6c12e87e30e9a08ac3c68a83151a33f4640897713f63e5c3df838f072606fc141836106ca15ac0e382d30336263c50c53af91ba23843ec90b5063209ba9d6c62d0bd14eae03286af0d6601da9d4cf351f2d4e9e4238841062a0b129d2c11f03c14e8e032801b0032007453a539f90824e7c422494191b2250442053a180ca224c877884512924e7e3b7939d86260b125b7c1b106f514e65718a7d0da22b4c4aa868b21162dbc44687211fce247448c8c730a720b6c646539b80ca21bc80f8d10a733019425a92150f421e94779855505de01da013c8e9004d41461df905096b7238446f81dd16b54e5e2bb848b0a454e56011851d058d348e4008d22a72722bc4a8515b83aa456a9c8c68112314e3e0bd83f2a71b1f845f7538b899618329c4c81309fd4e0e4099110a70322045f84fb190263ec29bec335209d4dee0fc8746a6f3276c7534f2d9e5a292a595c6570ca207145955363888e11146cc5345866611b299bc065118e23141998597201635c4495411b82360242987cc871e294c360ed80d29d231a2c368859d15c62b845738c871ade367453f8f151e0e17e448c891d2422127c0cd84bf10b23a42972c8cd118e16144258f5f0e414b2e1e18adca5932b8463c52b388660d041cb52a380ca1cdc0fb909711954a762978586817f02fc0b7529b84d20a6294cc433251b292c941cae112793d8e7b18f1e9cbf0bb41f645679aaa288449c89350ca20c142b38e5ea19b1d3c866527b9b76357c3c489110b9d48d6032880f0b3218e4914873f07820efc02992cb09fe120c72a522186822f8a8fdc5470a4947ae3658720a3b716748e5cf011231470e600822b179946fe339866b034e06128aec0710d8d456e0658184a2af019400c928ca0fb41f46088681185d44ce71e86730cd6069c898c5510d8d44862ce8ee111ae12fc25e8fe11f1d443e38388a9128d43d64558948a1d70ce42ce810d01c20e7465989ff140a357c4d689e90ba219d43c94ca5994a32ca867c0650036007400c8ac8a07f135c818c4fd09fe152c25c4ff184560c827e2c49709f93eee028829c9f63014414d4f7586321dc603287709edb224c6134f4d92aa48827a3c8d122653b6e2cf8eda938725544e14eb786ae3ada756c3391d5933fe40b90ce90d3214443447db91b233fa3ebc065034601da360c7db0fad1af635e80730d813cde2cf91fa9e5b234c99b4f13805a476a641c02d19053bf602092c89db70cec9514ec5805a44c275bc92d01653ace01f91569d630cec9874ead873a3c4a74cc0a31ee9394659291c29c6721c493d4d6788f2457269bc58121d534363aa8efc99ff237c8874cf58fc6456a66bc89d26892ebe0209298975723c48f54ba791d2472a5d1c76b21e92e7e3b793629737228c9414b9788e64aca17bc8e705ed081e1688206971f0c447e24b8b841a4c325c3c0cb25392dfe3b3929a96f7125c27b4b3b89fa15c42804afb80ca006c00c801d15692aee719895e949f1334874495f80ca006400e801b16c51f160328cf48ee3006c8df40af935e295a056c411124d027e345832080cb027c05780ad00ca233a09fc3410725033e2199118818f22648c8409f813e20145cd40ab86a22392054c6cd0cf61c82047c8ed0fa501a600f80fa80cb027c5cd884b10de01945d540678c521402032c069171e01945d380cf172e256409f8b8b0b3a1a2c05780ab0152246456a8c871ade3c542e887c511ee125c06a8399074a1f7c0338b7a80cb019404f8b9b076a022c4738cfe811b3a24569406980ca027c5cd8069174e23ac045c8031a4d01a603280c7027e2e2c0678b970d16027c5cd8069015e02a44ac808b15aa321c3e2808d01aa175c24b88f70fbe14043d2862906ee257a046c399013e2e6c1be824307462dfa045c0c7027e2e2c0678b970d1601a4046808b011e056c82a8baf147223bc818406580ca1dc41cc808f011a022c6cc813f073a3d1c5bd4771811e02340458d99073e2e9a033c1591e5a13ea032c7c5174e293c5c38065011e02340458d99027e2e2c0678b970d16243c52b8c8713f62b540ad8baf17462dfc74c806706720fdc1e08e7f16f501963e28ba7011e02340458d99018e04fc5c580cf172e1a2c487806900ca2b540ad8baf11ce) (ReplayFast.packedGroup 6 0x533ca608e8f29a24fc2a67ce8f29825344a67801aa9a3077c0eb8e74a99f533ca6854d383ee01daa68c097298216cc00f84ed0bd252cca3654cf8ede5312a66c2bd0439532e224844b0035532646f892907c219c2a60c8052981531e05991c5180d531618d83131085530674784e91c7a52f4a6053eba7d6318aa61ca831aaa24e447c8c62a983006ca5fc30d0636232aa5ec1df03ae19baa59c1a303095266a508c632966319296acbeb12aa2fda747d4990b663a3c04c801f25aa06140d194bb89da17a2702c33b1c09085647687dd042a2392a5ccc170eaa30529dfd3bf17a952de2dc8fb6a96b2fec2ce8bf8a967256462354af91ee316aa4cc805101e5262a44d489182552667478099003e008c25c8073030a5262a52c7030cdd526625c807500e638f421684970fbe1fe4a52866f0ce21bb42c088df28fa3924a4f94a1295d3a3e04d83511d1e4b541f594990eca1e7440387ef292152664079498a9633c943c68cff17e208ac5ed54af91ee4faaa4cce8f25aa0f8449494990af21f7c22186ed293e5284364842d12722b8c54389290fbe125c5cf949f294252b647b94a998b631348668c60a947115446554a1a946528463054a392a6255c62252d187664b42a4cce8f25aa05ec2d9866b0a2215ec2b79487a4e201da9f5cc5b189a31546308b371bea33fa912d22518b53c76625888118913a3e407880506a2008c24b87df097238f40398075173e1fe44098e8f11be529478e86ed0cce4fac127820d08160fca9f5c6c906a20f1c04d801f085a4fac494949729314fae1a883df29213c760118e3d294a1f7c24b84b900e6152c3fc88131d1e237c5cf8f2509da10b49f5866f290e0fac43f873f2952087ca4f8f1d294624dc5718a870f1a52ae47b8c4ca9530d44a53c09b29215296381889f290d3a3e5cf86710cd60f8436486fd0dda1c0c7474f1d98c23c74622549f988e318c8308c649d1f0d441e3801f085a24a4a4c88f31d1e525aa4cc2d32932527ca51c95329432554621549f92722b8c543949d91ee526e62d8cff189952666238c6317c231445fb89592391525e1bf929f01f90b4e6278b711752315c5ef8bf506720b4aa4acc6518561b44622548ba916308aa49cc3f0da23092672c76b19c95246139821c9e4b3c9462587551891523e61486d11885523649c8df50f11522e3688c3ca9131a2c61e53eba91214449f554898cde0f844944dd991da3762a43c66b0b6612e42a584dd0b0552164788612a9071a749a3548184ba3b02a3fc01d003206c40d988fb11ba0e641cf837b157d51f603b851921dd4e3e1a5884310c2425c20a938e83ab07540658122a8f7315c3408c32a8f301cc03a842a8f2f16fc3cb4431885e10c4639547784860ec41c0547595462a42a39c25b110a1ef2a38c6f70de650f600d943ca8df152c2a887489dff0cd477f4fdf94b627fc7ef546d8b664b5473b8670a8d73c542e7859f183d51a625284fb0a861252a33c07728161852a32c2352535518e2a8940a9c6f166471b54578c5a515aa30c8a312a1517e472834d069e0122a2ec8e106f9516e30f9370a8b308fc1c0409d81ee02728c2c16923094fb63af93eca8af1d7c3f99398a8ab0ff4528925f07a9514e4508948a717186c9c554518bd63bcc07d544f86520a4a8f4d1e90ba551362698048a8973dd43ec54498ed61f7444d889d0035511e26987dca88b43ec23454439ae224aaa20c30d119550fe2818650a87b006400e8ac2a877226c44e9156a87316144665437939a261aa1ac899129950ce29093a6a863134c26a8019009150be00e801900360092a16c97b009d50ae0d880fca853014c27f54278ed61da40225425a00e03f40388248a847367482a5421847a0df2a0fc4cb0c1d50769dd88c8a8370d3c1a68ac2881325bc7a28ead0d161a34344822d081150663f08f42a82f167477054158aaa50542348465035a0f0403b82e507e20fb47eb81cd06a61a840c354158aaa0bac03b81a726560fbc184835110be0b1aa09c8451082086c16252e191124b82a08c7fb2679503e22389488c2b03cc1bd460f8c1e1852a06c6810cad502e20f841d00ed501ea03866ca81316cc73a94078cd605ec28c80769f1f3ce44f287571f1d501659f8b8ea80718cc7d054019ab62d5a164c2e305914ffe11b87a49f9722047e58edea7fb1acc84b53fb846a0de29fcc23d0f4d4fd646d93f51142227c00d931d888e4c729fbc05309f10afe15f801aa7eb236c991894903be1be4222801aa7e722bc4a453f1887e006a9f7c40f081a01da9f6c7f315754fae49493e98836106403b53e78a0a323a9f2c4192019337e3a78eed109a337a9f1c1a51bed4f861f5939ca7bf225444b8018a7bb4f743b6876f15014f764208847062a225490c53dba7b22f5c3f28c48a7b31f843f38bd8a7af313c3f38bdea6cf310c33b8c3680cb01949b3534180ca4d029a7c065269d4d560329354a6bb01949ae536180ca4d829a9c06526a54d260329348a6bf01949af512d80ca44b2214c06508511c7e032871e9cc70194731486780ca219a633c06518cd173603285cca54b01949524d1180ca34426d5c0651b55405e0329016a3ef01948fb4d9380ca364a34dc0650d3543e603290f8a1e30194878510d80ca4432877c06521dd006e032801a8033019400c401d80ca0072806c0652019))) (q (q (ReplayFast.packedGroup 6 0x31bc1f5867303be2512a81c8f10c190fa61f084a707d1536e1cf8bec90770aec42343e99c921fe441d83e1090a120c274950309da12242df94db22660fa433955259a163f92a91d10311f90fa61f488e526f654ac47954db90760f84242848309d2540c24481df29b6531463788950039536e0ef842d0fbe536ca5f801caa071124225801d0e06227c2c143e190260f828f2c1df2a053a768f28c2287c3548c25a83e12a461a9c34e952529324f242f1883b0aa210b424b87df0ff210fc220840d06663a741a58a0f05c208e41f9952d8306538274ed52d05763a74a54552da38a4faaa95cb870c1d54a61a8824aaa1f23843b7950eaa4f1bfca5b8cdb1f515496221883aa96f1bfca5b4a0f8696283aa91c3e12a43201472a43e783b6455a1eec3e707ba0bcaa8ec8f32a39547e60380d117e5465e1d19196aa3b2394387834f0121546e3518076aa33306c2ce8c2aaa2f23741a6834f21c9544e1d98378a9a3534448e8c6117ea3a6c5e354d1959e355447b893718c553260d881b306fd52b604c94c8a8ef2fec0868bb4a883502ca3b483b900a20ea905c4570e8d34de60c8c2917e643ac5e249458b02007241dd20b07c220ec32e94fb03be34dc9e484e903be11344a292709a6f154472a8fb3004634dc00e483ba882482c1f084e929a2129ca56883a9d3b0ae400d876f1d3920ee353869d0b661f7c40787f9102652644799513112e11340eb86731076531c72c870f0121543e0698090a95b0f8490584e90aa2224c6379513097148ce79c88f9180e2f749198c54a88313742dc944111de1bfc276860ca883482c1f0944103be1974a7d844ca88316e490584dd09da183430788d903b65314226520b87c2482c34e93c92882543c0ef94ad0e2615cca80550da8160deaa56d50f0dfa077c1f084dd241616cc2ee94ad11d6184ca869156aa2b13a4a89d271279152b6a8786c928820f8490586a70d3a10b424b87df2959543e90594410b66543ca81844caa235264a63550f87c2482ca86c4e927920c6c93854c981361132a20c3e124161a9c34e87df299213a44078703128a077ca20950ba19e3faca6bc01d20c24abaa64d20b0b660f849e484e929ae5324a83c89f24e15326a818e7700325322a81c09903ae39dc339520b87c238f42748e55004216fc747920b0ce6077c64e94bf003a54062c09270a9d32a2c6b594df91ee306478a8c28a4170f8472a84e91c7a10b43ef920b29d2077ca5f94df003953e61a092b0a9d30f84a68ce550b7e38f401094c99d1e19ca905c0211d1e16fc33981df128a1c0ca20801c9d1f069c0eb818496d722ec17943e1900a0f82507c41506fd0f865b594c90b66283c494841908360f849058076941f283ca6494d116d6541ca8594e91d1e1f7c25394f8941f5324a688b6b2a0e542ca748a0f1d1e251438186ef18de248ca819501219d542e21f8b6aaa0f5324a688b6b141e3a3c3cb8cb91cea024c04a83e11252433c4078f17268e5402a64cb6b141e3a3c71e94bd1f065414a839509128a160400e950b2992211c1ef8928aa171f7ca7cc80f29f15426420884511be0fac3385507863631bc04955058cd619bc46f83eb108d2dae4028b6a9f0f17047c3801896d7248ca6b8e8f141e2daca68844d29ae3a3c5078b6b29a216cc63e90cf1d1e283c5b594d129ae16cc63e801d003253fc37795012a07203c5625501803a4abc3ef9060a9ff16cc33694b3297553f61d28bbe96d738f4a5e94fb16d652943358d370b023ecc03a939e96d738f45b5801d0ce212e446f8075274d53ee18d9117273d53e656294f7a98623daa79ccb929e219aaa74c0190af23e0e2e08f829aeb502c1a78d74a9cb317462b8fe517bd515619d9454a9875264376943d003a0064a7290ce941f20145074cf799ee2f42a46d40b06fd39f66038bf306760f5202dc05b1601382ea5a8bfb1cda2ed2507ce8f085a125c3ef8e7d0b665344a61946d03060f840bd892929e219ac364843f08865234a7494f30dda18bca1e801d219e17a45078ac1153a23a467f8afb1506220470554f38e26430c2c085730956521aa74c6c9092e53cc376943d003a53a2a79c6c929e5523636486eb0dfa50f400e90cf158e2b0454e8955291953d6440893ca9e7125ca5654f19cee121404a51c3a3862f8a9c0d38117dd53be62e8bf51856315c5e38881132253b679d893ca9d70e7c5fb54e9a19e2a7478b8ac112a652363a7884d291952b6a4c949f12722b8c54394aca937254ca4d54e798ba220462b54c39cfa51b40eb94b30b6652ea73ec9231cf952a612582f29cfb3a3c73e94c3101e110c71e94bd085a125c3ef94e30d92536ca1e8019219e3c5c4a994a910260e8c90c54e39c7a32e433594e30b7e2b2456194e592a62b12a71ce3d0fbe32e433585bf29c323dc56254c3887e39f2a54d4c311f252a273ece8f29ae248c71e94bd09ba1f7c73e844ca9bf203ca6d4e7d9c7a537424b8b6b1cf95376381866b294b16fc2e080949cfb5294338866f003a00643e290cf11be166c46d89450dde2b2c9578ac1153a1f743458e7d19fd2dae00e801916d612e2a6dc6c90dda527ca50893915c2367447b8c19189a316c63093b91885536698d8928a9670314a5954d7861a0c6c27488caa9ab16fc2e08092a99f115c3a450d3a1a63192a60ca870f114fc611c82f29d1f) (ReplayFast.packedGroup 6 0x13a42e088e311b61f7ca99894b20c2199c6689324ab3f2a8c416559185860fd2a78c01307c20d2ca7895910aa2178c9e48415209b41345075591901e13b4ac8559d8696102c968559b896e283aac8c0131da253c42d983e10fbe17a407c80f12b220d2c258841500ee0fb47b782b7056606045628ac9012a535aac8d4f100263b441f095218b6617a407880f926e20d2c3ef84e90962204cac8841500ee0fb47b782bb05660adc0c08ac529e62ae454094c3075a23e2a78d52129e156663458c16ab2f33fc6388eeca1ef006ca6690f70616232aacad4ab0f1a23dca748c1918c21a2c6215061958a2b248308ac6a9e3201425c807500e6004c1f094f11f06204ca4b834b04920834981559383021bc433754cda99a006aa4bc34b0816525aac8c6ef0e7d51f6449947ca9e30d2c2a28e3d082a1e741f68f6f141e060c3eb82bb056e53c2863c09b218d563e2d990d30bd156362d990d328da39dc04c94b2ab1718f46694013901e004aac4c46508d20f040fd5587aa2a3052aa9d55318555456a8a8c56ab0b0dfc1bc83bb01f9560e6ba948d069a2b12ac0c10d220155fe7f2957d9e6a31e28ffcc0718b62f7462a8c1918520d047f287550b3a47faabdc6ed0e7d55de3379577030955e662e8c2718822c4c60b55778b8219aaabac37d08b60dfa065c0cb0089523e6048bff0d162fe29efd48f18c547be8f78c1c85bb225c9ef801b15f650f48679219158a0e8c16e55738e6e11a257ac51f15e955c619282f29437147c50d556f97fe1b445fd556d8a3e1bb4335556b838605c2ab4cc251cda2f02ab3cc271cda2f0aab2cc1118422fac6d38bbcaac70f641ea82fd055955865fd955301a1557e5f38be516262faa990c70501320f844a588db264219b42a28e77112653e2aaec2b500ed556e449894caab334f4584508f834a423aaabc959219d55561a08ee0a5ff06bc97f555398421a2c606555188ca11a41de8fd6aa9b39dc27787031299004e4028012aa7b3ce4509553192be2e8c5b1551d985a30747918bc88187030c02255158d1630faa88c3b106f9543e4208315108d51868648c02a46730ac60d8bf51b4e2f1a15ac8ab056a210a910c8ed28c1401e4a884ef0cd539c611f837889df15ec73b40139c92004c1f087df09de237c47185b30b72170472a84b91c7a01d43fc88131082211c9d388931176225410682bf1ce21bc4a9e4e71a9325444a4f8e7108d607c48034e71873239c46038c012012300a738c8f7165a2db45d28c4d18aa30a460c948f1ce20d04aa84e39a4662b8a277c01307c21f7c71c84ef0aa213b472a85e3279254c426e881306661fe4a88940b244211a472081d3039a543c307951ca4431544a058e5527920ccca9883e108d211941d992fc89df38e400987df24422ccc28c8e3d102613b427788bb107a552ca8895150bd1552e0f9933aaa2b03e4078940b00ee4fc404844ef8026488459984ed0a32204c71e8e390fbe53e473a85e90de2544407c80f109dd534ea4c80b2a443204c910537387fa0f62910ce3900261f7c910889727be225400d943d219e2a04562895326e5488600984e909ba13b471c9515096253fc2f490d30a3e54bc910884311b2551c389933b24e2534aaa3c61301864392910c5e921a6147ca97922105be232aa97c76f057e210aa8ac4b91c7a01d442088450ede52dc16254f982ea05fc277c4ef00ed488603b82c501de024a869c66b2a5e19c271cc013112638e4a8a8e549c73004c44983e118fa13a44a6894924e2232c38288d9065a210c00d82c489df475c04841d586724882009c4970fbe0754009859b0b6616e42e08e55097213a471e84ed09de1fe44098e491c7142e63688fca9c733c940399553217238e46038c4d18b6318442694f89c73434caa3954d21a6551caa588f9073238e2aa9c66f030a07343a09547293d004e7248012aaa310cc890552f83b252ca009c1d5092e1f7ca9780132a621bac27684e90ff2204c8699551189a316c5ee8c6118aa549467f5551a1a623dcaa6c74903f25532869cf2518a2302c6318c2d18ca434c86b8c5917c20d04541825d07464ac4aa7ccfd19022d7c3df554d92a62f7ca63cec9178d37d679a893c969f301c6268c5b18c221348648df52195004ea9781d5092e1f7ca4c84ed09de1fe4409954d2a9e12c4a4f93eb298e23e407b839900262d3c0af834d0089553e24b954d2932395425c8e3d293e01cc33893eb21aa456c47c80c50732057aaa6d4992a82552e9f5910311f155262198c08aa5f07543fc952f2a6254f2a97c4970fbe5264899952f0cea5514aa3d49911ee4faaaa2cc5118be31948698c711e3d550ea918c60a19b254c62690cd18b55506631953f9d162f22a9ec4ed09d21cfa9f5cc0708664faa0eac3e10fbe075446d85b312963954377892328a64c92a9dc22b17e907560ea89232a731a9c72a41d589da13a4a9983e10fbe0754a9ad3252a172284a5bc32d11954c9638187052a15075627684dd296e204c27791331296253425888dd1142227c45d952f1cee1aa42f1867303aa54d4a9b81cd08d64c941e2553780320612a9ad40b25a23f5c23455338dde1cfca98c69d1ca954be33594ff013239daa94ca87295f33fca574945876a0dea1eec3e907b90f8640783e087d30d2ca9443e187d212a41f043eb891212142df8847298a)) (q (ReplayFast.packedGroup 6 0x13b4274867507c2125c3ef881327de4dec19984650732537ca4e952318aa2f746308c5b1fca342ca4d549daa5253a4a4e54ab8436154400988051c7a12e42df83e5226613b427484dd0c1e16fc339937b170d49d64758616a35b1a8c39d90cda4ea01da331c8e30cc64af2803c73d08d12bd612e8bce8027203c00943e9941e0d2c1708af48027129c00942d3913e2532009c3e907c20f944a5821b0aa212d4353869d2792125c3ef801329e2204c1e3935509d20b4c0c181812a16541ca6b8f16969f0124022860e87d3129c25a821b0d3a1a9ca4c93c90d5215441f084970fbe004ca78881327de0fa41f783ed03060adca7043e9878e0fa41a88353200e0254169809129ae2b1250dd3ef0576410c125865b86664fbc17943e5901e392410d85510cb6433436381b3035a286c1f2865f0d9219d41f084970fbe46b437f8701293253ccaa287f910262d3c33a83c71ede0b4c8e28c5b18aa31344408f62a35b086c32d90cd14360f9433a94ab0e061c148d654ab892e1f7ca4c9529095252aca7487f9295d4336377821b0aa21a8c03b87310e5e0f94a6c86f1143619d41f084970fbe0c9c465887f29e6204ca999535299a11aca058399219a537aa9ac6ef0de21b24a949545126a2b846ce891d07ee5332a99c21b0aa20f94a6c872f0d4601dc19388cb062a197c1f0952da7de0fc2a79c4a907c9527e6388f5494370f942448023043619742a884970fbe31bc6448a1b2a1e21fca6c94f3003a196ca4f93a700e20b8c49286c6a9bf23f4631549f8e0a1b2433a82bb193a5264a4f893515c6321ca6f552991ee318232dc4a707cb086c1f0801307ca54e464e841923ed0f962a883e5100a12e21f2c5510cbe4d54276865b27921a74a8092bd06a61f7c1f2550186a20adc1fa43e581264c941f254f38dfa1c0400e54d98dda1bc400e540186962392990d59918814c6e1a5840b076a0c261f6830908c9401e9f7900700ed0b7e7eb84668437203c10d84850b7e0b7c33550cd91fa301c6308c4d17ba2fcca0090cc85bf086c24285bf00420b7c98d86711666536298dd4f305be086c24285bf00420f843388b3321aa4c6c99081a1299a52629f9c8ed27e553de7608bb6a9e753cc38184e9043616fc2428b332a160072a79c3e104360b7c2428489157e12a42df8671004243540d08b332636125c5a7c6c9299a119c3ef8b4ea99b1bb4234832d00392d3e1cc949f11f22d3aa61cbe504562f3a990c703235b0074274950aa1ef04347b34af5882a0fb216fc21b090a16fc3388b3302f60f8487b834b094a01dc20a83ed05660b7c57a801ca1ef086c24285bf0ce22ccc254817b09d21294409807727de008c1259501003a401e159957095eb15cc2c088ca957f16fc5998af52a1e007241ec32921ed1e564aa8c41277e3b7c61f466991ce3ff2333cc271d5a2f0a1f2d0e52185086e40787950436199c00983e10cd2401c1f080130cce086c3ca866926b220f47c186711666024c1f288451246224ca61483d8a8a4fba334d043125619a465c9407158a2b2415d895326422b0a334d0430cd23e0c5998ac51592024c4ac94c30dde2b1a334d0430cd20fbc1f88353058220f40488ca729851e5640991ad07c2004c10d879526b2199ca7887df157d4d665cf866916d52afe9ac8fbf1f062b149228abe9f7f23843348fbea6b34d642a293590cd253341fa82bb081e01da8d6c21b00260f8482188132359410e1a89042a35b004c1f087df235a2384a9683eea35b201426e84ed0f2a086c333801329e20f843ef91ad112621043348ca6a35b46b42a286691c7a0fbc1f885e911ba0d4c15d9547218601dc9eec1f7267546b67c18b3327ba2b148d68abea99b0d4c8e28ac4a6b319c41f2884696d70d44ac8479590261e5410d80130cce501c15d83e1081a0fb46ff83e916d54c8644993588f2b004c10d8667280e0aec3ca88430f3a2dac10d80130cce401e20694068437248c009821b0ff2401c40283c729e2204ca4c84970fbe13b499d81f905a65504a4d89531506316c5ee8c5519fa3f9287bc2670639086e10d87cb0025086e409880529e2004c33390f7225619c40bd8b330ff24c841a88f2507c2125c3ef94f307da416c59e82b70436533403b86fd0dda12c4aca94ab29c654a447b8ad518b6310c9dc8c18a9e70f1c24b83f705a653dcacb94aaa1ef004c99083510cce0f84abc82b7081a0fb2803c813264220143fc87df09da13a480389232a6654d2803c01306a2199c1f090072af2236415b8e5f21ed529e62d8c612b2e3132990c667002653c43ef94f322563e0c5998ac5157e024c1cf932111f21f2ca6153218026199ca79912b1f06024c3ef86ef12464c9287bc0130cce0d4499094a70e0613a487b54a786a219acabc8e77056e529aabcc66b0cda1514aafc17b00ed54ee0c083f4a9ef316c9228bf0a96315f42c087dca0c30d443b594cd1feb09b400d4cd1856e0872333c80f00261f2c2d988051c7a170400994f107c21f7c3338cd1173e2b1455f8ac91fea2b0a668c3e1002620143fc86670b6612e403a94f11026093c2dc84ed1c7a13a42cd84970fbe3344830949929614186ac99060a9633c94a55959529c652c45418a8b1e5e35acabc955f06b2565aa71d53b17bd418647188df2af643da668c5b30b821f7c5628093012253dca71466789da) (q (ReplayFast.packedGroup 6 0x579c9f78935127221fc21688cb2bde4d64af4832d29b255c278bc5990dd61884ae6902f0e8e225c0f995409437086c3648a1b01664f7c60385b92c0640bca5b8a3f158a3aae5cf90430a324fba51fc3532b21286e3648bf318c21f7c2cc95e72bde57ac43f8895112e286caa08c0703e60ff421995791c6e19d4a684a1ba96e286a16ec97918c2201410d8c4d18aa1d345ee8ba516da2cb43ef82dd18d254a45e28c43147e301c7558f17185243245718ae115ce2a1c7958d9d14fe33d412d923923ae577c767c063191a291476751d7911612fc3dd4ecf98e6161c7674f17abfe502c2d9861b2c06487c2f593c901e20ccc9f88ac49d5754a42d986c927be186cb01921f2a2e17ac9e480f1169e1dbc15c823923ae087444b8272947f57fc1a584152be652dc28f88952bf6542216ec97918c2201410d8c4d18aa1d345ee87df18323c5cabe8c0705ba1d3451f888b1bfa3a365718f2b1de928fe62183d70e9a58143458ba5165a28fc5708ae71b3a29fc91c8063148a3a3251fc74d188658143458ba516da2cb449a8939111a57e456a8ad9150e29fc51f4e8d9886161c39042dd92f231544028c4d17ba318460c874d1e2e310c1eb821b2afa301c3ef96050d162e945b68b2d0d924f7c36886d50dae16e4b01902f08660ab403985190ce6456c75595bf11b2210416e887f117639bc0e68e8c9d5753ec0eb9540855b1d34156888d1d56096a156cc73132628bc15643d799ea2164a8242ad93ba205c646818d247210043638ad5159e19b47958d4102ca577415683d6aafb0d2c205957d27c257cc63d83ed0a32581c0c082c10eda54d400e53e1988630646308ba5165a10b4a5b89390a3e22547488b9f2a122114614915d27c23242abec6c927be16e4b01902f296e57cc63d85192c0d52de21f84412a8140be44a858f099640ba78bc5991e2e301cabe86f10dda550444b94b6aafb1664af387df2bde21fcabe8ef49e2f1664af384152be63c5c37886ed2a825664160876f0eda3de45625607973e060c562560590ae576ca82cc7123f93c5e20a95f30696581465c87972a0a2b1428f876f0586260c1f981811e2d5816a8d82bb19123de41f98ac50cca2e7a9f8c2b927e1580e3b685212b2953860bd94e0a8134f242d9959701f252ea1eec935127221fc21695ff27de57a41ee8a1b208623841a9921f2812210429090c2ac03086ca9455ff90c214642ca84b10d4a155a1eed3ef279257ec50d833307b957ee9e482bb2bf62112afec019243157ee33283f2947f1c9439089b3131e28fc2c3849f0a761e223d9c7b30bf157e691c9180a46f1a5491b55f7a12e521aafac897065a10fc9518468abe710541a595e987de0fb40bd95e8abcf218410d95e684b7096c4468f96abe315043c455ef8b3257acaf6c86324e157ae03b81f72af557a615d8076abcf218428c95e58d3e155aaf1c041007e1efaaf0c63b26f533c62028cf0abbf1a3c42b8918aa5316cc31695289e931f7c24b8f49002554862d9862d0d3a179425395209e230b8478855dd801e095c26087beabb7127c42b8788abb315949744253926a2b845518d9d15c62a1c7b18f5519fe3bb4670853d05ae067c2b1825325d1575e2b485f308f61302aeac1f91c6d574e2cc86210e7d574695c8832ab9f28a425055cd8b32188437592712a361cfa8a3c88b228d572e1158f54ab272a8c6ce8f1f2b263382ae4c33f1df9571e26380488903571c1228c9d0901571e17688650ec208f42148519274d124604c86f1092157165538ae4ab8721bc3508922a29f453c7024c698c6a31a2ae0c7570f7531a62d98c68ab7f185c2718610ab7b069c33955bb873e2f92acbc5b301f2565aadcc1eb027156de1fe833b07a556d61d483ad176553365ef8c0918ae5334aa48a97074609747f09118ab671b9449e4e27980e2f7462d8c5506823f9412e8433152e3f841c7839707320e840818bc503f2389c0b0862523fd56c61d18bcc8f371e6c00955af90a6484aad6c3fd1cdd53869f794e1107214841f98f7906a22ad2a70cf830ce2238c2df83f305865382ad5d4070cde238c41c83f2ab53103417283ecab4f4f2473a55a591420cb418e55a38e06332aad0c89f1195162e2c588ca9ef30d4c7bc5599a98a077caa04dd19ba224daacbd3c90bd956562638494ab2719d4281866aab23060c65c92bd07de19cc9e4951b0366151c363557baa3655e63a284f10e85526e59e949b048d519e1d99466aae30d4c562554180323c5a4c1c8971305546e34f951aaa7318949bd4e5f9cbe091aa9ac51f112a2102a99c43f0bb154a634e85e4aa0f100c48e54f3a57a4f22a78c51b0039457603a915ca9d31d8c3b2809320b1537e7b783f306260b1aa66c95329c952be5c38616a95721546474ab5956a2b148cb8a80a9370bb41f84f5998aa343462d4e3d876a2d2a685c5bf003a0604339421b8ff2004e10d8551002613a66b8892487cb0b8c49243e1a6963272169cc5517ba31347ac8bf28027203c00988050436154425c85bf004213b42748e3d07ca44cc33986a329360f8410d85510026201425c85bf07ca342c71e867303020b4c00e949d91422532685c21b0aa2004c40284b90b7e0f9489986a31c7a19cc01084ed09d2342ca4dc185039a1d1a685d4ab0436154400988051f6638f425c85bf07ca44cc35180771076) (ReplayFast.packedGroup 6 0x2f141ee8c5b109a1cd43318c068e6b31545e28bdd0fbe4faca90927e87bb0cb444b92a280d7071ca4c948300274fdc63081c7293220146268c550fbe01ac62d884d11020f7437586ed0de255044098599065a47fc60c86eb1852167437686c918aa1d343ef94b708d207dc7e984bb0e6a125c00992b10aa60cdcad4807687bb20149fb8c4d00d6071ca4c87df10260f7457b91fe9c4f22ec19683332a8201dc288858295ef301c5ee859918c2316c4268c550c424dec0298bc50cc7389c57b43dd90262f742cc8c5518b62204630884d18321d345d28b2d0fbe198cabc873f03f218845e28c2927d616741ee8bf312e62a0c67e8d731e5e3d6412d92311dba57221eec881109a1d341a583ed053e20b41ee8aa48cc7204c5ee8c6118b6213460c8c550fbe19d4351869f2a360ccc7a88c29299a07e45e293eb0cc628fc07e904d17e63a54a84cd6912e541361a5904ca7d710b41d093eaa99b11b42348e37073210b45e293eb9fca09740868a971fc20e527a8d51b0d46204c5ee859918b631543ef86210e8e4dec0f98f5117e64e16a9289729ea3204c029834b1ea20b94ad482ef1ef2115c9f54f51843649c427c84cb19b6550415983ec80d74fdc60c81c7293220146268c550e9a50cc7a886eb0dda1bc461495410b3a0cb444b92a3102611b4234957117ba0e642168c07068201aa7a8c1c729324fdc60c8805189a31543a694332bde22cc45d8895112e3c5caa08c2903e6167423684691c6e0e6421694b7178a4e146034e738d4e39cc52189231bce3d440d2946d15fd531e3bf8afea7ef3924a6347358e6a07e49fb54c7a98e071c4a987df29321bb437890cf065a54244098bdf2afa550ca66840b26022fd2abec953087e5332aa1c7df1d4b3a942325509838e531ca4c86ed12a61bc4867832d2a12225c95189530fbe204c99d863b2a85531e72494c6aa133924a8452af803a4abaa84d5090cba071c4a987df29321a8c37686f10d3e546c3988333219e204cab894cd222f425c44b9116aae34fbc21f8468a39f36ec1c591cf149554be00f80fcaa13071c4ab87df1026531c64e86a1115a2f549808beaa98f204c0e389530fbe2f7ca4c95090c76531aa84c59910262f7c3ef937b298d54165ff833b17d553ee05380a30e555386112956286bb0d742e954d1866a0ec4a058464a867165caf341c79026071aa04c86918e24aaa9f8cf97060224da772c5d70b9e038c772425390c6094a9f5c0fd07014f86209823f06960de29accbf107fa3012986c85907fe246a96cc91914a2523a8fed2ab1d4d38e63b795351c72006a8c0c0230eda50ca71cc8972a5d38961de8b6f83f211b250dc519173d1c9e565868b158d179e1a99591261a006216ecb6f00ed0b4e43f8ce2855b05ec339425388260cc415d823f05e5071e724897917ba20146268c550fbe190c63082dd038e094c16985e7092e4faa0e3c97905ba301c6308805038e22cc45f884b17ba313462a8ba5165a1f7c431909710c206341568e25188602cc50d81e30e4e502460c47278e9a47f4345960507ae2b3c56c8c8d1aaa29fc52087271bfa161a712cc0717ba3154a8d81f7267618ec5e28a1b15ef2fcc1fe8f909437301c20f846d08d20e642168e3921910ab60c68c0717ba1b24156940914350ab63648c0718c21d345d28b6d165a1f7c60c8af718864f7c36886d50dae58141eb85b923020ab257bc6c92bdd0b764bc8c61100a2f7462687df15ee0b4c2d982dc95ef25e40e387df10c6425c4308af72792538257bc80518aa31345ee8c6115ee0634425874d174a2db459687df1832389462191fd0d1658141eb8ad5159e2b646468f2b1aaa29fc520825b1bfa4fc279ac1bd0e4d38963ef951b29c12bde0bd818d10961d345d28b6d165a1f7c36495a718322bdc62186d50dae47f4b0283d715aa3234795825b18e52bde0bd951b2af606acad541c79c92086c4bc8bdd100a313462a87df0c8631840e382530bce0b4a50dd48329a5179e3648c5b0fbe520c9ef921f0cea3c7c56a83dd9e563f9216ec64304a61b2462a8c5b1102564c5488fe484a7315462d8881174a2cb412989351e6a3d62169cc19100a31346308bdd0fbe2cb45b68ba518aa316c426874d1fca2a446dd8d9d121233fcaed8f1f093a1a5457b41c792f23184402821b17ba313416e8bf30456071c2d98a1b05a6301ca6983fd067618b434e93590bce2b8c06a89f506cd0b4e402897905ba2f746268bf3038e286c2e28c61043631543a68ba5165a1f7cb008c4307ba2b8c5708a871b3a0b4c67a90911c4a018c51484a108ea4ab619c89e4a05f5504648c181257a569a50dd5ff04361b24a4180b327be301c81793ef296e410c64841c792f20b745f98c61100a086c6268c550e9a2f745d28b6d165a1f7c60c8a1b25b2310c059868b2c0a0f5c60393e129a2321c6b78f2b04b63aac6488c290b3a3a441e785f924024ab449c81c71df932462dc9603158a16e40c183532b2232441fa870105820062886c76f06a24432a68ca7d15aa2b8c8488dfd126a018c646888d148a4fc66398587136726cc39352d985ba20144bc8c55143630646308c4d0e9a2f743ef8f17185216749ac8ae3150e33d4aed92d8a6b324e49ac8433180d4b665f98c4d18aa1d345d28b6d165a2b8c5708a87255a27946ce82d3067e33c496c53598b32))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec205959d288906ee4bc80131aea3fac1968c55189a318436486ff0dde0bd415a803518b6190c3ef8ba50e9a11247fe88dd146602f4a7994bb11b606ecad4887d0aa6152457f85e51f0603ec0a7815508d506ee00982b51aea25e47f584491ffa237462a8c4d18c21b2437f86ef05ea00d462d86430fbe2e943a68a33017a53cc46d821b09e102f653d8a5b109a310c614874d174a2cb43ef8c190b3a1a2c9dc91d50bf21c948e58ad5017a06ec54388131dfa3d541118bdc806b3efc84b817b00693efe16088a10892260c7df88449aeb25e463082b5189a315400984431ae928ce6dd8d9d154628ca7a4c51f2bf256f463e42b59c920ad21f2c85f07c9389e18993cb0cba290a227c89310be0f944a342b592f2301c62a8c4d0e9a004c3ef8c61262230a415a8c190b3a113c6ba86c91fd60bd41a086ef183216745258a5b13ca29f45b68c430d163b847f384bf0e4a475473681bb1d3135d64a588db1c4d113e6038c61088e1114aa08feb0682227cad189e51e5e4c8c46c88dd15aa2a0c6ba85912b5657e462d884d1e3e3d545288675043e2fcc33694b3089d35d663089e515aa3064621868b2772472c62d884b2bdd0ad64bc801318c2313462a85b31aea389c3778979180e004c62a8c4d18c24c4461485b31aea389c7f588a10682252446e832d0d921d343ef82b518b621347a489ff1522204c5ee825d151e1efc5f993a107ee119496883991fbe2f129d0cc5504ba316c6308c4d0e9a529c776849715aa31a44f28bc507422d7a7a4c979189a21340098feb18aa1d346dd8d9d1e923bb448c83f70cea577215ac0131142252446c832d16a652ec84b82b52741389e3a6894d2bd6224caf38a909aeb204c4bc8c61189a004c22384452a823faca7f95a311b257e462d884d180e31543a687df17ba09745478bf319aa12ec26e87bf2b9a2a4266ad5410b1e004cad188d92bf2237444f8feb0b06389ca788511119621f466a82ef292235d404a4a8f86820ff454755f9a12e54d2af3d5e718b557de0eb9520abdf38e428f94a5273e457433555eb8fbe253443f87bd04ba204c5ee503391de40caaf3d59310fe2532aeec013088a0cb4a5d846508d243ec0a68afeab9b367478f86750b66564c43f95792a41520e3779482ab930ea45ab55bf8036007454e534b815a327443b934aa6231bfcadf4a339e3e33fc776884d1eaa00bc29e83f7033e0b5c1f68ea7053e28cc4169311106153ce32f94f2a6434c8462e55bf8b7223bcabd95bf2b46252c45083e69e0b54dc00e8f04ab571bbc35195a783ee1d12a5dc5b325fe52ec57f55a5877a11aaa3fc01b28fd53fe35494fe806b00d446e8ffca9ff16cc336817529fe5482278d50b09e21792a90c5b30cda52cc2f643e587ca548255fc76d0a422afaa90cc9d12454ede2cc95210e890f96038889311b20f949db559991261bbc2cc8947119623645b94fbf91b23efc4a5559780e2565aac8c8dd06f555f622295a4aaf71bfc7d453a1a8fa4e8403b5579888e1c144a655778896532c00e80191595550e08b8044a743236428c93a0aa53425c43186a32af654860d0866caa2f036c64154cda1a62bfaa5bc74d296d21b643686ad1937326c49354b799f2320c3c44981930228a2a27c77f28d950ce34485d6a7ef0c441098274a2a745dc8a953eb830602529b8cf2b1dbd4a8e31a85e4a4ff144428a84d6a4c708fc03b51ff8c5202748ff84a72a2d47fe04e8f5928c64b42539c267289d1a660318a730d310a4e5668292a38f0b0c10e51bd835206ac1bd503591ba40d4a8b504d8d3e164c39f40139026004a7e9c0b901cd004e0098c6317c21f7c7574f91925611b40fa8de69eb318d49b84f51874a2f2250dc861143533461a88cd09e2f38e4a1e8ac305823de2700c35107e5004e9fb91bd00251cd60ef91c68cc752dc1f741c786721d34115839b1fca473c548406b86260fba009c80527ee31340e3949918c2004c03586f10dda55043758c290d920fdc62a874d0fbe204c2cc8bdd0cc6316c4268735180e3c5c7a881f9178a38047ac8f9117e53d66a0584b12a5138065e28881109a30a43a68ba516da2cb460c859d1c023f4c5528ad515c612fc416891f127a0a8c9314f5198aa1bb437895410b32204c5ee866318b61cd437587df267618b48ff4f1787ee19d434e869f123e3064a058acf0b3a2fcc57bc33b1e5d1cd6440832d0e9a1f7c20693ef081652dca8d8bf312e62a0c67e8cdd1dbe20ac41682510a060a7c18e88b30436155a331c81317ba166437886ed2a820cb41fb9433112e0f749f7940b2bee232c6038bf30d46212c19d933b15e618ec1d38bc480d7004c9fb81c72932201462683f718c231543a68ba5165a1f7c409948317ba30640358c5b109a22043318c0715ee30a439a81f903ee07cc5e28e01154a2b54670891f0a0619d4abb4e018b3a1d345438d6f1e5627948658d2d1dba3b7c1a4849d1d651cd6a418c1910262f741fb95792af638dc33a841d178a2fcc1d3833b0029198e1fb840d081655ec5f981f9045625cc5e28a8d01c20e9c700406ba9063064a1993ef281657bc6038bf31166225444b833b1e2e550461481f30b3a55e471b8f2f0cea2f145268e948027071ca4c880527ee3134009806b0de21bb4aa0832d0dd630a434e8c6118aa1f7c40985990c5a2f743a481f900a6) (ReplayFast.packedGroup 6 0x30b4b0489552b5939be66a8caf03aa1c9c737859d229e543c8cfc63f233d543e8a980b312aa4b546208bbd08662af49f1c9ff1321454e6be8335077e236446d96350cd619b45508fd71cee11b49f187a0a29f311c5fb8c5f0d160ff43aa96291e5e125c5268acf1d26247c5e4884b07821e8446c89069cdf304460e8be52c165314a5c8ad312aa1b441fe8ae11cde454c50886750b36453a393c8e722ea529c48395a3088e0e641e082b5003a4d8ca17801b00324ccc39380151595541631e950485330a7414c832b04e954161e1890ca43321cc3d05181aa1e2e2c423501991ce4b7a773c63d233d38f61a083fd073a4b0a657d235195d36363a689ff14063ce45258cc115c6169c2d491d71bc2404465f4d5d8c7e2f02657ccaf11ce335466c91752b4622844838f9b0732189c1da83bf2b7a111c9b195cd003200749d1801b13e248645ab8a9c995f38f466a9639195e0e641df83c12c3235746228c3d17fe311c5f58bd5277e2d5c2198d8d2231357677391812c5a1a2cb184caf9c7a58e466a890d1aba40646228b1d16ba2e5461e8c1117fe30fc6238beb184254141fe874d0b3a45dc79789a914b629344f88caf0d2a1a4c31f8bbd2aca038476e8e7f06ce2f5410f822d19060cd414e8c8d020e012c4de81eb026132be5f58e95195d406671e8d5d19aa58e480c8c0318ae305462c8c492b0e2fbcb0c8c2529260cec2ce8955066a4c2c9728ae110fe2b4a6aeccd51ab9406666a890d1c7a58e4321963b11b619b433581d502ca58bcaa9863f1fae40645988b711752306c6278c65292a2fd45e395490e9a58f61ce9120a0331a2c80c8be4ac5f2434b17863f066a3f5c550846d08d606940eb842b0f8a0bb414a563b99aa241a80cd48f06761a2c1fe8c1d2302255419a846b085a4062b1cccd51a4e0ed446d890d0cda19acb1e963b2c7158f607e95912c77502c28c85490b2a144446288cf061e22c207ec0c5034603f2b1cd591029e52cc0eb8466ac6f1f8c7aa4cbd866e235465e837a9a031d343f18d00a2670d047804e3d8cea44cc71e8399076a0efc1e096192c6e3d2cb185637987a30446238beb17aa31040e3c7e3038d38f666a8e3d066a58d6b1996370d8d58ce2aa96329c7b335448388eb0cea190c71e962f2c3138f666a890711ba236c89988790d8e15542a3854d0ce62314467830f11620264a598185003e38f2899ccd522660cd41df96352c6f06cc0d6846cac6b425c36396338a9a233a899cf4b19aa44ccb0c81d50cea190cb178399078258c46228c1117fe2fac6108bbd07fa0052b18c1d5230258b4b1894b517c6470c1908bb4ac635884059562d98ca58b4615562f83aa243431f962f188a30445ff8beb17aa30845de83fd07360052b17c1d5230258bca5a8bcd17c6470c5c98bb4ac5f46040ea80b31c9a5884632962daa9258b2b10d2d512aa58ac5f0839b2c415866601961918ad58b60ea8b3116e22ea46278bdf292a2fd43a6839b224158ae1fe92d4a303306c5fc9617183944ce66a915d1a4e0ed446c88db11d62434899863f00a621e484b86c72bf246042ca91f789ae13ea43cc41f03625642214d1f710f210a2b14d25b0b9d589e4568c9d13b158962168990ac470c5c13a54f3a9e62f1a680c22b01c23402b10cc1d185a00545e453bb848a51749dd87a6ac3f16cc34e862f0bc95876a05961ba37a119aadfc0192b7d33564078cd4ac33316461f961792aa02cab0ac9e913cd584e1058046a4ab49545e85611a77231c4865560f95aa246ab06c0210239582e2198bf8ac1330b44408c269e3b3c7462854c5982e220460e4cd58026335422794c4ab330b9c1768468a98b004c05e8cd511264c8c4a388d91e925314a94c94d294e55e4ade801b0032007456389592a8153164499323128e23647a4894d2a521664acc94c52bf7546c73a4cd59c923352a7fc5b30d4e405a43cc8790d56248a757cc2b12b2308266ac0bd19aa204c3ef94ff12b257ec7578bd4abf75754a9154ff9d5e2f7aa39cc0912b22ffa988cc3f12b2315a66ac0130fbe301c62a8c5b18c21d549888c2910262f74a398805189a21341a0825d151e2fcc66a887f11663bd410d8a9718d23f84b014cd58026529c2d994ff2af2550466a84dd09c615dcafd85eaac0f0e6c5f9547390262f740099311185231543aa8c61180e1f7c60c859d100a3134a39887f06823622a39c84d0eaa2e94596894d085a0d0412e8abd138e27fc5488cb5072e51cc6f08cf90222043c1118efcac072f14b00c10d07420e4aa8bc0e32a2d476e22284472a81458e34591da90f7458c614423b90f608ec3d355fba96619caaf8c57b0a4957be6138cb3178557ae29e95f0abcf2fb43a68beea15f22a485753b18afe4ec2aeec51f167d573618d844727462bec00e801b285e00645658a9d068216743a68f2eaa1b0ec4a864ca98a3232a2adec445088e433aa9ac32f08c54e2e477938aa9e7306c6158e9517e902f640280bca94f2284222894ca797112c0488a3f8b8228fa9d0c7612a693efe2358467066610aa73ac66d0e8a35d60e681a12a6d28ce288807692f3151c33944f1982a2bd4a7b42b59b320ff49d141bb9cea2bfc0eb94b2817b0ad49a582b512f23154626874d174a004c3ef864318c235d436486ff0dde3fac17a8449006a316c1968ffd11ba28cc05e94f32976)) (q (ReplayFast.packedGroup 6 0xc4ab0563f8782392460d963f229e02cc19a8811209e1c4c0ef9604ac7f1c0c382963b2c6155861ab8e490d9258fcab08e6eac7b3a545e45561ac7a30b46108c2b12aa5584b21ca6f219158f6b1e8bbd188a59061fe8eacac7b0cecb208b3117522dc46328bc72a9258f2b20c59d06761eec525895514b64502737cc0d1cde306ab1fc6c90e061c14b1d942f266658c475683fd1c92433ab1dc8e725f558c600c801d2c61415e31f8051102a444438981dd03a6415ab18c01b1595398e40789bb8c7e3e6a181c5a7097a3b82025ccd5071a31544dd804b0e9a31343aa8c5b0e96306442e830313f235acaea8c29178a4dd46d3430398b6313442e8c070c86398c63083fd06763064aea8bc501c239fc1b1836717ba0e6410f83350f520a7427588ce809726ec1c6804b189a39941c6830318c101be1fe833b01c23a5473f836712221a4c34a882d059a0aa4037430393760e3460c8c07067630a42ce8f2f13e20ff453395d51789012e4dd838d180e3354724804a82632a9c4e3404b8676315463083fd183230a42ce8a4b14b6271c6608f2f134e27c452695d50b322f140708e7f1b4e3a541b1836717ba127c33a86950732087c3c28303066a1d14083829d03c6012c09853b3896601da511c599118926ee1c68c19180e315461493b31c921d34626875518b64e846218b6d165a31840f49499112654a20f4c68b07fa1d643ab874d0b3a247456a8ad9190e29fc58996392402322c4dd8a2303d214dc25153b3871a30646038cd5276630a472496309bd716546f5563981c61a342e8563198860cec2ce8c6129320ff434594a71e5e58a45268acf13e2125c74a891f178a212cb188d05043e1e1c3d48c4cac630e641cd8bdd066a411caa091db2c0b07c4235540d81c617429d9cc43185216743dd8e4918c136e64aa8db89d9f167c76751478fc6451a4c2c88913090f5e4aa83d6994b0ce465249219242419a9cdc80527354d3640293b2a13f107c84f51398b3e5032887c8ef221d22b6456900b13b1399669f8e651ae10b563f182d49b7344e46dc4ecf80564d324f5d1391d9d10261ce84088a7327ac29c498592aa2612748c9551d214b964aa92e48bcf060c2f34f4780823d1a726d0191c99537e4aa9604a0e32554838535b84864d6a6dec4bf1b79343e0528d0e861310fc18454158696537a8d6c69f235908563b5821492432484a0a53c580ea4f1284fc071213d424e1a590929e931c0c7a4531b887e4c6a12dc7e304b5196e03a865a87d301d41f4558d8bc656329d7c023275d02a64aa80a8a3d719dc8f540ff867603fa81ac8e32069445e0389116a3ff16c48ff55d990ee49c29b9c33b26e531de4788c76a6d71d7c9b5539391da4e4a691c8f11a4543c63b790f084771d9411d54718a625762a10c6f528e14e561a69420a69f026c9ca52e98a624ba297cc8ed25f138ce3af8e32a63f121498f4d2d85e24d3a3ddc33b0d163c0406843039a5a2e945b68b2d043e0894115822d17ba32347538335191658bc25e8bc50f7e1eec2fe810b060558be1de8fba83d3167474987210e561b4c0f456218da241129d0c85d274156b605a9562a85b1d8443284810f45506e7928a4aa6bf2fac5d9810d079d0e36724838ca65f0d8c57b89f0a59726c40b85053a0a630321c6c38d11d6335448286270719453e608895518392b468328243053121e61548ebe871b33541c683b515a221e281bd03718193b2e2d48ecaa0cb08f49af47b78f6e0e5a5bdc4bb16f532be12193c10f4a12a4a0d487999aa32bc1c683b52032349cb1c88d910f237dc832501991ce241a7c6d587178233de0688de31d291c9e5de914f17850e366578cd50c86075439387171dce0e346048b311752306c6158bf5178e0e7408692cb18ca55248808ca513fe0fe41fd8d5f1d2a48cc29e8698871b335477381d520323e341c68c0d17f62f9c6168bb908660ff4070839d06c627c46408ce919ed3e36773876110ba4e843d086390b323ba4b169428871b335480c8ee703aa0e347c68b8518062fe45a694b517c630145da8abd01c20e7408689a913fe296c09a8109252e3d9c8e6898f04ba50b27c6ccd51dce40641c681d51f1a4cbc5f78bc107fa10cc652532f99aa3b9c80c838d1f1a16740ea932f17e22ecc2198abd021a27fc1c8839915a14cbe1fe859d19aa3b9c2198ca517862af44ff8639121a41441cc932f17613296070839d1949543e4408abd15c224da7c6c1d5182a2c445c48b5117ca582c60b94c5176e0ff44c8839d13fe3ce41c58a11157a2b8c94a8d052b6e169c49e8201054e1b8c3728c74871b07546058c1d17ee2f241fe86390b320e741c680148e4f1c9c6158bf5195e33549658c65292a5524a87876110ba1e848cf8497178e48cc7c68990aa1f55248cf94eea597239c8ba95a32b7945e631f92ca9cdf56b460e472783aa32bc3b98cd50e4e38f47378c03164a2d9460a9587187e30945f78c590da225548bc4e3d83aa1d8442e87a10f46125c10f919f2c5a38f45da8bf9291e52d45f1839d064138f60ea80b31c7a554cb108c209c7b4b54a8795ad12aa38f45de562da0a20cd4ae6c4e7119d56b66088be52c162edc4aa8ddf1e762642a87cc1d17ee38f45e44e6f99aa07543938e6f17fe2feca5a8c0b180a25548a7c6d1233139be66a81d50e4e39bcaa98c2117ce) (q (ReplayFast.packedGroup 6 0x3a2452d87b3126940de093879b18c630a46038ec127be30642ce8f2d868245aa760ce4929311e6e093804b17e630a4603879b18aa3b043aa8f2d18b5381e3458d5f1b3a381c5894f2d91264e84abc871b2a813b0660c8c43180e1e6c7238c610d1616741a08f2f2c52293424b85d101aa301c60c859d0682292c4ff8c551c9a236446e8f2d0d9233543d287a1048609144388bdd2816519c12e837b178a0e647604f2d8b3a3b0c5e283b3100a4eec3d0887128cd1e6e62a8e49068231343a68c190b3a310c630868b14963cbc4ff8a91150629342e880d51c9a236c46e879b17ba1f8c12e87bd10fe580c5ee88dd11b231341d9909f06fa564410f8f112c6e325c62d479b9832310c630868b0b3a0d047978a4d0ba203541d88813066a54343cd96350b2a1b2483d4e4d9c9a568c7f591db28a539364a595a323b51e6e2ce83411e5e29342e880d52c52125c5258a7b14b63b8476191d509762f14081805120ba13ec0f185850e4512064328481285a1e6c3d3472d8ec24212093c04b071a1b24796874b11a2234cb208127187e3054612951518ae591c62c89550e5a357c6ce930b16264ed46248497109649f2396cae128c1049e025872d1e5a59043a5838d0e9a1d547c78127189e31741da9036824f012c796872d1f1e1d34b2088d1071a1b240938bfb17fe523c60595611801049e0258f2d0e5a46247c7874d076a590446988d10e960e343648643224e200cb1f8127185a3084aa98e4d1d124322093c38d0d92049c018866712aa2ef49df8bd508660e847368149071d199e5f08bc9228209741d0810d217d049e1da8803011600c40938b5d163a2e546238bbd17aa36f421990c90742199a093c68b024e3a241fb84012b2203542e88a4d1abe321c6b98a7b15aa490c8a091d513a236e2893cc2318a230f421989551bba2b8c6b78031224d46267c7874d076a1d2c1c694b9182640de42e93a110061e8438984b303be502c9a04f2d871a1b247968c3f182a30945f7859d2c4e315cb238c5912aa300c8c494609e5b1cb47c79627071a1b2481b8bfb296a2ffc604948f18163cb4ab0c95517f20ed4401808b121a2364744962115a624e4602887f085a2174ab090e189ce1e82796cc0b17f62fe45ff8c09296a25546de8b85161a2d343648c011d22203c0188ad3202258fc5da888d13262f340868e6d04ba1f8c9668a5b097a3cb281bc38d1f1e586438985810ae640dcb1386c921c230b46108c2b12aa43244078ae1118a367442593b4a1c3589c1c690370d9216748709648aac3200c1da8d27118a2374438961d1bed438640790372c320e347c790c7089a1c4c2c085730afa0ed43648d272c7e413c46288dd066600c42ce90e126a655842a983f72c3601dab0cd0371f1e589c1da838d0d92077c0e9846707ee58646168c211856554c4aa9643123958661c686c90b3a5864b24cec32c8b00c45e35619871a1b242ce961900624386b22895521c159167618bc8ac3300c4ab0c59d024e43867618bbc824f1674345891d15aa2b3c56c8c871ade355453f8f0723aa4504392812721c140de7c79627071a306c60e914f2ac21c4c60d914f183a0e34364960b12722b8c6b79619006240dab0ccc1b071a1b248a78c1d2c1624e45718f2b1e720d0460696191826200c9d0963f182e2bd46e485f7072d586660d86c9229e3074b05893915c63cac79c8341181a203cb1f8bcf15ea1f8c1cb85f70f7d55861da86c903be074c235960b066a24e41a08af515c63ce41cb803120a53e3e1da880f20313bbe31f8bbe8e5b0e345f18e4917ea1cb496a80b3102258fa396c7030e0a58ec6cc46679f1e2b8a0f4cd5f1b3a292c3968cbc8097012c3338c1918aa301c0f486f10dda1bbcaa080131dde1d343aa8c4d18b6415e196885d112e231a777c6ef002630a43778c630de21bb4aa086c90b3a45dc570832d204e21fc77741e98cce301c62a8c291832012c82b874d0eaa316cab08c631c92310c5b68b2d18c252840f45561989a3fac38dc8ab065a217438d50578cce310c6038c1918521674025905718c639246218c6129421eea82bce491fd60bd419d8c290b3a31545b686c918c20ff4345887b13ce3b8453e8ad51ad627a425f891f2c723a548ea884b2a1604442c28e990e45389e71394529f1b18e4737c80905ef0bdc48246678096199c71ec6ed0062203c70fc6390b32414467bc05326d90bde17b890c9573203c2cc8e1e8ccf012cab096410cce309460a8c3f18060d5c62b964718b258644aa90571f19199e1ab874d0eaa2ae4b2086671802301460488031c79199e468874d0eaa2ae436483571c9239bc40780312c7e199c0598c2d1842255461546679c920d5c67b88030cce38f46328bc72a9239b40a489908ccf31741fe8666ac7f0efc19a904f0e26077c83a4cf7989e3144a448c3d177e255467b4e6f9c9258fc7374ab98e9a239c38187051572592ab20ce470d363c9255cc7050e061b24724963b2c8a006400e942f0036433cb2496411571592ea5c90f52c6159264738019003a006c8f88a9caac3012c364956116ca30fc60a8b25184a300c2ce833b2c8e31648bb89e513ce29ec5708ad51ad658e472495151b72315ab23c7030e0a58ec57d5561aac2012a87ac44521e9558672486c92ac22fec5fc948f12de00c45da56458e061c14b1d93a2aac3) (ReplayFast.packedGroup 6 0x2174a1783eb05ba02421e7c233184230b47238c2b12aa3034aa98c2511ea049c5f3880306720f3cb04915317a20e6c12e8031177203844c183f715ea10b450088e106a20d4c8da84a900492bd679e893694030fb41f78b3d02f6060c7eb8ced08d20ccca744983a40a2472393d25b1d250f3e40187612742462442e961b13061e8ca178b3d203e11040c0952c846723d4093872704660d2c81d840b079e110c8018f1107d90f3e11983b511ea049c1a5840b06f64c6c81d8727079e24ee27883f3006203f2333c95516bd13c65008f10879f0ed41a5840b06f640ec018880f01fa349c1f988d911b60ab478842339c9223d4093823311ce110c760963b2b46252c8b59127219e1b24957868b12de00c493e42338e4e39241198f25079e305461f8bef189231646298c5712aa213419c9162879f08cc724872711ea049c1e383cf106e30446098c1718362f3c60e914f15ea1f8c85c43cf9e4a16741e78beb163a2e5461e8c47188231144408339157a271c46b8f2f13fe296c55389fb149a00c46709565177a14c41ce810d1cda299c6599087252e17f420192a6879f16747928b930d160f3c5fb83391e5e2934018963c879f1a2c2ce86d100623aac71c88812c3108ce3938e49102e08cc1e742ad9c920cd440883bf2c7e58d415694070cda01c4431840d0302260c23687711f6207ea1e7cb65173a305461f8bef1892316462b95870b3a255419c930b13fe296c53d8ae1079e3f34569908b1bba0e148d442338e4e392447a812704662c445c48b51106e30445f28c1318362f3c60e914f0e9a1f8c1cd86d1067200c427889ff14063ce46dd8cc115c63f9c67a8ef52116451a119c7271c9223d4093859d0cce2fac5ae8c3d188e31143a6833914963cbc4e989ff15222a0c1198bd5277e08ac3f1839b04b633d4141838f23ae10ec68742339c920cd440883bf2c7e58d44838cb90f2e236c5639407058608cc431865a8ccf16743938e4911ea049c1e38b930d1624ec64f86670da22fdc5f0822b07360ce419080311791199e345874d127616740188eab0cce0ce44b78f2f13ca2de45a08a4d159e14e2755cb8116922fdc9af8a5b1ade357c6ce85388ccf0ce43334e3995a64ab45714c9f8d162fb462886d112de29960188bbe9277392419a8811077e58fc483963519721e5c46c88db11ba0ab4a03866d00ea218c20681812bd238e446389831e2e56fc2168a65143e21fc36889551d2224ea5c9cbf5189e2cc4a4a8031175210245e34921924202b2589cbe11fe22f22204c3390b3a39b452d838b08111c9e47a81271c8e1c9c81d840b076a08f412288030116406446c931b16265054abb818310e239a43d088c5095a02544584b1390062434122823d2742462442e849707d6139c462887f1726327c7558ad315c6321c5898acb05ba58c2755cac705ba4aba64fcac305ba3c5a5c9cac905ba433a5afc68b0da224e464f8f068e4f391c47a812710061c9c47384431d8258ec8b590192b46252c89383c10d92433c95793330d1625ba393ce4711ea049c5c991530e4e30546088be5182e306c5e78c1d229e2bd419c962107361b4457191991e723cac5af8dc88e4f200c2ce8727187e2fac6208bd5277e0ce455e839b13fe3d9c086919f17791c9e2ce87731d561a2c3938b2516ca2e745f78c5918a6524c19c895522da2b4c8088887111226144c98ad5190e27948ec920124811c9e755859d10061c9c96a89550672317c5f08abd073609744ff8f67021a467c5e44727900600c43938bf717e22ecc368810d1f011c9e345859d067252043a58f2f149a3a543938bc8a9030ce4345859d1c0e3a244ff8a5b2c3a1b445f08bc907365202b0ed5672c4245028a9c8031c8e58fc8cf91529d57167462b8bf5292a317419c875513ce27a473696449727200c72387612742462442e849713061e8cb0d8b3d0062407c25493ef1ef25874b168b932c623aac565562da55e3aac5634b938b3a1d8442e87a3167a210c43f821f0d162c4c5268d5515a62fdc5f08bc906722e4ab0ed0cf15923aae2208eaaac37200cb16561992de2f0a7c0cf8120894e3e47386692b46449ca174017990e27942e783450686005a1f5c4ad07d657ca871cb970f1d400e47390029aef0d144b34a1b86961dbc1619619271e225400d818107e6286c20a45e78b3a35da16ec1830b820d2c04c961b0bce0ddc7bc8a1905b9179e0c185c101a6438c2f3561b81d204540695619912e0b049c756039e2209241768f7885bb060c2e0834b280e28fc33983df0a320b7280fc871203d471e3b0834b047a471aae0c071048a33b2abbc41500ee05eca0a55618b2a13eaa8bc80b07724f029b0c34b082a4d841bd824501e601daa30c7a704361e8aa16d2bd058d4eee25e95c09303013c4c084a2a4fb239c33495a3224e4cca8b5c8e722d54626401872ca2d719a4ad18d99224f1c1485fc44b12953b0647386692b463b04b18870522e936c634681e70e49351e6d88d691a8d4216020803d007e4b321f0c3e1124541ee225818116d6025c38293cb206f14846854ec1889255da71ec939126a10b443f910c8f67545c1b042ad8a3e0ab4afc479b8672472a240c639101224321c6ce3d0719049e0258127183230a462a8bf3188616743cd8c6300264f7c76090370e961d343aa8c4d18b61204630868b1c0e)))) (q (q (ReplayFast.packedGroup 6 0x41ecaa054e98f2e19ac336851902ea425ca7c517f848a45faa63c5b3298e19b2a6acecb14950c0e3ab8302a99755ac1ec4c91a9fe529c221894d1296227c46e8c912849495e3189256a93b1124a4e54c5848a21cc3d4502fa806393446e94a70886253444f902e86630cc411f829c9e37161478d54b398a63c7c6244155abee39cc2d9866d129a227c6ba952115fe17940ba877f02aa3efaa49c0f70701512e7f59425aaae4aba15ec35100360af4a6583eca7970edc9e0417f82fe0faa4afc44712bd4e4e3b4876b01213d860f88f60a71f316c626884d18c14d7e13586c09db30d2c507841305c20fca65cc8e71db1177e44c8cd8824316cc010835303064f2c0908cb90bbe034a9a5c7030e0a007265fcefd0d9f04343678cbf1ecd4d0e00c801d0085496e07585eaa20b2b546ce8d6f1fbe4412923c7031bb134be4048d2ea18f16cca5992ff0bbe07ec338846928f2149207dd2ff01f5430e3fb8100914f229c9a14f79a3f6122c9024eada84a2d2a334c8a7109118161c688e9004a449c012838d11d21fdc33495a3020322649e740ab88924e4a012c38d004a02ac3b4876b0ece04040c081df290104061c687f701561dac46f802511d22dfc8548d27120e24147568f790dfa18140804f798e26431c13793d09d5b1dac3b494272186011c6834b7fa1a20e32055c0250d920e3447487f726964ebc6938f790de21c040c081df0156238c5bf890714320fd45b5925b0782116c1fb93ef053e084c43f8ff1271e407c3ec85950976233c425935f248e3ab496a52479ed2337ca4440ab804a3de4378838d0fee1c04b1f81df0302025c47480ab11222dac92340ab871a3de404b80250de21c040c081df0fee58fca2588e9015652029c7d38f18353ab68a7895518423ab45de5481812e02441a9931aa8971fdc474802304de13243ec542d9cce006a7bcc38d0fee23a401293af240a3de426787129ef34ebca16801b1ef150b644e832d1ca641e49f5c7372ae13da67b48934a75f15f42c087d2a74b1454338531ba85a0fd27bcc6f129b20064953430b861e0c2c3ea4e8197da308c4c88bbe99cb30b45fb899117912b1e773863909fe41440294ac3a9ee3032288cc1d2c7a30b2012c38d21a20092268c2bb10c6210a012c38d11d21fdc9a584d111be1dac3b38025030632e44bc867322ba026c2888ce4804b237c98d802492f3060c4bc8cb889a30e343fb88e909a2399c5638099158535b63e788c889a30e343fb88e916fe2b1c44d91fb0fa619cc26893ea958f2b1c1c688e90fee11045b14ce58d8e0b1c0d98f7892f325e47404b7f8b7e17049534b63a40a1f1466d87d496bf20acae28936958f0e3447487f7269628fc56385b92636383c5af835119c92b1e9a58a3f071a1fdc474802516c6026404d8ac391362aea012c7690ed61d7c5bf8ac3158e2b2c023802500922b2454e868b0da21b044aa887f1ec52d8e9a58a3f071a1fdc4748b5f06a2399c00d818107de241c1e0845d27492d7e9a58a3f071a1fdc4748b63254e16fc6b6915d16be132490252a7808e01243ec4d6d8cd619b40c09205091601225b1ca3f1d564a9c448909712be2d8c0bd94d51ad94e865338bbca71f52546158bc71d5a2fd29afcc171882309c8388c5ca643007400d8c9ea6371da43b58c9ea55b0ce45f652a7947e3aac786801d00360124a259530a4fb13249d7525b8faa09b4109953b279d49066098c2318a2522c8e952058fb23dd43e951fb8af615dc3e9504d9022541270fc57709ed0e367a5823384660e341198639245200c44078599076a387c3769235241641328d4c0fd07e533de31c90511dce33da826c6391012241446e88d920a241349f7900307da05ec59e80772b52468a8b5c7551059454e2c886ed119a0ccc22c951b0e89451e49c8a6f123542e646e88d90582407281bc2ef0499400e46d93550cd93fc660e8c2d17ee3ab45e44f3d864a55c278bc7610576219c4234a678672299a760d51b280d3aae7558181147e2dac0484eab812e026481b4e478886252a119cf4b046538e605993a29b37531460a410186a6060c00c80d300d606bc0804d0b96522da45d08c8e96432c845b08b99191d327e02480450c2d2b36028962f05362b3410593c707d92e4e5fa833917ea32b45e34b5f8132025c0c080911a160b1c2a3952c962b1d94055406b80d60fca500c3f71b3524ee4268bf090db247448d9321109a5222244c32b05350b762dc860d0c220b742658b8707d719cc8fd866c87c313f42449030879f038458342dd8b721834308848b170e19ca156c86d07c108ce47a812704664e3c11988f5024e0b741e78be7069640ec20583b526360dec49d903b14360ab4b0180251e2209244318c88879f08cc6108c2d1c9230ac4aa9553184a0b74611874d181a2d545c68b15079e309cb04884d27723d8c56a8ad7159e1b5c36a8c8713ea2a9c6aa8031105a24dc5dc82fd01c20e747498c73231646921e7c233184230b47248c2b12aa309416e8c230e9a30345aa88f5024e0ce41568bd104561f8c1eb839b04ba473c4e98a9115c20a0c7cb825b2116222c68742ad9c920cd440883bf2c7e58d465c8797004a1dbc15688db120d0b7611988f5024e391c1e7903b08160ed411e82451006022c98d88d905ba5054abb818310e2009425687a085bb091411e93a12312) (ReplayFast.packedGroup 6 0x3c946488ea5165a2e946218bf3180e31346308c29271e2f1462a83fd073a247c0868ad513ea3ce46b789e51f7a4a5494b8cbe9d4b05340808e73280616cc07d86a50d520554a538e1f113e3c14223894b27920ccc44c8cd511b24864648817f28a24c4481787e11d4a34b417688cf09e6434c88f8f0ea1a70a74863c3991e1d05fe010817ea05f30f44ac8c4e992307c423583bd151e4f6c6484e1f820205547399403294e54a470f893fa48e33520a6ce73280604043818705029a048649f88a10241053608080fb0cbe39cca0193c906661aa42d9826d11da250c0a687df100a204c648cc91151f2fcc6038c4d18c24e3c5474c91a23e23f232fc65f0e0a1c0c35293c91ce6500c221840d2a5a4d5465383150243509472640fba54639cca0181010e061c1407d8e4d04da2284a1240fb8e0a1c0c0908e730b66250c2f28aff0c6a434ca7f832d01f60084863426d8e0a1c0c73994031c9a25242229424824304040908155992240ba090ce732806040422187030e0a04847268ffd2849048638185b311ba179457f86350efe19c41f794ff04da4cc2080ce73280616cc86a81010242529c8fb84b5094e12c40aa940b09de19ac33986a927920ccc71f8e8f82fe35d47478468a3ef0404a5381212806435473985b32b2e31a48fb867527921a94199841d1c7e49fc70f8f0510fe111c4a5846908ca23640f181cd07320ec490c867300a6531c27d858511f6316c6218c4d18c21cacac98a7aa4ff10741a584432aca496e97e8468a3ef04040908c6905ba565ca53940321aa16cc335866d1fae47dc70f81bb1132433692d940b2199496e2ca854924fe233c27d833500a547de63494a70886102c0c08da3286a253423494f100a6227c45e91f699bf4f6c47c4b0b85ce2322090c1012806435473985b3024212d425384b1294e0554277866b0ce61aa49e483331c7e54dc6ba817f23ca55e4048846b286a252c234887f0732236446e88ef05920bb4a48821d077a09448e28c5b17e631346308c29178a564c086883d93fe3d9a277c4ef1cee163c71f88c50d9f0ccc43e4155a94e12c425a8e730b664fbc8178443286a2534aa6889f0cd619cc9e48181066656fc86794d72aa24f62090c1012806435473985b3107a048470f887f1132227c0aa86750d524f2435283331e0a111c4a588d911de48640db81d50b663c9458591c5165a2e9462d8c4317e6301c6268c6118524e3c5e28c552b260ff48e5810d073a27fc52d8cdf0b4e16a494b86cf05523bf28e2c8fb11ee536c1cf938c9617075431a81f10bd611ac23480d507320ef41fb91c5161505562d981550cd9387e2d995792a421aa49e486a5066638fc782417f82fe3c124bcd4c70ce5055e7698e9b177d048641e8101280643542218121129a252c44f88dd25461aa49e48333081a559423482bd08ca00749a181fb0092055c27e41219ce616cc0908979030619cc2c78e1e907b0404a5342dd91de186c16e41458c6a4a42080c83d0e061c1408080191142500c86a85b324b61aa49e4865f0bc60c9c22288c7129234b446e846908ca034c0a290faa64f1364464525b907a44ac25887030e0a040400c88a128064354a36826d02f201dc19388cd09ce563a86ac7f9017920f638187050202006445094030b6620f435493c9064e4be422280bd118e34b4234925b21f520f63818705020200644508021280616cc13692f9065a02f483c8525299909b60108f830a4a16542a4950a82031c143818e73280609b425a84a702023fac3b890cf0036535cadf80490fc20ac457d410184da12c425381010e0a1c0c049834d2aae563441e93c90472523241ec7030e0a12c425380932aae44ac25a8e7328da4354ac792cf09ce542a136c1010e0a1c0ca01959704da4d2c3b8801b00924d0c15880bd09f6165403b94c50e061c1457d94031fd6197676995be856322643fc86c084db0404acb870518d207ec13693c9064e111420e846884db0404acb870518d207ec57f832d088a11ac1b9846882031c143818e73280609b425a82b11fd6433ca6b95bf0fbe1f840808afa856309b425384b5280639cc45080930cba4f2432f832705624c9c97c8445107a02f4463884b238a2fcc6038c4d18c22a3e5ee8a8f18a947169ed91c4a64f1124a80465d914209b489584b1096a39cca0192f9065a111405e88cd1292231c27388dd10fa56a4ac7426d8e0a1c0ca01826d1fd64d2c00d8d9900924d0c99395bf100a1972993c01b268601246cc91c91502204c32ec4fd0c6a3a6c999426d9142500c2d993270d524f2432e832704da02f4222814d918e34b4232846921f6055c0a685ea84db53e41364b0b97e631849c78b0a84db5414715826d01254c9e9938aff065a111497f560380a24db265fc5a7044a32fa92dc63524b53c9e0868f26a1ef30ac5e38bf5075643daafbc0990a3e46fa9ffc80d27fd55de1cf83a5176555ae3f9875f2431531e2bb848b07d540861de9020830b01cc28a809103094a8e2d992a3298d4d4611e93508243186c31a801f024155962258181257953fe382870326960064a7f852499df2e5c67792e8aaaf105415e55538916436aa9dc53d0a6e1c82a98cc5d0e9e313aa82c4c9092927ce3a589f31e4953fe03984b1264d53e63b4876b01254c9e2d985e5264e2bfaa7bd529128e3d2646c8f48a0f7)) (q (ReplayFast.packedGroup 6 0x6ee16e80fb03760ab416281270cbb23b454944f19abe0e2c3d985ce858b13c40dd82dd0da60ab445489470a3e236446d95dd109257dc00f82c489e30b7436981bb055a13c432e876112a233545478c7d158a111c00d92af26864c648cb93632bfa0ec45684c7d85ba56f4aad4a8f987e315c98c8bef11f623dc1d1935b17b1257e223955a885f0d0482593bb1d962a3c6458263085e043c1cb495191da4884451895e8cbb1b4c4a88ac5088e197457d4ac583760b74aad495183761b4c16e88ed2442228c3b3895e8f2f084c13742ad83761b4c16e80fb0f2e0ab483d88a90a3e33aca5294dd0ce645740bd818300ee2b143b68ca88f2f110c0dd879711b2236c46e8951115242bc63e8d2d195257a24a8c79709e20b740dd80fb0da6224c75588dd11b6236480e82bb280e51fc65486c68f2f0b740dd889312a113c616e844f037703ec16e81bb09e235ec09344f183761b4c16e84431c9a236c4a6889f1aea55020ddcc911c921b4c16e84f119aa06ec6108c2b184a4c645f38797147e465c5e847979aae30920ddcc9105ba13c466a8e490da61e5c2ce8cbf0376387c620931917e228fc8be8bda9c3f23ec47b8e1f0fca387c3aa83990b3a39dc51f95b117aa0d043458f2f22c658a45268acf1096125c783891d0f4203547174e77874a0e7c1cc911f176639ce19a8e279f6258bc10582749c3f30fc98c83a317de28fc5ec41bb8376355e47d88f707324f6c19a87e11c7e0e94adf8bbf088e58120ddcf25180644cc0dd4cbf98ae23ec1d1839f1da62f7c5fa8a3f189d1e5e16e8cd50da603ec60a8ed318261e5c65f8a3f866a0ec46ab906504e91e5e07d95bb11f513c616e8e491922110c51f86d3017a252c4a688d911b6227c70f84f10f2e1e82278c4431296237407d91c5081631ec1f6817b09e2525a70fc0fb1cee19cc335817b226135d60c0900307d614543394cbfa2fa2f3a648c2dd1af531a61cf8be696a7322c4b38ea7136a0a8c1fc817107b12d2e61f8ed318792c0e3b58b4a946705ec5194aff85c20b1a55ac041007a2c0c5aa4a8f931e322c08791cc829b50bc00c801d00364e8cadf8d990b3a05345604a2b90ba1d849ba493f86824c2a3cbcdf710e205ec80141bb8376315a369c2dd294d1b3e676824100ed198e36992f489df1d3c77042dd81f61c0c38282dd09de430c1c6465f8fe21d7c90244ef8e0a1c0c16e8feb09de2bec3b880bd1da656fc47b88fb0fca0e7cafe8d99066a355a277c2dd09dd0ac63b882b089df1c14381934b0ee2006c00c8049056113ae07d838d0ece239c38287030ffa2d8a1f2ced318450c9e1f288ab1c4d0b7607d82dd25f20e3216ec4450e061bfc07d92f905ba049c450832d017a393483c88c711ba4fbcad4955f0cc50b7697c84451c92228419680bd20f2231c74182bd88ca11ac9f7940b05e206ac215426d8fee0c5c1868d970d82137c72941bbaa2a52ca0bfcec31789055651584c0829b1d3c57b412190024d7a080cc111e0e308207dd4831ce6500c2d980fb11260554080814d29ed040607d88932bfe529c196844521ea048446c8b53297604020aac0fb1126500c86a817f03760554a0190d501f657fc44985b318fa19b4a7493cf2a822bec1368f591fae502c70891972bf909b62d980fb18fa500c0dd8155112653a473990cf003619b40b290d5279e3e1c3cb8d99129a10b42218ab527464da442594548377529c0aad40321aa03ec44987030e0a04847f5815502ff1aa49e490970666231a0aad40321aa04842d990ad1b323d647069332824357fc44985b3065a111409088cd0d524bfc57f84e70bd1048684b8077064e231a080d0972ab903ee2d9810101f60484a53815502fe129c25884ef281619ac33986a927920ccc32f8e8e82ff39cc080812102aa500ca5380fb0b66565c6348e1f05ba21fc44c889f19aa05fc9e486a5066610747828447129611a423288d911ba07341cc83b12b8219cc4f985030376316c626938f18aa2f7441587e328ea3bd20ddd3111e1e40ba0bfccd518d2565c2d995210cd619b40dd81cd2199048607d8101024209b446e8943029a0cb40bf84b1057a502c35492d1288905feacb8c6921f611a4235940b06e61a9457f414d8e0a1c0c7399403289503ee7399403020216cc07d84b5094e12c40a694a702aa13bc33586730cea1aa49e483330cbe54a47828d7502fe22648f2809108d211ac66a894b07ee34b416482ed0732236446e88ef119e0874a4884eb04a20ef43678bf318c230a49c78bc51e4e247a367d31121a640ba32fc93f1c7d13be25884b51ce639dc49f84ee829b03ec25a8497280639cc08085b30dfe1c0c382912b029a048413682bd03aa237447689430d524f244f983330d9e231c4258d2d05ca11a423290fb07320ef454793db1d5e5094988902f279a197cabe46cf8b6603ec25a8101024209b446e89f3057a4f24476912b029a39cca0181d50dfe125c3ef821b10264c9442582e5151e447cabe8eaf262240bc9e6865f84a24ac4aa78a8282431c143818e732806048215ec10122560534ac684b1096a39cc2d985e909ce13b446286cf1199053638287030962129c739940327de197c7c182bd0126509456240fba80639cc08085b301f619d435493c90d4a0ccc0a694a702aa075470f8899113e335478281b7088e252c46c88ef2432) (q (ReplayFast.packedGroup 6 0x1a6e34d942e830b31a41d18e1717a101be37f80350dde0c9c66a826d017a03ec38188db030a22ac22381f32af222f438c871b0eaa1674abc887f006a07cc22386ef11fa3c3c3f2869b179a2c145be83412baa166479789e5176239d43a38a4d13e22a94037951b235a10745e5469b806a07cc22386ef0d351c6613686ff01f600d4377832719aa1c0c46d818503e6111c38c826d064e22f437f80fb006a1bbc05e8cd50e06236c0c288ab03e6111c46c8a331e4a166473a95ab0e8e546c67682ed235928ce47e8c0306822e74592859d2af221fc01a81f3088e1bbc79789e5149a27c45528a3327b257542cc8bc11cea1d1c037951b235a10745f74a33866a31f4234846b17820fdc1d88a6717dd25762cc8e74917b09b437f80fb006a1bbc1938cd50e06236c0c281f3088e305445e88fd07320e8c2358335179d22f601a86ef01f61f9434d8bce915f090467648ab81f600d43778cd50e06236c0c2844703e655e447d871b873211ac45e83332bf51c661cc83a308d60cd45ec4185806a1bbc00e801b03091c0e4a58703085a167498e93a30ee2006c57d834126862af44ff871b07320e8c38c471b9966575499947199a9257f2382d31d285d1c0e98e96308dff09b401a86ef09220c9c227803501f62bec00c801b08863fb498d817b0dfe36641cf88fd28321f7c3f295bf2bfa37dc19a90388dff102ca4b8aff07d913ae4298855130d10be00e801900362b0205ec26d006a1bbc05e85b911de37047d487b3058a336c2bd95271a9e19cc3128b86817b00d4377832709d6335405e81bb913e454c4a640bd837613ac604826d01f60c9c01a86ef19aa02f462e8c570eaa306c615859d16e22cc45d48717125a433c0db8341149627fc52d8a9112ba56f498e81f32af22bac46d887f085e1f945ef869b866a16642348e751a5a233a275c1bb04da00d4377844f219e124644f8443129902f613681bb064e00d437780bd19aa32fa05ec26d03760c9c01a86ef017a113c86785912b46227c46688c511b60baca8d866b146619b2227c0350dde112c0c091272006236c34f866c8377113c0dd826d006a0c9c6d795c32c4e2becadf94191b31113e01a86ef0376252c35081d7297a33342484327806a1bbc6bd42ad949633ec1c7426d806a1bbc156826d19aa22844a6830d204d0ab647688af128d09b601a86ef293906ee46d80350dde1a8480b41278ebe517a01ac0fb04da00d41c688e71daa228c2758946806b09b409388ab2af600d2093c26d0376049c3818893128e4c8c7a49528824f1a6c136403581f606ec136803511560ab4562832d21ea1c6c222812711b223748179311064e2564a0c8bf5218e09b42358465237a1074a3e4327a8323c3c5f58399074611ac5ea91bd1026425c9b442ad84da0c9c227426d84da16e437f88ef1f52252c18d87b32b460b12136c0fb055a0e34923826d21861c142ef426da7e622bc13642ad837639246ba8ac501f62a4c38182ad19aa049c9888719159a25646a3902f147e32445ef4d479e1e0e641d183a517be39cc5e34acda8e60d049888c11188a31042ce87551e5e2a0c566902f147e2f54648c3a31afd2b363f08f0f1eaa0e641d183a5043e2f545de83351f751c6698894731aea2b3464889590b3a31745fa8755073e2bdc52688fd0fca2f7c19a8e3f284a56f463e8bc729e61c647614c7d83e25692566cc11188a31045f5859d0eaa0ff41cf8af711fa27c43f28d0514ce2f5410f8bbd066a58ba156c7030376110c4a5894d11b6237444f82ad03025094aa042ad855a4c6a381c1bb0e061c14a254a93837639246ba8ac501f61114450832d294e252436488dd152631f4566812728e64c446a38c9112b2167462e87551d862f1c1d9880508ca41e4a054d47982231042ce87551d862ef440283b320f20af44634c7d952606ec72484451142252446e94a70d920cb46ba8ac501f631f409394732622351c64889590b3a31745fa88050eaa0e7c83c88c71d8623f415e8bc70fca0ef45ef4d47982231045f5859d0eaa0e7c76188fd177a1f7c3f29079118e2f541de82bc98fb20141969079118e4fbcab88df700d607d47eb4a938376392422288a112922374a5386c9065a0bd46ba8ac501f63c945498acd024e51cc817931106821f8463e8c9112b216746a38ba918ba55544f289e71d86284c4f48bc711fa475433183b3070a043c2328efd07ee0aa41e94c7d8fc20d046088c45188216747978ec311fa2a0c5de839907463d545ea821f00a23872566c40b18f60c24234817b076643ea549c1bb1c921114450894911ba529c364832d158a03ec56681271aae2a4a566cd7518fa2b346484d759d5e30a2566c3c71e4a16746ab8b2d174a31549c78c4d17e60ce42048f2f178a2a0c4b98bdd077a204c5664d57a05e4c444ac8ca9a8322fd2648cc1912b2306a63ecc3f188630f4a0c8bea958b06ec47692f9248e35ec726870528492a4e5f5839f187e3c3c61e42dd888636820ddc2dd037603ec547c5df07190faea649584830b00641f591bf00320614292495193d217f2369c873119106ee16e81bb0da625449d88fa892bf1d7c8a449518da606ec221889f20651b4e16e81bb12a21b4c2dc88ef12be0b124bcc11925a525460dd82dd0da616e447782c512961ece2dc81db03ae25e46a742c580324c82156c02307d5) (ReplayFast.packedGroup 6 0x56407480470992584a24ac5950b12226c65f40138026012a1f2c8e111c61252009c4210c12004c31a863b077a0cd44098e491bce3e4499e854d0d7d012e1de8813066a3ec402580d507ca0a2c1de8609147e2b0414c43e5808a0ef482e838108be58ba194c3351f61012e00986290c6a18ec31f83bd00a2012c25d84e309be32bc19a83291ff60a62194d499065230a41f0c3e518490ca6a4c83291832318462193df0d16179a194c32918263b4c60a432991ee2d2c2ce832914b6357c2e895870d161f846274329a482474c76986d118b1012e30483e10096026c1944609808a0ef407981f520b90f8604b832990260cd414cc3bd1c4d012e1de8051009603a400c8a3f0652204c14d8f750b2a3352025c81300a20ef43868047877a01441988077077a014419a85951f6213ec2528046802701141de805102be0f8481080e903e2004c304870d0e260a643e682990c12011481081f100a20ef40af80f71002012c244801d20611f36409936d09fa152c19880768533204c022902100a20ef40af80e907c2004c30481f10e1a1c4c02484c926da0a6411f859500ed1c4e30784c7169d18260228051077a057c0748813077a014419a858f053658bc27f820b098a011a009c0512706011481081f100a20ef40af80e91c76181c38695c700a20ef4022902103e21c3471d860702be03a41f080130c111c3611a8a730035182602883bd008a057c07480f70fb6011c691881315a240c2009c607004616ec3ed94850c2623bc475871100260a64a3492628c0f1c3401a8712865f08fc19788132c5d114e2aa86be87c30ef407981f515b901164098044828f00d40094123822a2bac2e841158b3e167460f4045822a01141de80510246026408c81f115a234540a38023207d051e02283bd024607c456e811500a2076c14c83771b45048e08a8045077a01440a38a9307c2455c2658123003e09d46a443e1808a2a4c2298115077a0144194962f053608d43038117098e18243058c9e828f045402283bd00a203dc07480f302760f84061814709fa131c09143e1804608d48328e190036048c2659030828f030c252940b00ee0cbc5664115808a0ef4028880128ca122408a9157099a2a4c27f84fd01ee03a4061857509520f846eb8122822b20041de805128ca011408a81db03e2024456e84c901e613fc27e854b0283502ca9a8076808b0ef402887cd100251940a08099028e502c0228ac4828301441de87cd100212240a086290c6a455c67d88010912455c2668cdb0246008425c902499f71f344008051008a1622244c26b09112b1608a8091099255820a3c1410f9a200422983bd00a251940a38381158a455c08a81db0122509c23184c912bb0a2c3ec4589899a162427d404582821f3440083bd00a251942528553008a257419a943b2215336ea2084b31f59335627d8cbf8aa62322657c80d15a11f360a383bd00a20cd44098fb12c5e082c566940b077a014440985950f9a08d427d8553066a232414d831904e92bae83e867718712b36562827505352b1604d809706520a6c3e2846295270ef40288add09fe13f40fa854b147f502ca2c80768f9b0ef402887cd022e132c2638119008a386c8ab47cd877a014419a829b2c5e082c303c2750136025c5494453877a01446a483bd11ba0df411a95912a1a236446d80510516114c56e860704d61f343e89469147e25743b8858909f6154c8854607877a23741be82350c0e025c13a4453877a23741be828b046a5644a86805103f207c42298db7158a057c3148acd15d6026c18c88f316e700d4386894c95d71dc42c48aeb09f615fc83c4aeb8aa6233a566c3bd11ba54341be828b0f9a41e2562c051028e2b1413587d10ee2162427f4ac584ea2b0618c90789527135c547c0210245181e1de805122f2056456e86070c7623cc13a803501361c34a534a3f877a0144022961320ba117c14d4a3383b611324aec11503e24172434cdbb1eaa08944348d9d0e9e3c7c77695eb06b210145258987226a1a5a45ec75f1f2922ae2ba85810e8d1ece05b819b19091c6e404863327791c66ae687a08e0b167c61d46ff877e009c1c646ef902a0ee4657469b91aa0d141a185fd0cc63bf2248d155071903fe60380ff17e5113e3af90a284db10b40fc95a481f70944360404b8ebe1fd41db93c111ba481201ac0fb006a1bbc547804b006a1bbc32e8893128e4c8c46c826d19aa0b14a8d93b728f90c9e2cc874484db224c01a86ef04d90b164318b73118d09b62688ec083770bac1788468830b09143d140bd82e2558a037c7f5256d012e01a86ef0096491c44f894d00de33548a9406f806a1bbc248804b80de09b401a86ef2a82012c3d98dc0809701bc1369541089e301c1a080fb18b6306401a86ef185216741938cd518aa012c3aa8abd17e62a4472691db03e655e446c8e1710fe2f7477a87e3189a166480f95c12b5601da037c6ff006a1bbc037924719aa06ea037c26d006a1bbc03785b911de37043d982c480df02f437f826d006a01bc613842f088e07cc0c28399074611ac19a8bda830b10bc01a931d11da314c0c28d7f17b506162178035263a236c0f98447180a0d0407d8c170dde0cd470b8c7d26b22fc45e180150cea2572037c6ff04da00d4377832719aa01bca178c250e0a111c0f988db030a1a6c381cd7f17a1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d4880500386860d144b3850b22512a7631d805115393fb60868cb302922cba7f5c20b04dd3d662cf91ca9a572c7c6958b2e9c634f247ac4cc39fca330c7184fc5971e2122568c3b700a2203412193cb20ca2b4472588dd069e12a49534fbb8cf623446ce8a4902b62bee40f8650959700f401f8f66860b24d4182893895930ef46cf486582da558a353c80d1bd90fae3b088650563248c3d085511a2103162a985e480930dec78891a8804b17942f485530fad006e20b89270092006c01a86a70049012620b8925124e1554565834b003e00746338077212603149e2401d80e206c4924401b882e2494493855515960d2c97b82e5201a01dc1f581b1041a492200cca81287a006c00e8019009228e41588afa950300e4aa08ac915013bfe3f395ca9d5b2154201891a9c7354ec2e74e31874609740674d999bfa222c2b487c09a0f234c19e833f12ce3acc4c9888d0f792b2e20b8d3e950300e454095409473010cafe80392a820e8c51c4a7590ba3ed251cc0392a82010c6bf95fc8ee31fd43af87d8808700e4aa08a75255e010ca1e895715010a6e7e682979d321c92021ca75255e00e4aa0801b003a00640218771006a28e468387df066a0a6c14b839907620ef410f8d9926660ce46c18acb1b4a50945404d838cee167c1904d0794ea00e4aa0801d0036006447e88f7073e36649739424969f238c77f4a9d8b324e2253ac813066a1dc400d801d00320124021829b052e0ec42cc84fb119e1e7c81b4a6d866a204c8134a1f965e1b6c8d3461d990e23fa01cc0391e9650ba01cc03911ce203c6938d99006a28e400d801d003201240218e21280600c49578acb26660ad633b86cb12dd00e64078771003a006c00c8043029a00e46cc8d2711d650bc46e88d9076a2434a1e92e7219e2bac0248e21006218cc957933315963ab41c68c9f223a25547368e0714b505364088d82807300e4a1e814d004a28e400d801d00322b2c02480431c4200c49578711266619dc01b942f0c4e2d3a0a6d5fd0736006c00e80190092010c7bb88e915f6097440780310c6613f438d9333092e2a7411587e3025227f201cd5fd07360ce41ab943d0036007400c8a75086600e40a6861d230650bc9998991021a27fc502838b13d22cbc5368e49219e0ad41b180d51c4e4abc4aa8e38829b007400c801b14ea10cc1cd833906ae23a46d28afb219e097415a838f13fe0e2c6828b5706c6087cadf80d51c6100e6a1e801d0032006c53a84332bfa0e6c19c8a1f00722b2c0a688e911d62bec1c6942f04ba28e408a86db071e3f1418189ff1abe29248bb946b240219443a687590a6245c20a6c01b003a00645658a752bfa0e6c19c835700923eec32f87f71bf22a74483822b07824ccc6838f45029a27c27ddc01b003a0064565943d086657f41cd833906ae2bec1c6825d14720e3c2cf89ff22ee1d2c3a687552b7e10bc401885d120a1e8c94087188c3b18747dd4d07a2ae1dc46834fc5871a28e400d801d00322b2c02480430cee4abc710c6391c413eee2d890e496871c6c5a14e21901e388277fc44307dd35262c990bc950323ec47b87df0732007400d801900861dc477f8afb0fca35245404eff8732007400d801900861dc41d18efe9f2b21fc3604f839dce1dfc7a1c3b512192b2600c801d003601243b8895712a64abc56488ad225a36642178f8310fe220457d86c10fbe3d0a7c1c957255e006c00e801912a62b244568f831c9228e4565859f1b324d2453a833b225a10bc7328a9d0e9e27945718019003a006c0249157086624f436486db285e3e1e310860e9f07007400d801912a636945644f578b4e1d6c5254eff9dfe2a027a4c621099e183a793c1b30d89152e2a585510e893c1660e868b18c93b3e478860b03ba4812760d3af240a0774a424eab9d9e24d2752c8eb1ead3a3e02985009cef2eac8fa8119287539d62108d3e89030ed42404e738afe13fa738c509110620aa726c5b5095e17b469687a695630ec49f04a77972200d45d646099b3a357c2cf83551232173c16d819b0a7e3a9c4b58063133e28a45588a7701ca0d6c304870d149529de00680b714ed18266af85cf0a7e48043048c8a9c77003405a913924e615942874e2fa56a583a713c62f1331387e42590549c3b01c43614e1b87ee3da270ccf7f177d36be15383d29adb31943668c389aaf29a456a8ae30ca2194c6dc8ac09a9f43fc6324d47984230ac33d8c1e9a2b18143e644838ed2120c9764cfb984216746084cdba3de00d464fcc9f022a303266ad0d718c932fe6188c39109a30d25bbcb77183d327e08a902896970c2c7294aeb8fee2b364748d268cbf23a44af889b0cbd02be0578138958b1bb42c6873e9583246448e853503264f52549ce7100ed29ce3fb8ee682530ce45418a8d190225dc4fd8f67050a04a41b247dba6ce30623e6d07d1872311433b8c1a8e271bcca0f4419924a248c20c900a8e1b3d4c3ad885a8c134aa419e885b0a4b1d74525432f89763f12126c48b23f614920acc4c9095213ea023cc1926ce04542e8404580a20ef424483351dfe58bc3b881f1008a0bb4236404580a2004c19a83bd1dfe58bc134804503e201dc63e846d03b606bc0ac404580e601d42ca824d096637dc6b684fa80270ef402880450c12004c400848928ca0cbc03b83351dfe58bc24a877103e2) (ReplayFast.packedGroup 6 0x23744a2801d119a13c443b900d193a23ac64f84e710be396c473911b11d223746f381ad034e34b433a887527623fc404d857f07e60b1c2368023120212e427b401d89e221dc8068c9d09ce217c6f3831300391ae68fb8bc08777220449e95c522d500762788877201a32744758c9f09ce217c72d88e7223623a479288dd1bce06c40d38d2d0cea163c35c93b1003a0eec1bd802300a6240426b84fca76323ac64f88e7223623a446e8ff125070fbc0358f909fe723a419c8bee9fe33c940ea89e513ce2b8c4f480311c1655a4ab392871b0b10cca7a46b99b0a36dc00d86b903aa27944f38ae313d2382cab4843329ea559a35cc3b906f50c4e4758c9f1cb6239c88d88e91e4a23740d681a71a5a19d424b8e550b1e008c00e846900620c4c1f981d51fe658a49d844f19246249427885511ae113c69dd8923124a13a429696330d6a1aac35c854d1a12231443f88eb193e239c88d83f70cea139c833833509e200c47f844f183aa23ac47493c117de30546128c49173a2d945ec8c03073647b421984f125054f069e08bed17ae30041cd825d086653b488c53c183aa23ac3a689e71e5e292c6b589e913e22b8449e960b2c522ad4017849d27822f9c5e88b8d17f60e6c4ba920124254f068e984bb00624d4a93cd27918614eee49189251ae2241c9dbc45b2c65139e401886f09ce4edc46c890708b624929dbc86f10060ac29d8cbf9181a52e47614ff3976e2f0c5e087552c51139e4378803119e4ec44378803119e23644828923124a58cc0d9807709ce0bb47f953b19cd2344251dc8e71f4d15962b282ab13c628ec04486e128e14e8e4a584470031407e402901ea73b155417790971bee21f29c1d103223e4e0c5ea839903f24e745f0895317be4d149a5886f21b94e7688f938317aa0e6471bc1f927124b9c71b5389865a1114235538392b24dd65ef9367884224949afce75213e379a9adcbdb109a2f5a9acc4af0f4d47ee2aa8d2d23f54d169a2900aa4b349645ed534588464d129a5c1f907661084708846d213e0ccc6f3900b21b944fe0fc863b0e9128561ed8a150cad4376210892a88a7249c22989249e172f9c89f86d1006a2fda0a4c10d074239b40a49100824f134c09347c7a1ba194a38cc80b1e150a4640188e90ebe454445e8d9709ce136c38c88c50fb20a4417387c7048d4d0e3b28246a6670d341a78090a663402c49140ed81da0242973c6f925cd4c962c08606a647236438c532191b22374a8b52f791d616f4a0043bb8776185297ac76110ba468a973c6fb003128565238a1486a70d4c04852d38afa077400c495192a2279a953c62f05ed1f1e011801f2c261f1c3d15291912a225c00c5287a15e2fda940c5bd089d49fe316862119b549869308918952b0e6c54a526992c6126c6464a95867225cc54a8cb0a4c70d2c1f94ec786823b1a924cc2f12aa30ea690c8a51a41152642188490a92148a2dec5bd0b7602421b9c8df082a0dcc852c5e90aa217aa377d0df1839124633b8c3a8037205400d8bf70922307431982f689230efc2e284910b8a373c40a801b17ee49246238c3b223619dc6db90ae803720541dc801b1b9e302c61690a51b6e24344838c59179218cc31c88d919b60e34377911b18a21d3476152498c720bda923c75518810dc65f58c2106e22ef2920c709003129563aa833914a9361630286bd077e104483385550d7e06b46c2522192aa1b347b252198d520e328fdc3ef2b52069c03b40ef81de02428fbc38d182a30cc01b8675015a51ea656c339195947be93491d4a3cb2f3c6098c150e9a1f8c3c551c597064e428dfc75f1c961e8c2a9935ca35b46f40fd4e01858638028d4c67b24c241528b3c75722cd28e622384451471469e2db85b50122237c8cdc4b527fd465e2649183894e13da8bec76909a6540c3799179a90a3b3ca8151578f461e8412284b700ed454e07c91498d6617a2899c01904de52c2898c75f0fe63f12893c2ef04913f169d79204812b1fd404a40c991c603225cdc76711463f145cd48358ece15249cb8834a23b1b346084ea3860e1a04751495d91ba0de2148c29112b9442e22083ec86274e741898f91888200622e0c5c108420ec419a8de71c2206b47c845c18762170421083b1221627642aa8a3f035a3842885c093285627622e0c34f1c6a03b46f345bf8b8216fc04850fb899e185a7f4c1df1fd13de6a7e88fa812b1d7c9e04093812a2a4c2a985551ef20ec40498d5184d208d43fd8d509ef303c42db85ec81273de4048c09101253de604a8a930aa615243b485b52a092a4e1d8910928162a4a04ac8e111ba0d341a787fb254e129c3fd88dd069e0d3447092a711c643ec6d287fb066a23741a7834d11c24a9c47183b1281654148858f78812702540498018a21711b40e882bca1ff318c5e28c37180e30a436d85a5233520d641a87d2a1f71524a8250d3a1a6318c87d88fb18c543ee1d294eb00262f22872c8910ece218446485431081435e43085971189434e8639499219f224453650cda7de110423450c791221fec42f9368a18707e431d9020a17b0f04315890ca15f336c61685111956450283dcc1d0d0230ea82ec89d1136006281fd12f2b6631ca81bc767113623b432e8fc90af252c4a028ce6a0671d9c94350318e0e1c24267902982420062812c89923e917d66aa8c812192)) (q (ReplayFast.packedGroup 6 0xed48625069a89e2f8a6abcbff1aae25548344d5797fe19dc3668c030b3e1d345868b85169a51348459289060a264c00e8017181229f456a8fe725de355ca27c1d50e4d513636686770b3e2b8c5708ae7002e29244848a7f136a49cc6d88a8502dd4a1e6018c010e9a00747d0863f0c4e4a1c31c8bfea50f239c5fc8717101e349c0ea9286a4d31a04834c01d181138ee11292692551161e0cd835f27a9143e25190690b0d02162cf86530ca238ec0b780850a1d512e407944b17fe3d2c31c8bfb1f361b6c605544b8d963d2c5fd52ef8d02167c1ab8b0d170a247448c8f1f10ae30149ea819b032617445268a2124e61b246e28c0b0db61b345fd92ef17fd010e19a8599102629b4467885f10de21dc6f38e5b2b4e07dc2c0873508d20c6c02154459bd221bc6b891511256090480554418dee04647a44a858dae2a12304cd5f0c120c1aa1ec33f01b60d92934c8d111aa473a7cccf990f161e241129268a7171da43b580c2a4bf07140e58e7ca2fb4eac2f24e7194a2497cadb4daf8c364e62642c34112ce258c4c984311b5d02be05785d08e1b00ac642400380061c32091c5c5024504a61d081288f6700ac3d944838046120a59fc8a3167d330e3f28cc29c631d5473845bb82fa52022dbc5bd2a8d16d62dd917c831716cc71841878b624e2a078c5b5030d0246078809082ef05dc048417d82fa0242075c0eb012103a607480908307060c04840cd819a02420c3c5b7012102c60588090804300840c3411f8042047a00fc01f031550ee00f8186823b007c08e542f97a61a045e7539387624e4aa15c0f50d6612d42f754278dba04448ea542597ce307c5dc80e12389507e61c8c450d9630aa5c9cb93183506ae0d581a11c01327664e8c14a80f1a0401b431d85820c72a02c8e721ea371488787090071396672c90c101214ffea3d8c14a7e731946048c2b17be05245e353e7885a119a782cf05188d4f863458e92a7b33a6c5e0417982f202429e7d06501da0dea5cdc59d1b650d4e1a883528e2718843894b3f8ece2cfc5cd53cb8842170449252218cf648828ddc3390e9a0e6c3f191ba9b331f8c12e89d313fe2a4457082830392096c6cc8d0ea49b09741cd87e32499323e0b58c8e990b194c328819108e63212633c9270d76319a14bc6d112aa29346af8c871aaa36cc53d8fe720220c1414b53c5867208ac8f153c18886119a784c8e91e11045e08b94269be737cc1b05393883e118a721c1df16c51f5e2d993c90bca17a4a3684b10fad0f0e7218c3e8773204497e862f121a4bf41e183b92725390e7218c46a7274e4c71350b58c6641427f1c8e11fc642d29ddc39d1779009e97e8633004d4ec682e86c0a727587c34e944ea657163c27f4027877e009a97ed0a707194a1e5da8be3291e52d4393434f91c20d341a751f988da11940e892fca16b1da43b5809092e3134c85a47298e5225c473651f787ee0fc28f2c3f300d60b1a8c9c31704e5447637a8fa8938710cc4e142e386660b8c39a4ff98e0e227c7d44ff3978e3a4c60d4d5d9aba31026c1c3391b0535766ae8c169fe3227c51c44918922307252acc1d18762f241898c5f17ee19dc52a4eef8d9a41126aecbc3186a23fc5f84c9d978230cc61f919317dd09a61348d22869f0d3ca2692ec96b714249f34b138676279a490c73b26891c1635a8d708a53447460744f19866167c60a44e79862167c609448797a6167c5e7401d901e00721ddca5b1efd0ab604c8097116100762788de7003a3912069c0d30121085e5ad9392803b13c400e88b7042e239c4a48455120d085e00e833509ce13c442f88771cb632747a5900d003a230445b8de70362069c696887510960ab410b8d2711ba251210bd11b193e19d41dd8487120a085c7f84487890e3c9464f87050a522fda382cf25193e292c548852917da2fc45e58bef0fc63f92294c52918261c9c7774529938e32d429494c323c914a64f38d6b138e32d474a852912e63572294c63f1761121e6168be7181a2f446118c25038e309a10bcf250e16446c64f867511ba4d5403583f308aa1104163890d0032008c29485830c7e12ec770821687770cdc0ea92ad078e0fbc1f9842d08aa0a7c483890d1fe618fc58983bb16522e845f88c41184e2f0c2048c16855b139c278885f10ee396c64e8f4b201a007445b867522aa2bac1cc88e92236327c22a83c11242075410b82ad18a21c1460e42ad83aa121c7368a5b14c6357c5258fe109723a54b0582ac897347e45f64487976a2efc5e184330e9e13bc76380fb897603ea10bcbe7181a2ee474e8726835b1b043e9821704dd007600e90a9003a139c278885f10ee396c2438f4b097206b47d9c0190c0e228466c41ad9bce06b46968e81888e11a225cd04f199508660d3932b07de0864163448789e212e400e8d2710be139c792890510ee40346f381ad193a396c696867510ea212c313863f193e446c58980531fe211a4ab890cd085a00642c788cd10fe15fc94684fb066e3ecc2438e5496272fdc5f08c5118b25424288490198160cec5fb470596262fda25cc01d1a4e241c1cc890509e2379c0d68877201a3274273885f1cb634b433a91e108d2189c25c88cd09be43a47fc86c08973327c216887f1132417488d844103aa4a1c49e928d15c63ce4740874f2bdd0c4e3828c1c803b13c46f381b11a5a) (ReplayFast.packedGroup 6 0x522600c94838b22568299fd3db289623f24ddc913004e3c9448789bb267e18bc2739051109a4d6ca258c5328063354a28947ba51224eaa28c7e3067208ac1b089f713e233046408ef5125e32c299fd465121e26ec4aa940319a926ee01892ef101e26ea7d3c8e72c763fe499f8038937751644878027071a32fc2cf8913122226eca32895519aa239c693893b1d26295c4fd8a66937726ec49d8d958c723d0a4ddc02728b2243c1c68cbf0b3e244c7928115867236545334027921e520c9c789bb11323354013895521a25192013c90f29064e3c3fb8115004e4bbc77394dd2921009e4879483271e23a43fb8d2712760ce47d38ae313ea0454013944b26b65144a2c948904563d12a28c90f290648749c74fa7822a243c4dd889919aa21fca41938f0fee31e449a825b0c0a355c8e0945128bd045648789bb1132335482e81b710fe520c9c787f711d252f465f8d27127604549778fa715aa2b8c49a893726521b7c21c945f28f6470467894589f4f243ca41938f0fee35bc7d38d57238251947bf945e9f4f27d4643890f29064e3c47487f71a4e24ec1ce833928b2522407086810b3e3d143c385d4822b243ca41938f11d21fdc65f8d2712760ce44dd889919aa21fc77394dd217a51643e6948928be04543bd8ae1265126ee4dd94d71f4e243ca4191e1271d537631b8d969f4f243c66a9483271e3e9c977946512aa243ca41938f23ce4874a2f945929221f34a28896e9f4f2bac49d49bb921e520c9c794d728ca3e9c4dd825a9f4f23a47d349bb921e520c9c787f711d226ec693893aa9af243ca4190d1271d531e7fe92e7128d470e47891c2a907243ca41889919aa254ca6380990ff2535aa41c7f91096537451194648df71beca4154dd8ff2212c487895926d2512c47d54d791f6512c1d2804525dd531e425905d298e212c3fc8b23121e51d419688fb0732512c1d2826b1f624bbaa66c58f0031531e9348018a98b30144268c00a97b215c4298c4aa96b0c3400c54978de61bdc00c548ba0ba1f1436051f38e021bf400c4dcd918e411c45849bb901e243c6e6944b06ae1c5c4dd92ef23e600d44738cbf292e517c8e094b49377243c4dd948aa97731244268c52a3e7243c6e683570e2e522a6e6c90f1b9a3354a5d945f12aa20444258335119e47042c2945925fa1a2c65f86cd23e552ee408871712aa5144a5d868b28b210cc8648ae31e72264486f92eea97720441fe884b1ed221fc9b454b59d625162a52c90f289651d466f5497a8ca19ec49d83fd067600c47bb92ef002a5162a45d4652c2e335279dd5811e76377aa44c4e72912516447487f71a4e24eca32890f0062479c977945f291625ba273d0d1121e3c94a4b92ef294a51641c68cbf09ce4a2449d80e1255a52ce7978a4d060d5296a4b862f20a2014c4258f4b101e16647108cf70afe2312a4ec7df267a4f6a057c0e1015d525e47a890f289d524601a948f871a2bac30292fd0166096aa45c6d1146e00d466a547f86664eaa591d05d164651faa41c4472869520637986f728ff417400c832d118d14961a18524822f23c463594850c1a046408b8fc498d723c446f8c6b0b7951f682e88c8a8cb519461e547ba8ee312c42c8d0aa8ef21544268b20a8a317c43689476a8975144a25935aa8ef5194a455475a05e2564a32c84d1881354e31d933a8dcb1b946a9545f984e21346115459982e2134609545197be512ea2583a3289f00c49c741239abe048aa26c1e914b524ee49d8beca897512c5ef83a1178d512e9ad83a125df2f0c4268bbea5b30ccc03b5287a5ce2532934c7f90b1e23128e1c61909aa1832740c1f31d0141a69bd950b25cd3e6e4398fb480db37f4445806c9a5f1fd40a34bf9844a1e325c7d033058a2e3a38ec675267512060fc8ac885230abc104425b8522096c3fb8d2f17f212044748d2720a22f8c4868d3323860f045da8cad13f235ac8f38e9517f50a461488d2f0c4e52d4240863f176a2fe412d87f711d2349c5f18e9314ae27ec85492ee852334bc31394b5090218fc5da863917fe2fe412d87f711d2349c5f18e93190e2b5452b89af149a35cc0708bfb003a30241488f091096382c1cc92d90e3a45627b8c62f1209363638780909aaf18bc6cb448189022fe4697d21d04b514e61058246890317142408717003a523a240cbff21a2096e0188f4b1a5e2fe45da848117fe0e345fe801d18121a0412d944b1012300c5c28b4d17f6382c4b78a5b1ade2f8c6af8d9d1a4e14e44738c0a890334bc1c68bfd17f20074604868104b6202431c8f4b1f362fec605803709022f8a697c25b161b1c6c697469b8ec6024212dc25b2806355a12dcd571802300c605801d18123dc412d895517fe18bc8288bcd00621a6c5f18ac7901e3d0a34dc39b04ba18bca3b8f6713fe4b7446d91ba84b7355c12d8bff0c5e414412d8bff1aae18bc7b88c03181630045e6880f121a0e642cc825d0fc62fec5868b8500622b1c7a1947709762f8c0ea8d8d1ecd096e7b88c011aae42d45e6825b1aae302c85a8bcd0c6600746048c0318022d3456a8f772452236c1cc83b517c607548e191bb2556366212dcc0318163ce46b78f2b04b600c412e8bfb161a2e145da947707421a6c1c94f719ee2355e1c68bfd250e302c0188c0117f22ed46ab92891806167c3a6926920d14bbe8e18caca513))) (q (q (ReplayFast.packedGroup 6 0xeb49f28bc919361e82a31c1b10732518c1bc88e11bee5182a31c8f51a5a51843af814728c61ea265bc181196d54f64718eb90b7954ee1fd9562a1f723c487d411d9df634ec0ee811caa0f03c430d809d243e17ac7798053012201dc2639506aa6f36746784b339666181c33553e58fe6051a64dc76301d1319e64d93e518cd326e64d8922aa5325ac4c389b712ce11cc595552781d617aaa90c0230ede53e2a84c2ed035e01daa80d279177e3c8c61154d790ae535caed539194de4e421f1c7610f460f8c3d05459986a1a0460b4a538b2612cc28044919716026c98f43e3967a12cc25494f886e30dc4608409f87c6027c248812397ee2bac00e8809188e0ed469380311e962d0c46c88dd179230b460e838d203e043461d940b162e251452d80d50245124600e8c6507c62f8424880311e9618cc1cd8bc9185a3074782833901c225bc8f6911b07fa516204fc09f0c6654045fb8491901e0bda04fcc512a1231643a68be10fc654045fb822b07c6311c5d68b3516ea30741c68c3b09220c4c00e8c6500622f241d3809f11fe0cfc19e8fb914a6295c24f849d196a27ec4b38cf51a62261aa8ac35311c954268f3803111d22f84628950117ee08ac1f18c4717920e9c00e8f7718ca307466d8339013d54065759500a4fb49f499955019e965402a83c54d09f1540601883b518a231643a68be10fc60f8c5e483a104ba2804616810d188e0ed462c8c1d19b60e3424892cd22363f7c953cd5f14963b0c65e840b04b52afe07b8abe9e87212c48f4d0183d22a4227ac1f321990f8e40783e283af075ca1d437386961dbc1b9809106fd0f8e8688c590c723d0c7738bf71792014c5f0880f254e38847c68c1d0976340462842e99dce0f040fc846b08ce51e41748077036606bc3a484f507c553fe1cd95b72a7a32c2a7cc843108e15ec29154f78c724444482c63921a22414475936ca9eb289425140ab8136025c30380aa9feb02441bd44d591be16f43e987d509aa3fd2818d0311df553c61da9018a9db29346b98b2ea9d31da43b58090a9bb18bc66954d798e22462a5dc3fd14cd393644888429b571dcc47a90fd0fc2434c62c4cbb997601ac33686710af2006265dc18119752afe21382451b5617ac1bd84af2665109e1be842707011c7e073800b2b591aee2d995f31436146443086a50ce22afc0c1442791c23934999423ba01a109c11d469b8eca1a6a11dc6bb201a1c7c122823b06fe23849ac93328477403412286bb0e3e178c3d3823b0d35529633d9506a26323c45d58629023244c4a81547b8e3e24aaa32c76b11c9517e97390bf00315166302825aa3cb12ec71045b78f4a1ea43b287631bee21cc207817723c901a60cb80690b6d513e343898687cf0c6c1f3535b8b4a4cb2977c6391f4148f60f98018a3072fbc6198c151d622f0278ec39b07422eca6dacbcb17a62f3c7588bb099ab30d460b8bc317e22f6c1d38eb0997f2eec0708c0e9377255456a8ae32116261249dc67b0b4a46a441291ca8dbb18bc486410b8b4a1b7408585fa8c131a04304418791de49040c389790031139eae88dc883a7131c8c1404b8436587a013ccbf1276243c025938f03a6139c4dd94bb004e00c4a018f770c663d2c9778cd511b64144a2f935b2896043412e8f6713fe3ce48dd8ae31e3a24d265fc1d3121e012c9c78ab9876a2806319922883a7243c025938f03a60ed4a2c8027071a32fc2cf868109ce26ec79280311e964bbca2f81e926fd074e487804b271e074c66a893b28b2009c1c68cbf0d02139c7d3945f12de00c497741d39276243c025938f125a074ca32880f2976243c025938f004e0e3465f945909ce26ec7928db51096280443f8881118a2da45d085850d0202a453e8a7b190e23fc3044a018b3e1a0449a8f6915c6321c4f2835b060d074e487804b271e074c674890f00964e3c013884b00a6203c2cc8ab90c7248d446291111161139e487804b271e009c3648a0119aa139c1c68cbf0d9a48f2273c90f14023354025938f137652ec0138f25289e5194273862f109a21648288b6926b6512ca3d949d867208ac6cc8a4b0b3646eaa27c90f00964e3c5008cd50da23d2ca2f4a019402243c0259403271d2806487804b271e1b24500923da46a5192500c90f006a32fc025938f0d963e9ca2f41d3921e012ca274145898e129c0a2404b937623dc48781d319aa26eca5d802727b61f846898f790096536a0e9d4d728ca26eca5d80271096243c01a8cbf0cf6074ca2f86cb11ee23ec9ed949d07320cd42c2858f0e4228e453d8a0108c9074e4dd80271096537447781d32976163c51c894a83a7535ca32890f006a32fc33d89bb2976009c42594e90b0a15cc51c81d328be490419688a1118e204ca5241d38d9217c4303872103a629ec6ce88fb123a0e6491e54e99376009c42594dda93a23da920c70724813aee19a8ebaa9af26ec013890f1d7a512c66f54c5a7564d1a75dc5991d753af62cc8ebca977009ca5d4ebd866a3af2a3ad4bd25cd4cfe93893aa9377243c4dd938f004e51d499f54bd8b32542aa3ac90f13764e3c4a98cd5006a32fca3a80271e4a212c19a94bd088a542ca5385970d921bd439b957128be2b24a6285a51d864bbaa5ec90f13764e3ca3a8599121e0cd44dd938f28ea212c4a98cd5290600640f9844708d60e64013949d11f9) (ReplayFast.packedGroup 6 0x18bc1018a1107160ff419d905100621df46828363043e03544cc89e116ae193c61882ff16c2406c21982fb2b6d193e31788031b5a236446d914919d90bfe8b3918f18924bd462942fb871618bc82880310efa0d8c05a81910442035410f8d3d1b3a00cc4b3868513be247c425885324de0bec17f838f1e722b8c49e864f14961d2c8d1862f13323d2c93c49e187160ff419d877d06c6341469e8203142236745d88b4517b22f4c80d843301ae459cadb82cd0402461464586851392247c42b82308efb0d5c78e917a8b9703441c583fd0b961df461e890b1f7a0e6c5ea881121be4eea485c22b10b742d45ea477d961a03422e5c0d112aa42d475b44f1873a3d72174c08302e103461c58d9d07fa0ba41c684f10b961df442d868b12aa034242dcc3d1e120f049d0477d9b3a13c43b982e9071a0e2c1fe890f0efa1d9c42d895510d91df61c582e9071a36743fb877309e223a43be895510b723a48aa90a907322d5c5ea477d87fa243c1e38a5110da212c448877c8b9713c4174838d11d224b46ce83fd121e0f1c8a78a511096172c3b9886d0ece22443fb877d971e210a2e5cd9d07fa2944425838d0716304c3f8875f0f46087c7de83991e1113c65bf82e985d224b46ce83fd121e1df43e6885b123e03444aa914f16ba2c742cf85cb187a1d7c278477da1a20ba6496838b1b3a0ba43be8c0f1862216c48594bb1775242e4018ee690b7243c3e6885a8efb0ba41c5833b0efa304c60a8803138630447738d81176e327c1ce8abd1a0a305c10f92f48efb167c8bb874b09e30ff42cf868109e20e2c5338a6489e336741fe891f1096357c4018fab0f410ba66ce83fd121e0ba45928c1516ca30cc9ff84f1123e172e426885710b2080c508838b07fa0cec8bb92a90ea21df48c295631cc24de2174c92d07fa0cec3a68a4b193e0ba460785cb1ac2121a42dd24901a1172e1c58dbb04561f8c2e5836685d3327c1c58d9d07fa0d5c2cf82e901a2453c3119051298645bc5e742e98b3e327c508838b07fa243c19d8357078e1f34325862707aa414421694c3285e0ba47de83a7176d1dee3b38e4c84071dec5c48203174a0284051838b10b6341485a8b7d04562e6440191c121be2e345bc890b021a3b5cac0490ba8062eb242dc031073a2de2101c38b07fa0cec10180d521e5080e1c5805900aa01ec03e805700f2080c59095c916fa1dec5c48d9d07fa0cec42d884b14a2247c4a989590cea2eb453b8b951f3a2e342d28a4b0e961d343a78b9d174240dc3fd88ed0df62d8c76a485b87fa367442d8b911a9a2e541c5805900aa01ec03e805700f2080c59095c91d762df2432c7fb26d1216e3218b1b14ed080e47a877b17120e2c6ce83fd06760f1c1018b9114ee16cc4a98a51123a212c33a885b1d6e34bc90b80d506ce087ca3087a90ec2563242dc77b1712080c91d8b90840736741fe8d4d172a080c2d28b8d0ef62e2430c859b07160ff419d90f301aa29c2101c77b17120e2c6ce83fd0676080c5288959172a0e7c6828363043e1ffe06a955e8407212c19d8a4b0ee62ce403e807b00f2016457c805500ae28441c583fd073e341410f820322a239448b38abd10b62aac4ed886519151dee6ce83fd0676242c48f80d10ffe2e944a98a770b3e1dec5cc89e11732167c5258b3900fa01ec03c805915f2015402b8d5f0fde39448b38abd0eb2480442d8967155927863ff8ba50676367448580d112a629dc2cf8a4b0e960ff448f884b0f42125cab047ff9abe1ffc5c8859f13c22e549f0904d80622de24f0c7ff1722167c6ce890b07fa247c03e807b00f2016402a805706764bbc5d689e11ca22af4525874d1732216c4018aaf1b023b9c99c8037171927861c587f71dce52ec5bc47ff9b3a242c06885c50716190c1c68a7712aa2e543ff87f701c23b9c5bc490b8b8a0e2c3458681172a2e444f08ba5071a23a43ff80e116f218f44858dad1731242e1c5904d16fa0e6c5ab47ff8b8a0e3403e807b00f2016402a805707fa0cec1b18367073252ec5bc863d12162c841158b7d0ffe3b9a4f0c38b07fa0cec4f085c921e70e7c1b149e193c22df419d83fd0d0229dc4a98d9d14a2212c47a8b910716357c525956701b60d9c10f877d173234bc87987a8aacf0cec5258d9d14ee254c528807b00f201545089567136a277c0b8820726e5559e19d8a4b00ae0e2c1fe89cd24da55961cf8fbca4db1df493649e19b3a1a0453b895314a201ec03c805514220e2c1fe833b075210cc1b195b71c0a036c2e48171149626dc4f08206aac336746af80d10b9e254c2cf8a76aabf12d431685eb0bde237c33a8f430f4d2c661d383fd0676341410f8e7f252a2d5c0dc921316a22d8447e87df0fca2c645b2555d806a2d6223bc47508ed555e29f853d123d553e19681f916de11ac69694beaa9b01d403886c4a1db12a48765547a16a027aaa0ced71ecd518e8608090a073060c1f94c9b8fca2f82377c7ef193600d497e8e490dde40e297ed0a7013d40e66238c651c26318a64dd51b066621cc81c48afa7921aa445746ef806a326c5fb932129d60e746318bc910161bbc2e292fca643027c5f083a918c5326e1cc803519364c84121809f17c20e8c6315321a8ba0e04696946099370e6401a8c9b18c6027c4059321120d326e0d8803511ea518c11e8245048601dc5f085550aa2)) (q (ReplayFast.packedGroup 6 0x147444f80190f4617743d348b98dfe0bfc0c3889f114200640f992e70a3a24b41c58d9d07fa0cec1cf928519b6166c40b839f06c6035493f87470bd222e433a87a3004e247a4f9cb7f186d22ee5b68b2d18e91cbe068838b186e2f4cae48c308dff0bfc0c3892d01a20e2c1fe833b06ae447432788db11da1bfc6148c2518d22af41b1872f19b51bfe0c3864f11da034401a833b1176315437f8c369177061c32788ed11ba236c88e8035125a0e2c1fe833b1176169466d8c33073e0d8c397c0d513e64b9ca85872f0e6617a24f9c94d1472520c2c8833308b24eac3a248bb8676205c1c58a4b0e9627cc1cf8d05043e156a327c949128e111497342ff830e00d4068820314220e2c6ce83fd06760bfc45d8c5b004e30d45b48b291896193cae4891f1a0a2f6c3428687045a261c324941b0ff6299637d8b229177061c5088893117652f494348bb885a1114adb92e7053e4d5c4a342ff81a20e2c1fe835705fe087c7de8b8f0c9d208e3b08c928c9f0e7c62d42ff830e0bfc22384450032164444f842f900a231217fc187121e0bfca53955b129a227c217864f0bba14743d145dd83e6152c01a88bb11723a043a287470bba3c9a327c7a70a3b23644a542ffa8ea061e01a80d114220e2c1fe833b0a3a0bfc6218c3d164a32140c38c410ec2224c3278843053e0f4c2168b1b2ab5061e642838b07fa0cec06882ff18862e845ea83a906c6341411091af14ca243c28e8c3d164a2c745ae8035155a080c5248a111b3a463c647891f10a627848c28a4b26e6166c2cf85a50b5a208c6088d750066195406e86c9177a529c0c34c8f963a2d741018a1106761a14343898722a2192455e8c3e990b0bfc5d08bd50716034462183a91a0a08848d7851d187a2c745ae803514ca2ab44878203149228446ce83fd0676212c42e8df7123e43640c68685231e261c8c2864907aa4dcc55e8a4b085a4c4441494350d9219625d0c0d105fe310c28e8c3d163a2d7401a8a65155a080c508838b1b3a0ff419d8807066a2e842168447088a56dc70292af02d605b41cf8559208e3414425885d0402247c86c918f19092e8648780d10a3a0bfc61e838b18862c9401a8d9d07fa0cec1ab839f06c603545d0884b123e19d43e68c53896a469c2f64ba1866a201c9b4904715f222849578c1118fa331a592c3fd043e559217fc0d1006a2994556851d1b3a0ff41ab89590cf6313448f884b05fe2c9462d8b8f8ec2224c4218b3d1673201c9b44b259b3a0ff4068803514ca2ab433d891f12b20cec42988551672034401a8a65155a0cec2ac8b8f085a2c925c7c0d1165a2db41018a112b6e38141538169191d0bfe6ce83fd01a200d45328aad0cf6247c425851d12b231345968b6d0406284419d82ff18b6214c59c8559171e10b4adb8e05054e05a40b594aa971f227c4a6870722a22dfe61486ff18a92ce68ed8b259b422ce462a8b2512952ce66d08c551672228488986ff18512ce66d08c5512922c9637f8fda85ff36741fe80d1006a2994556867b123e212c28e8959189a1d8417f88932ab6210458dc579263e1e9a57cc80724352ab661b8959185d299601a80d11b3a0ff448e90ad22292786508918f10422992324c64b226a08049b9451d806a034428e8c37263230ba28ec773149228446ce83fd0676278432489590cf6247c42580271126193c28182ff12924f0c9798fda85ff0cec1fe8a111126193c01a80d1085a476cadb8ff90a3a144c14f82ff11b253e2327c84510820a7c46c8f1907a51926068838b07fa310c324822d2ac919266ce83fd155a247c3428687163a2d7401a820315460cec4c3864f21b21d3c5258649226a0aa4418464f963a36741fe8aad123e1a143438203130e26744c589e31d4e1a040688c4316ba28441c5833b102e0e7c6828363044a1c7c89a92950c9d2ab6068838b188657245ea87731096009c4498aab90264da2532d18507b1278601a877301a20e2c6ce83fd14a224746a58027222a224cae48bd510964da43ef92448dff169455e40d181a2500c01c464f9ea6292a2e5c2d9286e49b217fc6ff128d034617f803981a2193c01c82fba0a2027a01cc5cb05f628446ce83fd121e4bbc47387cd123e212c0138dc51126252421681df2b6e0a7c42188450eda15e401c85230a8652fa327cd5f01a20bec2e5864f1b3a0ff448792ef0f9a247c013940507fa034417d8d5f0b96193c48792ef0f9a367448f884b004e239c5088dc511261bfe4a4842d03be56dc303829f0af22112327cc3b183a0c4c3408e9322e5172e068838b07fa00d404f85cb0dfe307401a8a6722e5172e01a82ff81a2551a17dc0d105f600d404f82ff216a0e3217fc2fb006a034497e42fb85f6034447a838b07fa0cec2e588e705fe35f45e98803073640641b183c11faa32fa31bd3af1c850bfe1fe80d105f6172c977890f05fe18cc3e642ff87160bec1fe80d10b96367448f884b05fe200c80c87a307324a1217fc64f1b3a0ff448f80d105f6172c3b9820307160cec3a5875f0ec61d943b080b10c6e1df469e8d05043e3e9c17f8a4b0b4a336c9118b5517a2309c0dc95ae8c6f18dc3158cdb1495193e1fe80d105f6172c31ec8e71af9172e6ce8d5f121e027c61d880b0b96353c48f884b0c470cd499190a88b9718bc311863d183a1a0428842fb9cde03462e580d11aae) (q (ReplayFast.packedGroup 6 0xff448e854101720b640168203130e03445b6833b0b9619240418a4a817b0344508838b07fa243c19d8357078e063434881950382310c1ea839903f210b47df407f871636741fe8953123a01fc1cf81c080ff36744a98a5107fa24742a080b905b200b41018a11067625ac4c3898b136e27344f182cd1d6e09dc2e58a4b00fe2c74041800b04020f4c1ec843702e1020e05c8d9d14a20b641fe891d0a82080c016898b13c6261c4e6896b136e284419d82311dda558c06081710106070c4f0407f800a01fc0038b5d0462353477680bc859b02e40168d9d12a629441fe891d0a820b64101896b136e3a9c05d8a1106760d5c38b81f913e6172c1b58a4b223e2b2421695b71c0a0804060864b0d2e05c403f919481770b34068890f294202ec75b8d9d07fa2474528884b0172087c2e487ff15f2034448794a10e3d172605d8d9d07fa034448782cd294224742e4871f0fff1a2c74d8bbc8e3f3a6c5db45c99b3a034448782cd29422944013881701760ff448e854101720b64016820314220e2c19d85c5073e0d8c0e0896b1316267c4f18e9b0e3d02ee6ce80d1121e0b34a508a5107fa24742a080b9005a061c101833b178a44546218643212217242e58a4b017200b46ce8a5107fa24742a082d9040625ac4db80d114220d5c1e3901b018205c405d925f09e117261ab827729a50b3606885c9178a1ffc16642e990ba0ba23ffc0d107fa367405c821f045631341c5833b1cfe30641d387ff06c50b3606885c9178a0e742e480d1178a0e2c1fe833b06c6038494a908716da1c5c05c802d040628446ce901b086656dc10082cd164a247c59489870d2e27344b3864b04621d445254b299b3a0ff419d80d10b920e2c5e2836301c23064592891f0cea03543428c370b664eb2592cebd17b9172638b838b1b3a0ff44a9891d13e60e7c0e0836b8676080c05c802d1b3a0ff448e8a510a82172c525859b05b2262c4f1871714220e2c1b185c90d2e2c74325800716a20dacab149f3817236744a98a5105b20ff448e8541005a080c508838b0676572421983a91c0a0d8c0e09335164a17244f94b1d8172367452882d907fa24742a0802d04061924a27451d8196185a235c5912baa44fc2c086751e862312103c02b0d26172428e89868173061c06883fd07163ef405c8207121e52641cc83c707360e745ee8bc5066a07e423594ad163a077caea4b1d978a07e419a846b0f8a3ec258cc63b02b906760fc819d16dd27ce3258696840f0d5c4a994ea833b164482388cd209e34b474f40b987160cec1fe836700563ef41018a111b3a294448e8541033a081c3b980b9163225ac99a89b7133e2c741d58a4b10420f4c1ec81c3016a27cc0b84b1d840636741fe891d14a215041c5833b06ce00ac1038773033a2c6499a80b9030e03445088b1d18c52c966ce8a5114220cec58eca4b08662084adb4b1987160ff47de839f1b3a034419d8a11233a061c2198c6281730e2c19d83fd06ce367448e819d14a23ef41018a110b9202e458c82d1233a0f640e1864b02e226d44ce8b1c963302e42e4819d0a8200ac4b5899f1639081e1c5833b07fa0d9c6ce891d033a00ac7de82070b9202e458c8b1d873a039a58ccd9d07fa24745288541030e080c508833b1336267c4d8896b25560b448ce8c5107b210dc3258170840f0e2c19d83fd06ce367448e819d14a215040158fbd01a2080c52582070756035c5b68c4d1ea647f2103c33b1b3a2944013881707160ff41b38fbd01a20d5c10394db189927ce1aa80e6840f36741fe891d033a29442a0802b0406284419d92ab255225ac4c589b7133e278c38f95630d02081a45cc7170d2d0ba63b09460840f367467883fd123a2944508833b0b92036c5258171038656dc70282e9040d19266ce83fd123a1a1c52885410406284419d86491171278693795b69173172c525473391da228c32742ff840636741fe8a51123a1a1c17f84ea8a3b48ac525436b9b3a29442e2885507fa3bb448e86750a821c5c101838b067634f4682836303821a5c06a84eb231e17a44e6863105fe001c5a08b1904610bfe2a0820314220ff419d81ef0c92292a0f7c75d10aa27820c3c36b03de36741fe82ff1096247c33a8187006a03444878357078e1ccc37a92e711421114196851d119a22e41cc8f7b186e169461448b988ca51e415e473386d636741fe82ff1096247c33a9347030d153ea53854e86d707bc6ce83fd05fe212c48f8675030e24b466d86f5294e0dac2a7c89f247a3a7a1b5c187125a07bc88e8cda83df0cec17f8a4b030e36741fe884b123e07bc01a890f06d6153c9ff88ed0c9d1bfe476894d2b4e16445b1454f8eaa1d34a2c885d18261a04618436b86760bfc52581871b3a0ff4425891f0cea0dac9a392e70a3a153c31687488bbb1d34611454f87ba07dc6fb8f248a3b4b9c222854f11821ccc39b81bb00ee4bfc2f483e7a7ea03c21b5c18706d64be4973436b830e0cec17f8d9d07fa212c48f8f8503df19d44498899113e228445a92e700321d140f78df728350bfe0c3803501a20cec17f86ff1132147462a89f3157a00d461b889f0b3e30641b583e71b81147637f889f1142006422381870a3a370445c451d8dfe227c450801911320bfc40b818707160ff4487833b06ae506c0f9851d043e3ef41cc846b066a447a28ec8a125ce) (ReplayFast.packedGroup 6 0x17262b58b47171115ae3458f5f29f510a68b280a3014e080c5ca8955175a29dc44c82dd0cf62e148aa80030782296c53d872316f23dfc3648fa91719080e3fb80a101463b9c6ab8b791712038409c89a91abe080c1838b850c0a2e421b5c07d00f601e402c8055109651dc3af87f10f45093e1278aeb1749093e02b807d00b201ec02a807906d62ea42148b210fce15ac4a98959175a2e547648b790766093ca0583788ad7015c02c807900f601f402a8429224a2c82214c36b175210a43f78e83237d10a63af895312b22eb45ca88ed11321fbc67686fb0fa61e94a6486ff09b22d2c973436b86d6035405080a30ad610841bc83b316f204e44d48d5f1e522e643af8429172217245c488fd0b3e1f7c8f445c981f208eca3d456b873210841bc436b8ad625841b5456b8ad63bac5d4456b92c22de41d6805700fa016403d805500f2254c4ac8bad172a1bec82e948d2aea41e43f782ff9e522c82127c1f90c76164c89f87472a9e4b9a052c3290ff2029412782ff15d623dc5d2455f87460a1a17fc55f05fe2e922afc7f906520294127876704ee1f9c5cc885d24fa407c0c2946706d7191c5bc42ff95d60292127cba9159a2e944ac895305fd029612780a51d522e62052c0a517020ca45d485c90ff21d9c13b903325c61e5a052c89117020ca45d487f90ece01f403d807900b2015402b83d91642157c1b5856b014a094481985c991d223b45d2905f175915ae4e98203170a103c64b455f80ae016403c807b00fa01543fc83d916420ca45d488dd1bf240cc673848b04a20d4c0528b850006274a1b5c05700b201e403d807d00aa1fe41ec8b2111222e041948ba90ece0dac12880a513a629241018b8507e6339c0b285031086425c2af817b11da23c45c88bad171a169436d86588abf425c0bd8834814b08ac05280a107360a02235d04d17490dae02b805900f201ec03e80550ff20f645908329175209dc81988e911da2e945d6911f0fce340a127c76704ee2cf41b5824f05de39321ecc85d0ef50dae13b8b3d0ff21cb43cf877a86531fe43b3889110be21044628543062f35c485942ff975a1ccc5ca42fb894e17aa17bc1f3064d06163b0818485d34ccc549426da462095c6f0856b098108863b39306840f157c39241ef83e61cf494888ca82470ecc5b740d185760fca05ec3b11c1102ee9f783f281734f24599409f80ee4eac6e3401b803618e417d401b813e006c828408398ce364a00dc633013e006c632863f1792189c66d8c1d188e020c62880b917ee4f8452692fd19b631643a68f308173027c1df801b1e0a2f2466d8c2d183a311c97e8c59071a1d3461d911b1efe3b0c52d8c0b1abe292c2058cbc8107027c091835710160bdc7c68c4701064bf442e8c590c6636dc1c68a548107202c311400387fa243c19d83571b3a0e2c06881870172087c03f8c6301062f8499094d32b920d8c62880d5000625d405e400387160ff419d818700fe020c990836301aa03446318be12b92314405c822123a20d5c48794d316ea00b410f82031b3a357c00180bb130e44d452581ef123e1a0405e41ef83de4cd205dc64326420d8c06a95570d0a557c60e83130b9d000e1c583fd0676061c03f808326420d8c06a80d118c62f84ae48c5106ae243ca6980b9043e367461d80030176247c34980bdaabe307205dc85305d2317a001c18700fe0e2c0688c6301062f84ae48c5118764f941fe833b26420d8c06a80b9044247441ab890f29a62dd4016821f0406367475380bb123e212c0018c1d133218643d18c2d0e965352001c02d13162abc7538221232a036c5258003006502ee05c802d0716061c068807f18c6020c5f091d1040625ac4db898b13c63a9cae48c5118764f941ab890f29a61c5c1fe833b26420d8c1108b7514221a5c8ca80db149600cc103875718be558c62c885d02e206dc591408384da02f413b818701a201fc63180b9005a080c5088d9d07fa243c19d8c4729323534528891d05b215044b585cb136e292c05d808300160804a65426d830e01fc0688c6306ae53ac0c3807f01a2318c05c821f071636746dd83fd06760d8c06a83351d76204c536884b2c5e247c5e4867501c23074aaf862d18a217bcaa5849720ba4f3462c42279d7634b40dcc62d267502f60c3807f01a228441c583fd121e0cec05e9499066a089c1b181b903222f2413683d4844f061c03f80d118c60d5ca7540bd830e01fc0688c63071636741fe8357123a53ac0e040bb9b3a0ff448e80b9142256dc70282010c96020a03fc18701a2243c05d807f017a526411380d103f22f745648187078e0bfc18b8a3321850bfe0688bdd059b0ef41944227921e061c06880bd293201fc05d80b9005a087c1018a4914220e2c6ce83fd067608ac11382cd07320d8c06a901b08660644adb8c4d03f22db42cc95d50c762014235933b2abe1b2433a891f1096233c19683331502546c37b8c37193e194473d853526690b360688187017202ec03f890f017a52641158c4d03f20e2c6ce83fd06760e6c1b180d516321664aea863b100a11ac99d954f03ba2a0205ec0d100fe2db405d80b9005a080c5088d9d07fa294448e82d90a8202f421995b704020b3413b822b266a208405c802d1b3a29441fe891d0a820b641018ea7030e0344487833b06ae0bfc52594d3232a22e2166cd9d14a2))))) (q (q (q (ReplayFast.packedGroup 6 0x15d45b685cd16ba255c47b857516da17345ae803516ea255c020803d0da217fc7698b61007e297c6608dc916d221743b081470fca2d1495b90ad169117362e68e4916e117362ba8b6d006a2dd42f8803f0082254c2e68b5111ee2ad43f287e114be2d145b08cc11b922da4325c85d1d75173601a8b750aea2db44a9923b1da62d822bac1470f5615d4773838d0dba0e6471380d5007e00ec01e804116822c1c09a88d514b2269a2e4c38d0d3a18bc2cc8ac519ed15d63d5838d006a2dd40a3803f00822d74368857514be298c6b78cc11fc22b8c6e48b69003a2dc486f895516823774216803516ea00fc01e804120e64acc5a486bb04b515d601a8b7516ba1b4401e80410bfd051e0a3880f16d915ae5b0803b102249345a241478f5623d40a38b590b4a1f7c01f803d00824b3447e874d16c2201c1d18b4488d71d943b1952687131fcc3af88f1099e375c3ec84f71c96082c2ba85bd22f10dae1a18d7686531fe4729830d1b41092e22288db28a5029e02a8d7323aa043c6aa8b9b12720c141c4925281473c2c5f540a185860aec0be81730a2e01da03ec85f003a34245f989251ae2217c00e8595011a313403e8bdd10264cf2046c761273501f6115807d003a173460c8e4900f2167c2088c0706760fdc79789f107360d8203ec01d0e9a1d3c62a832918b501ee900810f29d901e600e8c3680b34bbc4a589470896227c7d940578d26452a014c055005248bc027405580aa2e9402b805917220e3404690b516f9016603e807b171a01e405180a70b4a01645ca856b0e5101f602a846a80f702345be80551ac22e9203cc055174a0dac02a8ba5011a2df41df881100b22e544aa90191759016602a8ba5011a33a45be4057811a2df402a90a7174901560468b7d00fa01ec03c805900aa015c050864b1642092c3ef87e1173a17243998bad113223b46bd8da1066a503c82787c48f3f23b43cf424b849623f2405c469119a07cc40549f3885a36824f0c4cf2261192e2e48733011a2df432587a51759266630d84b5234e3bca325cb950c9617224b0c80709d321bc99e8fef09d1192e0468b7d100e25645d4864b066a21bcb1984e89173165ca0848358b22413c39f480b8b2200623ffc6af24ed02862e480a1172a1ccc5d6808d16fa1e9640985991ff64b9c5368ebb066a227c00c81f31d0234b43a240a18e6629dc125808d16fa25645d482ff1b4a0b340508b808f3f531c7fe889f28bd1dee8d392148e7b2034121837911c2388c9994733811a2df44ab8953172a2ea4021cebb008621d46b8471f90fe29b2056c41111ba02b48fd89248dff20349de465f82ee01da050c0a116f1192e4ac8ba90c4721bc49145c9849623ea2b5c6cb0da229da125c24b073e2e0217fc42118fe3842125c24b074a2de2125c08d00262df2101c8071bd102be9a2933a814b1b24aea408d814a2e9403c807b00ae01f402a8059011a324472840a5814a0daa050c0a101462e242cf8677015d02960528b8100f201ec02b807d00aa01640468e510142028c0188f4b16f20e6c5c6810d04ba5502052c08d076a028c053880f1b2a00c47a5922929e22e545bc8b8d0c662eb4368838d193e2554394408d84062e04046805700fa016403d805500f2029468582770ad62e942e48b210c462ea417f820f04951726101856b174a023446e88e104ee1fbc2e4820f236a091c3cf82e725da136446745c984062e0417f85c91751093e25385e484072bac5d2824f040623f2324c8990c9d093e04682770fbe49f2101c3a3049e2e92046c05700b201e403d807d00aa0234590856b174a080c9828b808407080c5d4805700b201e403d807d00aa0234590856b174a3ca4724842107320eb471a8b7901ee03cc9a584528407015c02c807900f601f402a808d164215ac5d287e70406087c0528d0b1eaa2a344bb83a323b915ae05080a3049e43445ca86491352478490e8b79171204e4070856a8c93357c00e8ba91e96478490e8b8d16f22e242ce93e10ad72bac5c0424f87322e9c1d08b78811b080c3af8277011a15ac5d2864911da093a324c277040602343f9875f0c7f43a43ec889d1fd5172eacc82468ad71fcc3af88e90cbe1f6404b8fea811b1d7c04688e911da2e94127cbad074623ec4a9939b175102362678b8d0fe6080c3af8277049e2e94868801d15d62e545d4921d171202343ea918d04161e7c26c8b0b048d0236345859d0ebe21fc44c8bad12aa0232214c3a91a25093e3af8203203e1fcc13b824f175221bc3d084d909b610a45c083a90ad601dc17388ce8ad701c4123820b1c562eb447d807112ae2e540fb900b267510a6437934d1249093e3af8203203e13243f985c91702091411e807701da15ac1cc91068407015c03e805900f6015403c80a51a16093c5c08203174a10a45d486230b962e622e4c05700fa016403d805500f20294685862317320ea42e44623875208ac3f38eff1bb647722e5c203174a093c5c083a908522ea42e4c7ef0ebe15ae7098b9511f616644a98bad11da226437d8b4b157510a61278b8104062e9417fc3a900ae01f402c807b00aa01e474b82fe8407080c1b5c01d1751080e12780a51702015c03e805900f6015403c8d0b06d610a41018b950ad648745c4420380ae01f402c807b00aa01e40528d0b06d6080c2148399074e2de42e48a731729) (ReplayFast.packedGroup 6 0x369401dc03b00822db41e78e0d168100ee0208b6d007e2d1401d8b7512a6255c5b8804316b915d619a87fb28890f3e01f8b4500762dd40208b6d000a2d941e7895312ae2dc45ae83351c4a35c443a88b8879f00fc5a2804116da15d447d4285899e188427f403f807e1f7c0208b6d0fce2d84142800516ca1d7c01d8b75203e23ec4a9895716e22d744378d710b3224ac46783332015031e3af927d018d0a1602083a316d9031e80f95c128cd00fe0208b6d074600f602088fd16d900ee1428b55000a2d9401d80c716c100ee0208b6d00763b345a2403b850a2d545a8804116da00145b2803f007600f43258b49022e2d041cf83ce8dbb133c4008c6b18ed192e1428b55000a2d94267880118d6192c5ae86f518ed192e0028b65050a2d540208b6d022e2d041d293cb0ad7384c5b841179002133c3148116850b2d440208b6d050a157e1d2839f0746157c5a042858be22ad45318fe1000a2d9401f803d13e60e520a3d2e7286901062b58b5d008235cc0a3828516a915ae0028b651aae051c0208d73156a2d42020c00516ca1ff4474803b007a269c0208ce91b2a3dc47738b4516922d445a0839b24d50106526800516ca1ff45ae8041006a53c45ac8b49243a2d4447f91e1168101060028b650ffa23a40208d27169101060a38b5516ba2dd4368800516ca1ff447480410ad62d448e98a631fc21b74483456b800a48745b24285807a01042ff8b170da255745ba4147800a479c5b24005828e00145aa82850ad62d843f18d61168915ae0028b552372051a1e7c339079d0a160028b55028e0a143a691b916c10a160a3800516aa578c54b89770c960a143838b450ad6493c1d390bd16811c1e14295e3152e3f840a3800516aa373c36ec39915950a160028b55028e35845a495e3152e2d140028b55028e3a945a08fe112ee00fc01d803d07420a12325ca971fc225dc0028b55028e23ac01f803b007a192c5a48719168a1b74142c285043e0e4c1a0903b04b51b760028b55028e23ac1cc8d448c972a5c7f0800516aa051c4758acb07320e6c8158b448aeb0e7c0098b48828f051c5b6455d9fc204fa0a3c00516aa051c5ba88ef0aba15d42e6d2fb248115d60028b55028e2dd4477894a8abb00145aa814716ea23bc51c870719950b4e4778893221e28e44a44147828e2d041d28f0316ba0b4c1d2855d16c200fc01e80410c962da46e48a971fc24acc7b38b4d205a2d222aec03f00821f846f08a971fc215720a3c14716ba3c0c1cf83a30abf2d240098b4485a735fc5a241478f5600fc01e80410b32051c3ef87e50fc22d145b080510abe15d41ca8a031e7233045718dc916d221741f588c505a62dc22bac42d0901157e1cc839f195e2d220a3c03f007a051c50192b3169a15741cc839f07462d245a2840b1c51157601e803f1a063d9c5b888ad1691051e01f803b0082275c6608dc91bc21f045b48b6110fe217446588c5063e201c2af8b44811b166440292c481030ec439e8009900e090ca0588712141001e30d8a70800b15d45ac85a5007a010400387290c02296c6af800516ea4bbc5ae81471cc6500c5a08b5111fe53c45a440078aea2d642d292430b9a2db43f08b610aea2d643f28b45000e21745b488710b4a296c55e833700120ce45a4400984860ec49ae4007800e2dc42e687e116c21f945a2800516ea15d45ac814700122d446f6921b0e96090c5a480810b4a490a040c57516b2169489b8a5a801317c455a868114b6357c78a84970f52090c5a48e9500062d045a69369066a110c166889f18fa3dd2003c5cd0fc22d843f28b45000a2dd40a385f1007e0104437892327361d2c46c800716a22ad452f8cc10f8621fc4a391b11292231ca0785732969001e90d8241201900162e6857516b216940a3803f007a010436d860114b6297c6af8d9d198237245b4800516da1f943f08b4516c21d8442e92b71f6a2d245a88007011a2dc2003c9530d0223ec183835f12390016020803f0aea2d642d2803d0db6180452f8cc11b92296c5248d9d01020024003800515e21b745ae801d16e2255433d86510ca61ccc82a891d10b2215c0c9855c8e6715d45ac85a5007a010436d860114be330436e8b5d003a2dc401f8dc914b629246ce8af105b51b76020803f0aea2d642d2803d0db6180452f8cc10e661b743e14733808200fc2ba8b590b4a00f436d860114be33046e48b690b9a051c43f873316c21f8c6748b448e671d8442e9189118a164498f88408dbb010401f857516b2169401e86db0c02297c6608dc916d2298c7f0814711a61d345b0885d1dce2d041c98399073a0e844838b4912ca2d122e6c57516b216940a3803f007a2bc402085cd16da1b745b887290c02296c52f8d9d149233046f087bf0f822d843a5875510fe2da442e873316ea0b6c5118b5c85b701544aa867b20aa2474328865305b614d40c993348e674bbc5ae88410cf650fa394c6db0d96006c9778b5c8dbb173400e8b6c8b9b15d45ac85a5028e17c42e68b51156a421452d87550e9a357c5b48b610dba0fac5b846dd8d021aee5158f148b9b23dc2e68b5d12b21aea2e6c8f70aea2d642d2803f007a01042e68b750db6254c3008b7114be1ac45218cc11b922da235dcda516e117363d285cd168a3b245a045cd83f218c4aea859903724b9c83493ab088a06ea2bac03516ea)) (q (ReplayFast.packedGroup 6 0xec00983b3099e131c26584e50c1607d403b813b0c225644091895c827704ecaa182390701182e47a949907661dda272c3b30e22182c0f881df02ba118c07992d8864b0ecc2729241088a24fc0fa8077064a119249fd241088a0ecc23349079de20922272c8ef0c52058e7db8979120d058601e862902c207c40b184e51f6e241e265864a89cb07d403b83b324820c94222846482c70e0c47a9499120d058601e8629076624fc26584e502c2058c08c80f3003201dc192846c927f0e0c01e8629076623d448394991f6e4e2492049078fbe00ec47c46158c2a01da45cc8f50f9f526466f47778eee1f26074954302b91f063148e77099e2b7ca42876b2a851c761c188f5006a526438e4777a0ca337a38ec03b11f5114e31490350c1e04ec1bd43839c92108401e91ff0e39087610880e90ec6092201ec03b0026087401a83830eee108401e84528eef00ec37a88fa8e5300d41d9840b0696362c2218729211e07c4010943b0eeb03a41bd4741981e1b2c608472988164f02243c48717bd1bd601d821d00260ecc37a872911fa201406393110fca2f7c399ce1317a91ca61d98e3704391bd671b902f11fa3ca49eb848792b22f521c1c013076618d407b838306fa121ca0584b10bd6237c0789395041638ac2afd3db11f908762af821d00761bd2383c8d50da234746ee46f59c921c622afc21d007623d437a87070abe1c7600984539cea427c229471991ea157a14dc005060a3f9c14d470791ea10842af46f580760ecc47a863501ee0e0c71a855fa93223ea1b6c635090d0b265708d9d11f224749eb421d87661c1c01e87190b261c742af86f5227e151c2aa863b03f251bc3a380750e52231427b88ab25a61c540ae821d1122123c86d8023274d08761b6837705920ab426487c90f9e0874074472980763dea38ec3b30dea00f438c859303f218ec3a3913f0aaa1abc03a8707002623d42058467088200642c09269118a23cc402840b07664a7c1248fa321611c6631d940b090e1c1c0fc83b30b324cec2af954d0696519a383d5d507661bb437880190deb18ec0fc85992a9e4cea243c38325a10bee31d81f90e3900f631d803c80770e8c01d4123847203a2057d33311c618d417d403b80264e0c01d80af17aa048c31a8629179e49549ba83370d1623dc3ef871924fa212c5ec93db0dea472a091c013270600ec0578bd507062f3c0918be1006a2f4c243936717be1c1c47b8719a66623843ef927d207a4f6a383c677066e212c82a91cb15aa321c2e788f70eee1f7c5eb927d17b21bd63aa885d17b5048e0098383179e4ccc470812315c2367447b87df24fa4f6c25487a110964d7c9da8bde82470d2c5e68ddf21922f443649034815f4ccc1a588e300260ecc0fc863b07062f3c05783f72816107c210836d17be05748ad86f517c2048c5e9869f2749048e1a58bcd06aa2b3c6aa812321911bd646e92a5263a2a3a057c59906960ecc057855f8c7607e499d937b2a9e119c01f92e7295a077c38a4383a666238c17dc0f705f5048e36486db206a2f42057c1232665029e4258503108900fe2cc937b2a9e525a01ec1f9076602ba01dc013270600f437a838300762f7c1d983790472004c84f807710ea249201dc38300261bd49c1803d00761c643838a5b15c223dc3ef803f014e2f4a01fc013179e157c01f40a780260ecc0538bd10ed64e0ca89820b1c562f845978385163d029e3b588f1099e38543ec403f80262f5c38c876b006a2f8401f8919159e029c2dc8e76814f00145e78b0517a2495437280a70d921b44aea8bd4807f2f5c5e780270f021dd401f8a1b24aa2f341a096288e0f1c643b5801317ae2f3c0928d9d0e0e1ca448c8027260e286c92a893f17991ca62af8bce8e33004c5eb8ed317b11c1e02a8005179e2c143048bd28707004c9c1803d07660e0c1bd41238c76048c2cc937b065a53621c1c0e901aa004c37a8bd7270600f401d8bcf076623d41bc8f110492449c173870717b21da42648719006a32245f08bdb0e9e43540918adf1c922f545e88bdf2896458c1c186668e3300145eb8bcf160a2f4c2438719149a35cc47b87df25da23c4476812317a2446c87e9427014d1c662438bd3179e0c1c2e88bdf0cea4372383cbd727063b4a37ac013270600f41d9837906f608f412280e928ce054e3b1901e808313dc0a984fa807b004c01d840b179a0d0401e940b002610845ef840b179a107c1fb88f500822b545678d551bee23dc3ef84b306821e843a589e5090e165401a88c517c221fc63c404189662f3c48d891d109619d4345942f117a2f549f281f90b2618ecaf2874109ee1bacaa9403d802610845ef940b07ee0ecc01e8bdb008223da2afc6750d162f540c5c1f91aa501063ef93db1122165443088c4807f08849ed403d97ae3bb43a788f715aa4f6c4f2859b24aa39dc5d5938b160500ee00983b323fe18d407b959d25a22f4471a837d179a0fdc176940b17be0d040c584b117a617ac2f785a511be03c433a85550a8e08f448e918117ae496456a400580822db42af803d168a00fc5ae803b0c5a00145b28335044f1664536905d03e6089c2b5c7350e8d00fe0208b6d007e15aa01ec03d0fbe01045b6803f16e200ec0028b650fce2d843af8ded1f3637dc37a8e1316b91bd601d862d27564f72325d4a700310f3e99993ce807f) (q (ReplayFast.packedGroup 6 0x7c44aa8c21187e4efc5de810d07421c6c3199229187a0ed40b08bea83e323ac4748233004a020c6158bc7021a0e8447488eb046600940418c5704ba236c38d8633158e313c5fa8161a37620f2012c8eb11d208cc473801b11b600740f89051004a315ca738c5d17be1d5412e871b158e313c5fa87e323764b02012c04b11ce23a4475802502c207c4828801b12aa30845ea93bf0f2a2a5c7f088bb12622aec560c03117792aee08683a1072922ee3ca8cc115ca23a4475802502c2012c473801b12aa31041e18c3f04664f2419986a5243224f46c2842d04b64d540c0840d2b111e5602588e70036255447488eb004a05840f8905117aa30fc11987950fc60dae38d8c3c800b00141b5405580aa22ea55cc05526692ad602a9160955f001402a95288c13001402a8608951f0014a4e49bb800a01544dd4a8180aa00145ad458780aa161a53bc055000a3e62539c0051b311c3600280550e190a5e00282968acb001402a856494b30154002900294ab0154002903e8067015400280328f67001402a87b29467001402a8eaa945701540028d069437001402a92da93e70154560486980aa001443449eb80aa00145a946e9800a015437444eb80aa13aa204c0550811275e0028eca934f00148b84017800a005a34cc0550d31268602a8005296d101e02a840693270014687498f800a27aa373c055000a1b9a4c5c055000a3b92218c055000a10c24c4c00500aa46124c3c0051ea52616002805525c125e602a8005224125de02a8e9092db01549ea496b80aa4f4a2b3c00500aa159a4b4c00500aa44a24b3c0052269259600280551e25258e002805519050b5602a800505a924fe02a8bae921b001402a8f36920f015477e48b9800a4692408c00523291f5e02a800524251f3e02a800522751f260028055225d1dde00280551d891a5e02a86968eeb001402a8f4c8e3b001474c464b800a36e2008c0050021184e00289688c1700144b145c980aa00144d04543800a01546f7452b800a259a272c0051915124e002805518e5114e002805513250f9602a8005131d0f06002805512d90ee6002805513110226002805501110e2602a896a870701544c5406380aa018a192c055130d0b8602a8c8c85a7015475342c9800a45b2125c0551d6508e602a80051309086e00280551cf5084602a8cc8804b23ac474823311b607c42f285e928da009410d890d076a0f043bf402591d623a411988db03e217942f4958d28da0094177903b00621dfa0f8c8eb11d218cc119404b91d623a411988dd11b623640f881611c4e587c317821128da5634025802505e20bbc17283ed2c3e0ee48c98cd1094e060a025c8eb11d208cc0f8961f02c20844a36862f1c4e012c7c1421183e207ee47588e903f620442e441fb806223ac47482332c3e058446d956d1dd2014c71041f191d623a411986330422239c46e88db03f608e4059825b27de07c42f48cbb0efe203c86f41f183e223ac47482330c6608440fd88e7047202cc12d93ef11ba32dcaf4843f0032236490c95f8847323ac47490b50465084646d86a51b8d07ee47488eb157208ca0f8c8eb11d208cc3198ac70062203c47588e9046618cc3eb807100ea239c46e833320a2014c059825b27de32dc0fd8f3d0032163c73988cc82c7203c1da88e70036237446c901f2b823a24a058077127225140d493e682c31a7411941538816442a09ec63b26a504ee2d286db0291048e1a08c068233204c27b403f98c6301c62a8c4d0e9a3cb201ec7690ed6046a00fc3b3007a007c01dc1f90c5200fc99d401f807a18a48ff803b002623d41c1871d0d7a007ca05841f023212cc1c4812311f2526498882d311de16544028df7203e13dc2ab84931cb9048e00f940b002600ec01e91ff07061c7420f811909661af431487df0b2a37dc396901f09ee155c3b184cb0a5504661fb87cd0c5223d42ca855f099e1fe411087c109ee237c24b902523ea5264164887f20ba046430786c9126a43f4aa2401f807a0ecc09d801f098e057200fc3b3027625741c0801f024600f43148613027a054c0aed33306f1054e25284f90a860f941bc413b824601d400983b3027609240a98143a6661dd209dc01f007a0e0c01d8013069a08f4106820b042204ec85193db11ea050ca4c88f8828755f4920413b847a007c01e8629027623bc0b1413b8706007c01e803b00260ecc85888f11171007e091871d070600f401d8013076623d446d88e30b7a0de411e813b003e07c422984cf02961f3a00fc20d00e6050c0a584470232442c00f81e082973fe43254143841623d4a4c81431172133ca2441438c52046430784cf19bd04ee2de820b11b6237c0a581430276077c233414b91b6237c0f8813b0287092c920413b8e2252c445c4123807a0ecc09188e30b7a0de411c946682471c7401e8629076605841928123027605740f887112222050c0a595910c25057609d8123007a1c7419286290766182c0ae861301e623744ae807705ce0b8411c84630f92077c01084e50e21182e09d8123007a1c740b08325070647fc35e862900260ecc08c8711222215cc2c0813d09ee0e043058077120e06d483284a90195182e1d9838105ce5072272c3f3295904ee091838311ea00f419294990c5200ec00983b3206a540c1bc9467048a337a091c03d0e3a058419283830c52) (ReplayFast.packedGroup 6 0x8ac6f9840314e5040600e829b04660404b228161003a31144748c570b4a0ce47bf8a5b1abe23fc60d871b228a313a14dc8e702c2006c1e186bb0c660a6c4aa8ac08537239c01286b90466169400d8dbd02020ce4475816122360c0c8cc86bb11ea1ed41b589d10222043c29a830508a614ac3ac829b158114d65718ae113ca367452491670eb2246448e86510a561014201853506490dae08088e711d600940b0911b0d720ce400d82330b4a46643da83c306d60e6c42d85a50672239c00d88dd1386096c3ab8a4b13ce27945708a4715aa2bf23abc5a511ce23ac01281612236006c3ab8a5b15c2240c30047578b4a239c01288eb02c2446c00d88dd1b3a292448e865307ee059452e83ef15c610b479c8d6f0f6d0dae08088e711d600940b0911b0d720ce400d82330b4a46643da835711ba0dac4e1825b0f7236741c58a491496424482a891d294a556432986510a6a0fdc169816514ba0fbc571842d0ead1ee64ff8a5b15c20e4c30087b915a50dae08081610d720ce411985a5078623a41b5874d149641444ff93bf07250dae0b0836a8f6b1aec35c83c3020208cc2d28339004a058446d88d90cea436433d85e90bca2ef407a84970f6a30f442e920f096e53e407582b9857201da3dac74d1e5e41444858a8313fa2f5235dc6b9020208cc19c88e7004a23ac0b0911b003604341ce87b50d7524163a6932c8f6b04041ce810d078608cc2d2833911ce23ac01281612236006c47489550bf6298c7f08393216a4efa35dc5a50bf6287c52d8a6314963f843da83928d73040411985a511ce009447581612236006c47488dd187e19ec4e1895504b61ae45938e6c8d7323a40188bc087870584012801d0f9a040411985a506720d5c47388eb2236006c474880f00620dc44e1895504b61ae48cc829b0e9a0f0c4b78c13182e20dc1f1c85d07c50f0e0b08025003a1f34473801b052e2edc5e186bb177d0a6e4aa85a522d2292c4f2843b14b629ec5708f7f053508ce08088e7004a00744758161223608cc3e68c0f077725bc0188bba8467040400e80251872058461788e7003625544748c3311d6446c319871b18621d3401890510efa2eec5e98a8f04ba44149554101804a04045f483b5140205840128101185e303c00e87cd11d6327c5f483b511ce006c61c895511d230cc88d803102c62eec6188f230e9a5132080c905076a239c01288eb02c2446c00d88f5006248a43198101077608cc49a8a1f15c22744086860920a50eee0808161004a00741da92290c661f3401885a511ce006c46e8c45178e04347bf8d2b14b635bcaa48a4915c6102c52e423382020584012801d076a48a431987cd11ce23ac88d801b04660fdc205891d2c86096a119c23310fe04041da92290c66239c47488dd11b225141bc80d507860eec8e2884b1556241e7888842877704041da92290c6600c42d2816118222edc48383ba8787009c8e28d9a846704040b08025003a0ed491486330f9a00c440785a511ce23ac88d801b11d2237446c901f20ca5704a058077128a46f40768467095210b43968d2b29ce058c8294101901e0ed42d2801d02c2239c00d88e911ba2364119901f20ca5704080940b00ee251407684a90e5a539c4aa83c284670584012801d076a48a431987cd0062169447388eb223623a45648c57188a2f1c60d8233158a3dfa564c161004a00743e683b511ce23ac88d801b11d225548a78c3f177a30f47918ac58e9a4a9c52d410182c2009400e83b5245218cc3e68031101e239c475911b0036237446c9517203e4194ae0940b00ee25148de80ed01aa068c23384a9085a1cb449e941515c64fcc6438955020127ce2958452920f19ec473802511d6058488d88d91b3a292432885031c3e2102482c8e7004a007447581612236006c4748bf517d62fbc96a867b0b4a00c45d9810d1efe296c6b78a1f1a5636f45248a7d111a10ec1e086510152291494e47579ade3ce43ac875709ca043c3dbc7b70c0117768318c1483e317746124161803a00c40b0827711d623a40298639101e16648628e2103e233dc2be84610e8d05860b0890519d22f3a482c025120a33a45e94905a512058401288e7003623ac6748bcb17a22f7ca17803700622ec245dc0fd18f520f65348ad515c6194c32890c913e51e5627282d28467007462741fb87ca0b4a0b0c71b02c218bc5634161806205849d5862f20a20ccc02981f1901e166471090270afe2412094c8eb18462f9c5dc839d0e9a23ac00e8c2b11ce006c8288bd104ba08ac3f18a8f02525144489897282c318bc47588e911b6179424b8161184a308c5f3803120a22ee45e8825d04561f8c09489fc82c300c446d862f0bd21dfc47488e7003603540b085a50106414402981f117de2c24af38bed17662f2c08683a104ba1f8c0fd8fe107260e541a18345087610e448392cc83e31694473801b11d21df41198bc1021a07c45318b2e84671df419c8053046604345d88bbf04561d346f8423383e207ee53191e50c0107c619c88e7003623744fd8fe106c60e4488083f7085a0fbc12d41618c5e009447588e911b630c46198be9006241443be8b7717a609740b040838d924d1a025cdf51f2d009601281fb009623ac4748233004a020c473801b216a1e5401881f08f2b2f7c4aa8bd483e323a447582330096239c85a801b11b6)))) (q (q (ReplayFast.packedGroup 6 0x1d9c45187d50fa61334264854906230c443cb4709901e25bca788bf48c071fdc44c8d971b4233647fc87090c06522a546c09708964c6a242c763090a1e821a6c34d1d7115c658b80590ae224b4a48911a8bbf00946be80b28ae3006c01286c90bbe121c2b84a23962e1b246e2911b00b2523a4a0c9dd092523d606d80e30f29061643181848e830f941194571987e309436886cb003600d403c4059811e016488d801b12aa15c40128d2725aa1d046108931243a00c4302914f177a096cb158ca48e8300947bb838c8ae3203c0474059811e009436480590bbe3094243c94b1fe2251a02cc08f0d9245d404786c9004a016412d83411b8a00d403c86cb188216942438c3f0eaa3cbc52680312806203c3a0907d29e2331c78344878d9211142238dd90031023e48786c903e235d4a4c8959006a30bc04785711af6121c1cf88bf8dea2faa243c6c9294e121c47e47ad888e31f2243d3110fca1eb42438a3900320cd463e47ada6221f7c3f28e3f066a121a047c5a512b2243c09283a5011e0d0419c947317d6362c16e840b1fae4c447088d7f090d023e08683a5294e22fc3a588f5085a111c6598019140a227c4f485fd11fa12ec3ef87ad011e30fa47ad4352ab6491c98848bf821a0e949968a4b12a210b44ff9435072623f43d893108e5f224caad8941128d057e1d9949281d703acaa1815e8c5f3bec47884cf0e023f12283c4b51f6a237c23543bb91be17a2190c5a514950a0e40985950a0109d613a93f7112e210a0c3c4cd265501e65858be9003a30e4024802500622eec7a58c1f00f230d47e4889304b625240c3842d27c501e65858be915fa2f4c0188bbb074e2b34618822b003a30e402480790e9e572c5418a8d19fa27ec682825b05ba28ec77b8c3280f301243ef807929e22fa203ccacd15fa01245e98c310fc630cc7318bbb19720e64a0191e7193e4bbc47a80790f9a303c1158339064101261dd8c2f25122bc461c83bb185e012412d8afd17a62b345f4872f067627fc0188bbb00a60e9c141880f0b3253dc91a42838092096c1dd8c2f00362bf45e98d570a0d012602493ef077630bc590828308b643121dac74d04560ce41cd836115e651441c5885914e50a0e43085971f9d01260248be9077630bc57e8bd3159a30c41da884b050610b454a8b1885070eec6178b21076a425c0fb953310c62bf4012937708d20c7c45f8283206630ca1dac04916422bf456683b5144618bc21f82c11bfd288e1dd8c2f16424a44448844103e630cc234831f050518be5668afd164201241da83bb185e13d418f828318661fdc511428380922fa457e8bd307360ce41dd8c2f163a2b34618822b0e9a097414189d31b76473c52589fd181e166c24b862f22f913d646585910b2e13d400c43b580ea0ccc15d9521295101265668afd077630bc1a58025076a102c81d958b29ba0122590c3bb185e2c849448be8964330d45668c3115e230e457e8bd3077630bc58e95cb150633f400d90d11fca30ca58ecafd17a62b3461887e31633434461943bb8776303c58bc0251eed2c364aa95de877723d403c8f4b183e1c5c88d85c50f9a2c2c1dd8be89617009496b4b05a75224da57ec02521512be659e8e5e95e323d403c4acd959a00946be88f5161a47c48dc88091776307ca788be90efa01e419c8c0f25de009461c87cd002a25bc1fe86c91c8e096a566c02511ea01e44018d2717d24b740128b0d23e246e460787cd1776307c88d896e9597217440388410ade2312564c34b26052b1e04d80970c0d2b164768dd923b6252a32ec65d1daa110c8ed85790afa2cfa560c3a119612afe3298a4914b52ad68fa8efb1a761fe444d8ece93e70a9c1518a808ae32eec3658bbc89fb09644f9448f80c628a2246c4b509fa14042b8848f091a4e62547c6910e49054625a8b43230e202424685ef234e0542500c3e51a2d274603a8e1c92170d34a324903812217a2475c0f7157e4e5407848e99c3230c2473c3ff15691b4e3b4950482a3054402942e780e21b4c1738cec90b7267419247b991be4fe407847b7900a486a3dac0f5036907760ee8e6a8eb34ccc2f047578ec61d94074471b846a02f235dd04f00311ae620a806a833f067c34b467d9da63de232cc8dd11c21324874453598b60e7c5f844f3804e24621e1cc611dda31321b5c7630eca40e216fc2c912710a6e0918f2e8467215442982d283e3310c61493df0d9600d461b41e99d6a2a020b1c6590caa259c33e832482c3447cb038bdc829b08f494f4129a5960b4a056c443015904060db816e804b00c4475801d020230ac473801b02c230844aa8025223604a45f383b5029a2b84864893904b610b420582df1edd0536475810102522f9c1da801d1856239c00d8161184225540128d47223623a40a68633193e30340b181f103d10536475810102522b1c5f34129820223ac5dc801d1856239c00d81611842255401288e9184a307c1ab839d029a357c6ce88ff294a303438d863302510536473801b11d600940808c1f02c2308400e8c2b1386096c4aa88e9184a446c5708939208a24d42168c2710fe38f485c8275101e08cc828814d066a13cc4664233820223ac4748c2511ce006c012801d18560584610895522362b8449a8c1f1386096c43f8939085a237446c9045184e407419c83571a8e2f4459e92f51846) (ReplayFast.packedGroup 6 0x164422c92ef113e23343ef8c5503f23a2c5e04a5d8886300c1a08445088e00642c8889f006a30cc973842d25de31543a28747159a29749d586b30c6218649388df7212e2f046128f25074a4d6a566c445088e00642288d2d2b41297622284470032227c2c892e70e8a1c1c62b844318064bbc62a803514ba2f6470883351c4a2fbc1cf918294bb00d42228447003216449738745113e1c1c3a38af108864bbc62a8acd0aaa2972578c8dd0c9d29761d18c0318ae1b1452e81b117de0dec22a8f7c959b4bbc62a83a3088a111c00c8591113e3dec4624a5d86ae18ec8c149d186664332474c339252d20562cc862d2a164b9ca628747066607cca44436b8eca238459e824706d62742120c805096a18b42cc877b0a020904029477b900a12d4316859927561dec74747978a0a19fc328477d877a41ba385c59926761c1eaec900a8c7b0cd471246038482486a2efc68f10a6056a26dc76b0ed203a4581445ba7222c7a1dfc80f0b3200c4674923500a653da00bc273002d0d461158cac84e7009496e40398ec24bdc16191c710860c64139401780723e3c00b40399e9600e216ac39b05a900e601c8e63002d0a8624784a280730d442b88017006a01e42cf80390d160a841df8bef16122f9c791810d14b6298c6af8a491fc217442e7865101b211cc298845b0ee618f45e583a104ba269c1a1839288b7005c01a807900721a2c2b8859f05420efc5f38f2314b629243288d5f0b9e14c42e880df01b236ec584835117de0094af38bed14963b0c1a18aaf215233d45e543bf85420d442b88017006a01e42cf80390d1623fc5268d732ad20efc3be8eb104b628ec79183390e4e1d547b643bf802e00d403c82a1007223fc5268d730c7a0efc4748c22877f005c01a8079054200e447f8a4d1ae615c4345859f06a255a43a683390e4d0a861a88017004a2f041508815066a0efc71f8487147241d430342a197662c045dc8351178215c400b803500f2167c01c868b17621df416a8bbf05421d5458c8bc2854300d403c859f17822c045d98bb10efa0b545df825d06720c0c52588d713ca3cbcb148a5b14d229343318651240258e458c8531134e00cc5e1898d054a0a8454042d586720c0c3a6928b0456292c4e388d71e5e58a425f89d314b62a4465a89fb149a127c331943d2c720b521a8c7f709b6116c85391e10b8a0d442b88017006a01e42cf879719720b741cc825b03aa33546da85df177e2ecc3a7920c8bbf167c7588be709723b0a26dc0170ffa53c222dcaeb0ebe1fc48538017004a34cc44c84da86a3180c00b40cd816a06440b7401788b617141a8838d1e961c2c01c8afd101e006c03c86cd12aa1a2c0128d27006202cc12d85df126a24e443f842d25ca0ccc196801702b60d5442583f7118a03342ca858f08c24d0400c40178d9a0c142e2859f15aa2b646438d6f14fe327468d95011f9a1d34845801708a503364aa815b09e6212c82188c50b2a163c03b801902e607841f7811f0199177e366859f12aa1a2c5718ae10c72321c6b78d9d1a361744a80815b06aa2c34383445b9e9600e41a8880f003617141c680790d9a167c48786bd12aa1a2c0128acd1a4e177c578825b08b62b8c5708639190e3674a358d1b0ba2056c1aa853f0e0f25b4070860888b71b342cf89550d1624d449c887f085a4b94199832d08c2116c82c901f00ee1c1c4259055238a2b3c06a8a211eb606d2383d0e1118915266aa8a2114b90d467a5854884271d9c97687d30fb20d44109887f114a3dd470d910a8a9315c458e87fd15fa00e400d89550b8a1a2c0128aeb006202cc12d860500f215246fc802709e6509456a8acf190e35bc6aa8d5d126a1c1c49d4549897613342648b211096009c7869033112209bc3b382130a912c864aa907128492c763fe8afd0072006c4aa85c50d1600943af8acd15d63d2c2b885df04b6181464f8e89126a21fc26dc7d30faa136c8c6473d8e7a3eb4259940a963300d440483e28f2f0094853879680733d2c01c85c5071a41f467d8571101e00940188d2706e100e62e2803900f233ec2b88c21101e00940188d27198e0c1c5268d73163100e62e28cfb0ae230843028aeb04b62fac01c8a5b163300c46674af1804a3512519c6cd1baa4322515c01d00911c261a483cd0c1624f437084928bcf29344f891aa82a314ac4ef40498e122c5c0248aeb17ea306c0a88c4f18ca2cc40188bc723ce30aca8c90d1188a525457e8bdf029305242044049804a4b7440780250092349c5fa4049962e306c5198c2b071a1c246228d6d0f9a01242cf8151189e315c3a68c6506ae2bf45ef94e30fc63ee424e803118362cc45e38ff301c21c9c52685e719fa35cc25f8edd145528ce5198b17071a1c243e68c1b0092167c0a88c4f18ae1d3457887272c892bc619c8a338c4e00946698bf49403296c6b78d5f15c63c542e8849d146505f60be83ee8c732b845248ae3190e1a0c2e881910ca515862b08a0082a33d2c0a8446b88d64e620a8c0250c7205445758bf515e2546460d8c2b0e12525457e8031178e4fcc68a896e95e348740a8c02523e230ac4048709004a2f1c54a9495159a18cc1c68c1b02a225bc0458bf4959b00946e54a95804a4b7a31cc6391b59054633a87cd0c660542384d2ef006a398c5e38fa10c4e18cca0f8c2b0f9a1c2460d4797806a)) (q (ReplayFast.packedGroup 6 0x90c5808ad0833701e461b8bd30c8e2eec07783a917d223dc3ef87e5018e30ca07ac19b080d03be03c88fb186d02ee05c87f3183a02ec07a8cdb01dd03d637787f30ebe23c48c884cf0b721f6418c91f30c2e2e1c33640ef8c86006c6318bc92aee2fdc61680ef18ca06bc07a81a913fd03d65e48c2d021a006c631957717ee339447480f4835f296c0d4cd5f07163a542c18a6681eb2f2400d8c63021a45048e681cb1c261ba2077cbc9185a04343778bf701c2006c63183392aee1d7c2f38c811ae60e4c8a085fd04a21b2425d87d911b6405a05dcbf7017230745e480e10036318c19c95770fe630ec18980ef0bce35cc05d8c2d2282399488d40bb8fe602e460e833901c202ec3af88f12322133c3ec825106320e4c08180f50cee311ca108f4881eb03842e88a5713f6420c65640ef8fe602e460e8bf70626006c6318bc92aee0ce40708c3b01761d7c632907b060e3b6c95088fb149a295c60583f7293235cc4d7859901de23c426790ab1c1e48143ec84a90882416c11085ba81df2fdc60e8bc901c2006c6319577185a3394857810d02661b64474843d0772287205dcc810bcd02e63f9875f1bda217407a84b51f5a1fcc3af80bb273218d431994571b5e392c10f8ded10de37dc0d780b911ba23b4a4c80ef0352446c12f83ef15120934107425f834e068c629424da1fe55dc2ed41a981de1fcc3af8ded01ea37dc0d788af18a606a46d4420f97ea30ac5e38c65021a13c2077c7f30ebe37b443780b911da23746fb8e3301ea240c25a8fad01764e6431a863328ae36bcab58e4b109610b41078c5301de1324a82824d2916149c0ef92a2849b52b49a7856e841f526433a86a92236162c48c8ad5159e3ce46aa893919c902e63f9875f1bda03d405d93990c6612d47d6886f1c6618d4a2b8daf2ad6392c472820f099a132426f824d06a602e412f8899293243fcabb88fa84bf4dac14588cc841f03d43f984b51c961d7c6f6895f0ee222d4811420ba0ba4fb20d7c1af1a5a314a07ac7f30ebe02ec9cc86350c66515c25a8e4b1bda21bc7198df701ea08f4106820b041e38ac12f856f8ade17b469692be8adf1dfca8483f284bf534c54440f58fe61d7c6f6885d1bee38cc43780bb273218d431994571b5e12d48da927d01f2565c2f68d2d034e097ca4c90930ade43fa05dc0f511b6469c25a956b0fe6392c505853926d621fc80a8b3d01e2238c3af8ded10de38cc6fb921d1c5650b453a85ef0c5a18d4a698a8902e602ea544cc0718162f8c5da8b0f17fd29d6471884b0cea4eac69681a72406534ca4c83f318163d9460445db91f644545f98f41180d03d646d91a7096a55ac3f98e4b141614e49b5875f1bda176c25a8df7116a03d47474a0b896a03c411e8e4a92071d948cd4237846e1fd494d48a981e2240a32cc33511224394549865905d1074619a84651c224da40e8905c90b74ccc72c47db8ec229d232ec8ed26d5192e3298651016a142c28280328c6f29f456a8ae31fce1c8448c891d0c9614ec4b6458b98c238345e3456f91f62a4c88145078ece5002228c8d10e96112e6ce8a491511097e476889926d63fdc1378ac72869039631a8506814f37dc938406584be316c32e8c5523b622a403284430246301c222842d00fa3184053874b0e9a3134565885d17ba210c420829f171615e42b794ff090e528c4ae8bf2814f00d46309115186e476c12f8c5b221e30a42d281f1115201942218c07024610b402388d713ce279450b8a4715aa0f4c328891f053e029a023d115186e30a42d281f118862cb420083fd07fe292c4f38bf314b635ac5238f7f0ca2194c5e2816d06da3064023946b01ca14c442d425f80ca00d461b8443180e048c8ed8559088e11142168c43165a3fe461481f10b4a114412f8da518c244542c58a69154a172475a821b0ca2194c1fe83ff1226112c416850b0a0a05ac5258bf313120b4c50583e513fe296c0fe908d110a3dfc1cc83af18aa09dc56288ed1fc644ca2c5c035186e1694221812313c9112e20083ff13ce0e2452385050ca1097e01a8c37185216940f88443180e048c8ed8559085a310c5968c190fb6292c46b89e713ca3b84b148a5b148e172423885fb0cc61e5c75a821b021e112c4cd899f07ca13941c4825f05ae2632225cc29006a30dc2d281f10886048c6038a4b14b617ec0878c4313ce291c75a8d6b008e10b459687db13ca1724761892d0896039457783fd12b5114640b874b08a1112e3ed8c19186e30a42d281f118862cb452589e713ca3b0c52d8d6b148e17242fd80470f2e3ad4087838907f20392032c0650e96112c62d84519f161d5462a8ac511da1fbc31b444b80ca11448ed865d115231543a68c4d10ba162a032c45107ee00d461b844323b6112c62d910f115230a42d2806518c244542c5884b123e0a6c567458b8b1e232a032cd7108460194289939e8897476c7fc8035186e30a42d281f108a2110c0918c0723b6227c2258d7110ea162a225c3f7186e10b45968c61222a11264f285c887bf112c2248019113e217c58c8ccb0af20f7c4224b1990be236442183df87be2492150c8ef1ff23ff400c9241217d003660c859f1579000600680010541160e48a88fa89c7425c94888c524e2138c03b85130b052c063ab945c95e323f43ef9026959b0cb445b928694bb297422284470032) (q (ReplayFast.packedGroup 6 0x1e20eed333206a131c0ee8d1886df35bc31b42db86de518a0b1c1630cf2195202dc82d13e620aa01cc8e109b500c600e8049002e2bf401280311eee2f3a018c01d0092005c02d802500623ddc60a403185b60e6c00e8049002e0ce402d8f4b0072097458b8605193e52e452589ff00622b0a16dc01d0092005c0128b0b1eee2f92106c20d15fd053e0a791ac84e7250415542138b62030c003405ba43a016a0ebcca3184102ae112860280b71cf48f38039182e181403c8c9f181a2bac5f28339003a0b7486880310092006c608913d176e414c736852f1f76296a01cc273162e181403c8025003a012400b8b11182220dc5e7805b0072304c0eb8be529860ce41cd8fc90036453c1da8405080629cc6dd8d9d22ce27f458680632b9d00e600e8049002e2c5c41b80250ec22174055801b007221fc42184e90576022c12392f4815700947e44039803a012400b8b171822181440b852912aa24d45708d9d149202ac401801d0092005c58b883700b61eac42e80390c0a0f8a055c0170a521dcc6088b1100f2327c16d405b803a012400b8b17106e18143e68025182a02ac00d914f0a52016c3f8821311221fc43b380251f8241b418893971091016e58b8605003a012400b8c150156006c294914f182201e4448805b09d238f4425942315c1016e58b801d0092005c60a805b0157228c51d405b962e00740248017182a304c41b80ab012e09bc2698c0d0c0a2f3c0eb8be507360ce4a618767182201e43e683c7004a006c8a78df308061ff48f087d510fe016a269c767004a16f4a8a8891288d02ae3b3801d0092005c58b88370c0a009405594050b7a2394a8a84d30fb218ac04d9132815700740248017162e1d9c41b860500f21f3464f8a230fee02ac1608f0d0cd2453c425850324c11fde3b38025003209bc3fb901283af00740248017162e20dc302834b081640ec4a28f1124c60fb40a980fd034600840eb80e8907f0c447fb83f08fb3238c388862b804a183493a862b1cd51e562aa80c48a5f1694b0a85fa831f33bc3c7405b8d9a16949948ae7148e19443298a7f15c626ac50f805b0e4a1c840c789c10a5e26c41694771a12a01da39ec01714551bbe015802d06d1039e07383668dd3096c603465f8036318a301c50b0a0a1e522ddc2e11c9d13a63b78e8488371a6c3cc959a87bf1d8c9ac41af92923334650419b9126217c49283df12924fa420d88d9199a43ba077d08b092501e60d78c33033630bc03c8c3701de255c2748c3b11da35ec6d08899088e181c2be860312be16ec5e94603866a1fec82745db885a3772056c411088602b44a58949264a1cd445b9066835f06bc6188079186e180ca0c8be889d3066c61780790bb630da0d7c60317d206bc61c8079186e188c43789251ae21534274880511fa4cf41d48bd289d306bc61c8079186e1f7c3f284e917a519260ff8230835f01e40cd8aad035d191e205834b06fe0dec1d882488a3b1dbc3b6883f0af215dc28e92628c07066c03c80ef155a180c61c8e75186106be61b81af11f5180e03c8c3703362ab461c82ff1d9a2f4a2e6c98518f1052e47785cd11de4c5c0a545db92ae180c61d88ef2482176a319c23d2575180e0cd8c2f00f230dc4ab8c3b11de4bea2f3c4212165176e6bd8487186516ee7668c308a9f2e2c8a84513901a180a127c0f1049e22a212fc599100a23320cdc19b04be149c2898c388a4f22d445b88751bce35c435b81f708d21d1418d81df0b020062289c19b04be22dc03c8c3701de254c61d88a1113e4b9c00c854f1a5a3a0212fc19b04be2fa403c8c371d762f4c1d485131872149c3f28c331132344c61d452780f230dc12f8be91d76149a2c1c9531d35144e03c8c3704be2fa475d8bd307523ca42894203866a080a217c599085d10a64a695f5250d066e2cc8429187206bc0cd8079186e160c47d895311fa30ec3ef8acd1199160e2148c39035e066c03c8c37118a232c3ef832d250e340c61d44298852144e7328c308853066c21485830b76144c39b88c108d116ee2c1819b00f230dc383892b1bce07dc233846907320cd47948bd28b0701e461b825f17d235c42cb8875118a232c3ef83350a4f4c045e94429885235c435a859710ea1d1422f88ca885310a42898de7118241aa289c597266e510c461900688531c1c49595a71bcd028616082bb01420064289934f0cbd066e03c8c3704be2fa41cf819b00f22bc461b430d887e3e420cdc59908520c3497381df292e1c5461d833517a6097c5f48079186e52b40cd8c3120be4d2461c419b987601e461b93491872254c0cd4429866a2f4c22c845500f230dc12f8be90e8e1d144908c390a4e10a461d4527885a01e461b844317fa0ce400189ff0b0632c4794825118661974618425f80f230dc12f80ef12a630ec2938079186e097c0778953187606bc2dd88a1113e28e400c81f31c2e176a2ddc079186e06bc2dd83350bb735fc5e945bb80f230dc0d78af08b0710b4221911917f915be2c885970032502ca538445065a55ca293c377186513c619a83b108c9137e0bb83ee887b215c17040ef835e03ba1bbc8ed0c910c4e1d8873c84bf22b461c424d81e231b44544243846a0ddc07885e8841f07e431887ff28160db20d7c079186e06bc1d18bd2835f01e461b81af00260e945dd41af97d201e41cf8c368353) (ReplayFast.packedGroup 6 0x1e20bac17500f105ee0bd80788303060403c45158a2a01e2355c6ab00f11c0638080788de31bc403c46ed8dda01e2375c6eb00f11a8e35180788d431a8403c469f8d3e01e234ec69d00f1147e28f80788dfb1bf403c45218a4201e228cc51900f116fe2df80788b7316e403c45b38b6601e2015c02b155d021634080848c9700ac32547d791aa29623e0c33b13d51b462d28a0082931b440a446ef8dde1f5a136c00f04d907461d881d08b6f1cb42db437199f60dc23c8c79114ed0926487886c83bb4ccc12440af815e077231cc59f0c71196640986588c5f18bc8db4117822e1f020d4c8fd0641031e0d480c6843306cc10c49499ef2023a4a2c84d2c211b3e87b8320813f18b404f412791e2049a29bc8070d9d143e29b850e8f2f167c3cb48f5805623d209ec13d09ed161e015858680674f64050402d805a00ca24ac7f909290116400804482830ec40a0402f805e286a4a1c75f1605250603a8ed8924300bc4d340ada69202b20c3c7f9030d24163b4944682a70d2c0a949038b6236ba0e9c61b03a523ce2d891c291b7226c93444d591b61352474c6352855230e44d8a4e91831d9c69048bf876228fa0acc7f302b122d63168d48914f01d479e46698ece229a1dbc7670cd1001e2d8800683530edc0d4465d91321972457cdab0cbd09a63b58268912723c44b8487b9bce4e7233cc0350cf101be3af806e90eb40bc0474839a8e61ba2411d3110141203e7578270901356ec0d74803a9d6197a3fed3d706411fde87e865e8fe3447c29447d989524a4a335c66b00f119be33780788ce719cc03c47cd81ca12d431a91a71de637da3d1c32d11911cf6aa18c948cfb19f447d872f874a2f02124c07701da5234a86824880ff432403f8ae0802f005c9124065802e01922c5c0170b15003600b800c8a6b005c29a4161802e05820f8c01703e10f0e00b83c28537005c14d4123802e048a02ac01700a900fe00b803e8deb005c7c54679802e434a07fc01701fd195600b938e8c9f005c43d4641802e476a315c0172b05189e00b94988c0b005c73e45dd802e34da2c9c0172a3d15c600b94a08a53005c5ee44e3802e310a26dc0171659114600b864087c3005c62d43c5802e0f12190c01718c109c600b8c28835f005c60c41a3802e2fca0cdc017178902fe00b88f28143005c62a408f802e3132024c6510cae071405f40478b4a472a01ac0170142066c1388893006a01e40478c61189a052c26d8c2918aa16943a681af1096425c02381a300922fcc5ee82e38fc64f12023c017222a048c603829b159e247c1fb8046835f005c050819b011e313426d8c550e9a00d403c814b1852169413888930642048c0d789e724e2291c24685030b1e445c397884505c60062190c0170142066c0478c4d09b631543a6803500f2052c61485a504e207c44498c61222a3f240d188d917e6210419c850313ce291c32841af802e02840cd808f189a136c62a874d006a01e40a58c290b4a224c138812313ce291c24685030e5e2b1ca09419b9126066c42f8a43124a108c6b881af0a8e4e7a047c321011e028413884db03460f845fa8bed1f262fba1f0d0ad07974c44a0c902e8643023c0508271006a01e461e814b09b6110c61f955b0fc21b240d18beb06720c8447b41a391263f2446c84d1088644340508d8b0c8e022c0d1909686431d34610852f021a0f82047c017014209c401a80790296136c1e58c45187e308461e8bff0e9a1f841a085a5064223dc52d808f1cda0f86a0c88bf17790f2e26d827101420f2ca398c031da630021e5c4db04e2052c050803500f20f2c757931112b240bc2d286cb0e9a3b0c5e386f519510f2e26d814b014200d403c83cb0b4a0f821e5c4db04e2052c050803500f211441e58a370d963b4c612445198ae3b4c62743cb89b6224c050803500f219ec1e588f714f61f7c9ed8721066a50e21e5ca490ca636742288d4b0796292a26dc14b04e2224c4768d7b206e503c30344919026580a214c81300a218ec9b6417f802e30a40bf8c0684e3224c1bb864f04e2297422389431472124421493fd102910a613888930c9e250c1bb8a5d2baa1e94221842d014244744968cdb08524f6ca9144918b221cfcad384e28853005c0918c2917ba31345e283a1120909c6449864f11b2556c94383dd065a4e242348271108243bc696841f002e1e940c583c484e3224c943955b0df20ddc01a94bd10c220e4291957d00461e9413840a1892210a4449885d09d21d8442080a1006a110c59c8d8b2ab6526c58d44918ec2224c42e8841085200d440287a309221cb2246c017006a01e461485a503e2318488a86508853217441143bf9b3a13ca1c6c59309f5096e19f860282fb0d4c0be408b9086028442040498886103c19a84292aa2329a018c8a10031009600b8b2d180e316c0b681690c05007631a848c803747e4495401780362c5c4078025233e36444968cdb29e24bbc515803104b6005c2b88c0d176e2f942698e6c80372c5c018825b004a006c4048a950092007404584da809300946be401b962e14a41c6801d0092434458b8017181a006c018825b229e30446ef8ae100062bac5f2438d8a520e3464f801b0062096c00e83bf0092446c00b914f0bba3cb2294c03104b60094313801d20a2334c1df84db809202cc00b914e89a7000c52d43e3806a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc27183390346048c42586bd1da20c84345804b011e40b4294840b0336235419b87bd06de21241bf858d02ca1aac13881f1157e3c8a355c33709c6052c227865f0c4e005c355436f835e138c19c81a310963b44190868b07c2214c42a804b068a0d0c1a0819b066e023c26d83e30cbe189c1b7844f0142005c12e86bb0d7e1b2436b86d5166e19b421c877a8f7b06bc27183210d16066c3de81af09c60c8434583390346102c0cd88d5066e2124a9e837f04e207c42c68f2302ca2afa424c1af09c60c8434581a311aa136c06a80fd0ba2362c643865f0c4e1ece36686368d7b066c19c81a310961ecc68486bc8f8f54bc1a646bd8cea06bc19086bd0f7b0f8c2dc865f0c4e0dba3d9c04b011e048c19c81a3205a14a4205884b0f66342419047b38cea06bc025833903460d141a1834103360cdc04784e307c2136c487885510a61af41f1865f0c4e0dbc22780a1002e097435d86d70daa1afc59b842d08723dbc3bdc05501fa11bc1a681828d7f23545718ae1190e3cac6ce85d10b9e372448e84710f651aee42990451ed22b9c4b68a7f1b610dbe19c84e309b609c40f8836f1e451aae46a86cd0f8e24d2025c84b0ee6195402590670dd1195e36490fa8bf71aac03b458da4c601ac106454d9fca02820efc097041a442a094c0210d5502de3fc811680971dcc05b86551096012c271865f0d9a0992025c84b07c21dcc32a80b703be1534094804a87371c0437e801884cb249449186ab1ae104a63d5865f10a2213c3a784db109610cc2c681a3025217ec153881d251a24f42d1859d117220445718ae11346273c16989f51e7228441fd89752036299c1cd816704ca044c1cb45fb8252068c219874f09b617ec49e887f110e2224432852902c208ac32b83fb1a86398232bc2e105a6124c40889e511ae284c7f091df07b517ee5718ae123b2284448484e507a60fec1694129834610cc3a784db00160aa411285fb0b3e04a4432852902c209548009118825321fc82e893d036e2b8c57089f51422398409483da8bf710cc46b928d131a21fc12a88650a51012e42583e10ee6195405b81df0a9a197c05080171a12012a2b9c2a90ae5012e3a78d8515c627d4219928d15d2214442784db0346071c29485fb10220b4c1fd8e6114ce1e0c0cd804b04a20b322fdc74f055208942b9c261131907a62cf867713ca4a345348435086e07a4328454d867634240d141df8ee6077c32a44bd82464a6225cc16b02d207ea05bc7730caa02dc0efcda5035d02de3b9865503be02dc10841df83be1b247d481f083bf077c108c14b04e1077e42585f10422251ca078ac7003215cc462858d0346077c05088130cae14a2108c4e307c619dc2cf85c509b6212c4768923124a02840d986bf0a9a2314409858d0a520b540d140b789c60f8c33b83e110a2213c3a785f103e2228444f801904220f8c2d283e109b6357c5248a4b09723c1c2e79273066e1ba405b870d02ca07f454642118ee6138c1f186770b4a0f8432a88510e9e17c40f882110f023c54b148a4d1442194493980ad0dd20d1c0124211913202841f185f103e2296c83f84bd0b4a17ec68f8a9110fe1d3c26d82110f79195e1f185f103e2138c33b85a509b60b520efcd7b1b422b1c0ef88db003116364258d088973292425c850b0ca112e65248a4b24e60d1c4c44487862209bc4218849004621ac2bc852288b321fc8c843d19546292446a88d310620f4432b4241848223a46fb80e4848309043bd88730f6d112e5248525157a0d143018048870b1a042cf844a828f1d743ad8d5f14923c1c78a879724e602d449040a3828e2fac1f181a308b225645fa8da517ca19dc0a580a317ce02b40ea8be3125a336c01a8bf11612121c402886f1a7e4e6c1fb8d710e961d7c22485950a5e2fbc1c2933d1afe2f2a243c14703462fac22c895917ea052c0518be7015a2f8c4968da519b600d45f684b91d9a3b0c5e58bb3066a0b344098e3f0f5a4d8c7ba8b7288b3068c47d845903460e64abb8161066a01444098e3f2c5e19849b182ed08c911660a381a3100a116446c875f02962fbc24386bb11f5116640281a308b223ecabb81610b1a0cd445082988b1b20141cc8161066a2ce471f907910de4d8c15e4459900a051c0d188ed11324094461936311f61aec4a64147828e1e945e54147834611642c689af0fca2fbc2cc8329028d1636abb848102c111660d1858d2aee26bc3ef844525ce4d8c22381a3006a227c2c888cd118a116419a83330e8a2f2c72d87e517de23b4105458d888a4b9c9b1858d2bc126be47e81a28d77068c563957702c20cd43d686ba9357167c7808354934f0cec99749718ff216f408b4041894a165402040398ebe00e24a5c26b27611f5e1a087d68da31b6c36841498b3a0522136c7e304d91fce1cd94508093235402441d18ff607421b9c76d06e502be30d80ae818f1fcc063421980e20862045c4e901150d3e46e834e928723844a140ad829602b2482c8f1120923ce37988f2918323c4460471580e23c5a321c6430e291b0e32186c28e23190c38846c58c861b1235fc6430d7d21b6321943a8043190c01046bd8c861af2338c6431f45148e32185228313190c0c440798ce201e2336c66d00f1060e0c1807882f305e403c451b8a3601e2352c6a500f11aa635480788d5b1ab403c46658cca) (ReplayFast.packedGroup 6 0x1d7c158832084031fd43af889d04d60cac36088c909b21e82089c807119e3734463831b062a0fc41f6817b11c239a429b402d90960b44833884b0096023c094800b005a044c1f081af014224b40f482d1205a068c13b801709c60c843aa84db054a2b8459b8cf3211610e41e083e5092628f41198cf1080a038c56a8ad713ea47644f28aa706ce22e41008ebe854b214c42a84db1b3a2af4678823309d60b844088a61054a0b6659b8cf3211610e424942a595c63cac15242d18dd2212c025808f0252002c016811307c202843aa8017125a06bc27181e905a20c8434580810346164c3dd83fd15ae168c2d08f69247e2a9c36b86d504fb10d413e42d19096099213ec3c100aa28f443c41e984ca189a089c3e101421d5400b892d035e138c2cf86cd23324a34313906708661ba2016c1e90dd224b4425802d01d3419c313402d83d21ba429483e101421d5400b800b035e04a4025808f09c60974020842d087610e40168d891f963b7c2cf85a30b42167436a8a91152e124c229805507162a8c7f08a35134a3afc14f82011592068c0b08f67195a044a016c04b011e07a437480a10a5205343ef8129008210e421d842d04ba002c0d783e109c6136c42580e90346419c190868b005a09f40718405130509f64298855046613ac1c183e512fe27bc36a8cf3009a0c8c8cc8ae30eee2754140402d81c21d54429868b13061c9c20285a30b4208cc01683e51e8a363c67940e98dd20f840508755001606bc094804b011e136c425835708160d2c074827d069a0dfc1228ac91ede39d4106900f06421e8c429859500ee06340bd896d135509f61d988ba81d31ba41a5840b0016012c0478e0906f60f7c0749360829b14a41cc83a102c2066c205834b26c20dec074c757203d010629480a104ba005c1f08b3715ea2b8c1cc83a102c23cac0cd840b06963f946e4814d26c20dec3ef84bb008203a20f4c52907c202843aa8017001606bc09484e309b6212c0f4843304ba099419085710d16543c91f8c792afe2bd42008ae904fa08cc2b9881083d31d5426d859f0d9a19dc4f288d7251a07a45348437086a0b6416892730ca205b428585090496263402a400b8252012c047884b1b4a002c37480b9002e02842b8832106d602040d1847b80064b221b5c5710a5210cc12e8af5074203940cd425788663ffa005c04b011e02e400541fd86a61fbc3af8537001e137a005cda5064215c4025808f0252138c1f080a1002e07f4005827103e258845718f3904ae5674816819b0a520ade12e960084af58845708d9d15c63cac4298855011e136c42581a321223d5c8cc823309d6275c5308257054b1fb482542578b5258845738a7f15c63cac570875509b600b412b89971b92039415284bf131e066a005c321109617c400580e5096a20147da87b70c36001c0298b3b11c21d9434d823b861a2be2005c0a10eaa0f1c2e284db1096020440381a3090a0d4c005800f0162060c1398ae315c208ec4f242738b6624d459b86c9085a19b41f786a527dd08ee3aa885310aa3674551909104660e244ed85af08fe11ec273400f8eca35e2005c1a310a621542e284db10962a446ce8abd212208ec119800b001e271211dccc115ca24d436b8cf3166e2a445518755078e08ec109847f106508ee2d98755078e136c5488cc11b3a2a8c5728935166e33cc36486d7042620cc75f8503147a19ac03182b72122068a109c2fd04e507f605085710642023c271884b0cf63bbc5708d9d123a2af48b383f70b3616942d6827103fa12d47da87b70c3608ec1b585e483fb02847778ae11b3a2b8c7958755011e136c4258081100e068c848823309d6139453081fd090a084c13b808f0fda186c37f8d38890b1d8c25787a088df4a040f8444f8d5a17ea1efc0fd0b1908ee2d8861b096a487c9a88ef30476541c03a86c2843b060c1fa41e78b72113a0a1c53b0a8214fc9088d351e2904a609181e7066e012c047884b0672068c94f840b076605349b0814300e6087449481df0252163210ec3390346012c04781e7253e09141d9840b066e0dec816821d109605340a19361095a1e8429483df035e235446984e307c20c8434587290cbe189c680854c87bf048c0f3959d06df0ce40d141e791aa0cdc025808f09c6212c0cd81230672068c205836f03ce19d411d82b708de08f42c680f107bd11be425804b011e048c19c81a306de079c11d82b7066e5324361884b0096023c091833903460dbc0f3823b056e19d4205819b11aa138c03a85510f724d44a0a83df82ca1aac13881f10d790ade35286a900ee091432d82b7141e0f7c04841e786de012c04781230672068c20583450686066c19b84e307c2136c4258ed106421aec1f185b30cbe189c24281e70d2208cc272846f0ef60fbc03c866d0af20c323bdc17b03061d9411e90f9056e196a242c5b30d9219b4335880502f612148ab87650305079e1f0885300960ce41a088d5066e023c27184db0c6e35bc7368271089e028400b90451ed22b9c4b68a7f03ce2a3a35dc3390346048c4258ed10642066c46a84e30cf61aec0a58d8b04e207c435fc1650d7b2afc7bf46bb87c2012c04781230672068c1b7884b1da20c84271867b10a60d040cd88d5066e136c32f86270d9a18dc6b78e6d04e216c422786ab002e3da40c9896c8a9b1f7c3f7854c86df)) (q (ReplayFast.packedGroup 6 0x2602581af00160f8426d884b0dd2048c1588655064200241f1806f0d02167c0508755001a3cbc4f38a9113e2291c05a8127066a0204a4181a30c8252ec240819a824f06bc1f1859f0a5209746c487c30fbe12ec2cc80e9027902d64418885103607f489c400987c20ac4190885310aa048c374804b035e136c32f843300121a041458ae302d2244c2008c79219236fc11988890dc20f92004c65f05620c8432a81230dd2012c00583e1109600240d287ef1646049c3ad875d103220843af884b0fde2c8c37881f3036e10cc4298855035e136c05a825718f2284c4888c870252035447a81a32b821e842a5940b00ee1a8c0ba81b4825306bc09485d4816b06bc26d884b15c62b846438a1107b60f4c0c989170f4208cc24b84e5016a1752093c1b70866136c46b89e5142e2b8c12b881d024e4a3212bc43307b60f4c0c989130b9a08ca093c9e515c6235c50b8f2f149a1bc44298855103a0a9c63c89131222406c09381b38b7231da0d2c0090dd2197c21983e105620c8442988550246012c00587171096028400b87552a1e2af49468f2f11ae244c4888a9115c2293450b901b07a6071415381270be21b9c2b487c304ba3aec2944127835e136c13886e314aa0b840c885d08013002c02581af0b3a09c437588d10b361ba432f843305620c8432a812307c2136c4258009024e236447880a1002e06cc335866d0a06059412b81a5031a08cc40882a907b62aa441941a58dd2456c0d242578b2e1514a9c87a103361f7c40385290742095a0d2c43307c201dc17385370c1e14a431281a51582066a0d9c4330d3e1a8c03b8537066614a40d28cb115820e645b7819a834b27fc50180031982068c2a695c0824f167413886eb0b36049c339866d0d3e1a8c03b82e70666185c3068e410c4a1ce4b0695f124e1049e2ce82710dd6166c093807303ee1a8c3a1866b0c4a0b9ca574127a2b63492004c1af0b3a09c4375859b0dd210cc19083e107ee06cc0b281a522b60f545098f391e560bb430b82df0c22068c31281270012066c0508ac10a510bb646c901f00ee14dc176836683671bac374843306420f84339866d0d3e06cca0582e70856068c176800313fe2a4418588d90a6e0d9e676832f8a9a14a2185c61706161832195c39d03350c2e312810303360e741c842e78916450a16fc6e902ca456c7028611142618944fa94bb03350ac6005884b124a108c99842a58eba23d2145c59f23b227943ae8821103e262450a416994262b8c1ea83d302d605a440e82a705a624f436f83e482871d742724129892e22f2072c42d08d211940fc83c480df1fbc532404b8016212c02593130ca9012e120800a805b138c0d786770b3e028426d827103e2193cb14830314d23cbc9398a4d0ba2128c0c8848e80170f8401680a10eaa002c32f83e30252012c04784e301ca06bc2cf867700de243c69f814b1ae209c40f881432c5214b4181895b29ea2bb2037c4e30016197c1f180e5035e19dc2cf83e1009604a401680a10eaa023c425880500de0cd40409369208e068c4508a39003231f4393819a80df023c402832109c60f8c0d786770b3e02843aa884b0516068c0a581432c5201bc7978913092e1ba44f887a9029a4102145c08f07c602843aa828b0e521ba40a5806f90a6138c0d786770b3e02843aa84db04e207c43279629060629a42518eb500dd0a2e40284e307c606bc33b859f00a6052c13881f12c5211441978ee0843b19dc2cf872681cb002c32f804b011e0f84016812901421d541f184e31096052c13885a513ce27a40728f7f033508462d2821083fb05a40b5874083d319448d987248287138c0d786770b3e028413881f10c9e58a41818a7d1dc247ac25f850e81d3125cb14406f944e13aa016c04b011e1d7c005865f11da212c01687ef22a2197444c87a112be136417388c9051614e2016c04b011e002c32f884b00de1d7c47687ef22a2197444c87a1047a09bc4af830b264d002e025808f109600b407481a30286002c11e91508287012c01680e90346212c04781fd11ba4ccc3af87ef09061e82005c04b02520f8400581af005a03a40d1808f0ebe212c3f787a1092e050c2379281125a212c138859d1e2a58a4526881f14420ac432881e88287138c42586750d16437419040e9805a012c04787ef0ebe0f84094800b03fa0a94374814311e203a42cd8adf2a2906f61a98019285a4b8c10e40e9811e1fbc3af814311e2138c07486cd15be16e4a8a40e98286212c49680e9035e138c1588a4d037a2b8c57089e51492207c16f808f035e3a4c328819b0b7227820dec2b114f229340d7893512720c14443963905be3a4c39281bd0e39050e425892d01d206bc27184db04e207c42ce8143056229e416f82d105921c8490483050ac10b7e42586750d161f2c19042b19aaa3cbc40c8934854b012c047802d0ebe24b442582a50c4e1fbc15842a583fa3ada135ceb1033507f6025802d09c6212c0fe895504d507f6025808f005a212c005812907c20a9421687f50ebe10cc37487a1203e12a49f781fc854b212c047820100de068c0d784e304d61a2c15282d189c6136c13881f105bd0a96271868b066a023c425806f03461fd43af8e0f0032116442a827709b624dc91f8ae307ee0ff420289f50dd213ac22089cd1ec2066c1ce8cad0c922bd2135c08f0fea) (ReplayFast.packedGroup 6 0x6415f83b6846304440878054838b08942b2419d945e11f430040c190ba0302073c05115ba408411b80c309921f62060c161033a0304abb839f0146039c5fb80452701039e060957702c2039c3e6880881cf03041cf81612aee0e6407380c1073e028c5fb83992aee10b42198be31bee07d4207846681cf028c5fb884b066a21bc5fa895319c63744570868b1b3a2fac48d83f716dd03060ce877302c20e640d18339073a066c1858803066a21bc6fb887110ba0c840fa830f0a6a03042b8863d1a5a062a060c18d0336136c425827706320c34374800307fa2944a2a8e7115c2451c56a81c505460aa415389371b7e27d41f28493104e266c4e489e5046222e406080e6863307d46cf430b90de0674320816107320cd443882bc80cf0144406806685ef10943be419d909605841cc8335100e21bc6fb887110ba38fc17b830b0346138c1ce819d03350c2e0b08335073255dc1cf819d17d50bde401853502c2201c19a809b0e2e15c417b9577073e2fd418582e705310c2e0fa8803013602641cc8be706162b846ce891912364ed433a83f710121ed4231844d284605ea185cddd1bbe10b45f193ef08c50bde38b85710732068c1908339073a066c0fa82f7061e0c2c37e82e70142005c59b87551ba22b845af86750006140c337817b0dd10c3e216843308c64fbc374430b8e2e07c41388939228e2b841fb835f07fa367433386e9123206bc0bd86750f690bde3669221002e24ec173827080630cd49b4904700610bb628f884085cf1d7c70742df82a216fc158c51f05571bb433542a58cea19aa145c2cd10260cd418c829911360112143c813066a026c2c7947d053109661ab83a90fe1007640680b900a2007212bc3a721ba068a000c0010ba907fe0c1866c82df4d24374416980ea01c436241518d3e1a8c03b411589fe15fc9b640e583e64172037c5910b022312020c32d0632232a005c32d062a232a004c00b10960024037816f0082102c40280e500971a7c35192d90095039640281750b3210bc467830f00321bb40b9857b08c219ac83285be8083002c004806f02de399419083e30cbe05a41f0884b03460ce412c80410d3e1a8c9f780770666012c3ef87ef100e0284294825d01ca3312025d047119e0c348034041834601bc1f1865f001600240b78e65064205a41f08855078e012c0d784db109601040c5819b14ce27dc6608aa702ea07fc59180a10eaa04542cd859d04e21bac3368151170e372425d8f8683ff201c19741758de20bda0b9c5910dda1d12020c06f07c6197c020843b087210b40d1800b001205bc732832107c2136c42583f7080a08cc1f2855902e607e4a99801903021bc41f788e30cd905ce0b98019025207cc1e2846682e70f8c1968465078a080408940419096002c004816f00de3994190825903460ce41f1865f02d20f8442a804b035e136c0ba825707ee244c202893715ea08cc5718f391e5647641c881030082066c656810503fe1392020c3e30cbe0f840fc863d0a5201042a68b2303021bc40b94259834605841ce8807066a066c823830d0901095e19c8e6506422154425817514ce07f60c5819a834b1d6c152417587c6197c1e384db13ee27c45538d55190224f41c783910d92040c0a88f2f0eaa02843f78b23030207cc0b9c44103c105462cd88d10b461684335850310664ae4102815082df01bc004800b1096195435087ca824f0bd4155406f801201bc1909349001502d6a99801880df012c0d7859f00120f1c00583e109b6212c01388550d0201bc32f81270a52069411989b103fa02d40fb81f31646028412e844b1522372425d8599119e04f419993b2816b0f840258009078e06bc2cf802710aa1a04037865f024e14a40d284db046626c40fe800b1096095c59181b7016a29240b9819b02ea09c436d86530ca205bc40f890882eb2c8c487948102e902d64e980b482eb110404b95390c4a165c3a182190d89053621c83e4816b002c1f0804b00120f1c0d7859f004e2154340806f0cbe049c29481a509b608cc4d881fd1096095c59181b70f5613ac530897f109a16640a687e9119e0c7c0b9819b009a031caea828703461b2412c8339150202d432841738b32233c1998b23024a014c0ac835302ea11049f7807702e60fba12bc3e1078e167c340865f0a5207f426d80a10516097422593ef152254cc6e4814d085e22c42c088ab2baa18840cd82710db63f7a0fec4db0fde1534050844b15210696037800b024e009c425818d034a07f403b8257100a0a2e2cb88cf118a0cb415680190b0215fc2a5813c84af165c0f981f900a62014259842f119e0e34196857f003107f619981b58b323e7a0d2c18d0016009c004884b0fde2c8c0f981a513a201da0d2c00b004e212c0ba80088327038c95041758fde2c8c22081f3012e454445e820d095a152c1a981d907e905a6005802707c2136c425887f002e1fbc59188c7118a06dc1998597130a01dc0c682328253201c19a81f31bd24332093cebd001502d60d7868110a621542cf884b14d2321c8ec89e50eba23d4094406f804e002c425806f10fe10ba037c0090016012c01383e1109601bc19c81a3088631ec2058729159203f41a683e9201e10ba037c79f01421d540d786810b3e00347978a91149a1e7c05082a104e206bc2218127090202040cd8e950345))) (q (q (ReplayFast.packedGroup 6 0x167403e83e100120bcc20b83eb05ee0a1a12bc12104e206bc2ce807d07c200243d5888104ae07c41799067082e0bdc1f5c1a301820c5e138819b021a0ce40d780e10b3a292c46b932d0262296c4fd81cb086647348c58363059e084a17fc6db0a5d04860a582ff062e21bc40383eb0aea0c64090868c8aeb201c1f5886f167215d434443179b4a0c5c227c2f706310c5e090814b062e197c5fb8c51179231641d58f0e862f052c0908043062e1a3443b8335102637ac6b88683089e249a16bc33901c2357c1c58a6706ca462c16b8785102250cc169468d866a204c6f58d711556373449582ad0636496a341c31700860484341868d1822304c7718c148d1b0484021859f1e4a09dc060868d0aca1a8461e8bbf255a0872350c7e1187e174c5e0468d818223f2341c31700861a0a18bc335102637ac18b4689866a149c6e6933d0636165c6b890072885095e12b83e082431fec19a8269099e37ac2de8d710d124174466812129991a26720873521f51a0e0d181af0dea138c0cd83390439174e070833913ce235c3938d6b135a27ec344868d0ba632b411689630052041409a46719e0630f2132c26510ee379c2278e448cdf1044333c30d08d104be09780ce842b23b41f18019264a44cc2be86710429121e4768d7b25f20f8c4518767281e121ca5880188ccb23bc88790f524824e8a32acfcd0e421c942b080610e390e363b0838d0a3e1c52324c4bb1f2919065db83ab17c918e61a995a88a93167c33b854883af075c5de4631aade382a30bca93015f2374057460f8b52182a306d5b50fe1039e1de80e68ad30cec36d8d5f0716284452491771eae15a48e887970eba243417089890a1220a43e483da87a72094413890d07f20f4a300c59f213112669c583ba826304c4416402b8b3e357c2e885cf240229243008499005518062cf8d5f149248042e8852b0c0626d459545fb84c20abc4cb45dd844a0d822e6c4bb0279030e5c380c31282505220bc9d9082e0d2c4a78de72992069c2c6420187b208045c545c391aa170c00245af8d1238e22bbc7e517a90d7619f802f06ba1e322b9cc230fc230922b4c59f0d0650322b2d38d17d915360c086f10cd9152e36f85630ca115162dc86eb0c19148e0d782710b3a148a2a0c4cf0242525c36e45398de200620bcc1790cd914d6161817c8a473b740cd451baa5e03f484941ff8b7e07fa289c33b12ce26244ef953b064913ae2bb852289cf09c419c8ee089bf022455b44bd8a3201e41e2c3c503024a42256c8f11215123e3f08c50891701e4895866c89071b2c3668c2c8557146c1554419849a01da1e8d0c11b1a0dfa1cac5b128b5062628a809081a70624069434992a623f45fa83ab178d0a3e0fc86310ffd072e0e58d288507186c2d89215096a20344cc8df72436144c03b8283051e58ca125c4db08a6092c51784c10f850d1e0d7859f102e002426d89c713ca4a345538a69086e20b402d868304350bce25e86e8836f133c31088f1113a1fe42cc889302422e8c26a84ff0e7a014a02fc2f30142402c43b86b500be1d7c3f78d1080bf0d1c17980a10d421ac48058877036e017c0d141b7835e167c09188170dea3cbc4f889e5154a023c374800909b60d5c19b80c112ea0d2443f905d036e016a1a4c877266d0d1e805887708310cde3ef87fb05eb4f1429442f38f56095e05082f3102e0024241819b04ae39146f34257808614a486e892b0f96399412b81a307ee1ba46e9808e85e70284241804300a614a42cc8881125a205c004875509b619d435086b120161c1438381af05960ccc43b82ad0b3e233c73287df011e0d1c39d834911620bd418d831505e6087c67c8a831aaa33f466e8f2f1a1a48c4415916b1c620cdc23c8709262a1ba21a4c08f102e00242bf84f9092e54948654347835e167c2cc88170012136c234842d297e0064455862104e20e5436d86e9127a4a341a4834715c218e430183d0890722043aa84831ae218f4294818b0b32402c245833310ee3a82245cda5035e07e435093450b3e0ecc79f81a28907165c35a913e8903129c369439584e2066c2cc842d061a110c2ee865f081638440868529165e0e845318fe1072a094412e93d1014106ae2c8802306a643c467582c30356103c2bc92bf0e8911be01190f119d601cc29142bf83360afc6c181a288db23c4760860c88cb009c32f84e3011e0f84a4f93b488c71d843b78fae88c31a7c0a8940b0666218c0f7846c88b3204c14a444da6664fec048444b91c21dbc3b68ff4886b238c9fd80f0885714644234425869a0dec0788a0726650fd61bc88e1266612a43d343df8d023d621eac08b18f50f160bd83a921e2060a1dbc3350f5a204c01843a98a421db44204263887222341318b04873f09844cb439d8ed63f1a176c8e10eda060c1f94293a7ee0a4a11bc2ed0a324e9c03c866b03b208da1c6c2bb10760c34332952c86d7147c186436792ce499c29542df8a3e1c545cf82de86bf3c343b384e91082147c2908519061a0064197d3ef02f90bb63b388a505d9039e0fc863b01cd0a1e0228099050d0cae42084d10a3201da0b0c187008903060b080c1057e0c661458aaa861f24d478d872081830afc0b0839901820cd414e430b887210ec3ba4047808e09c217bc33505ee379a14ec05110261984177829c857f55dc19581a2846f) (ReplayFast.packedGroup 6 0x1fe4138859d0a5208ac19c89c7196a57543c786c9092e1734770404582d6011410ec899006a1fe431d85990652233446292e705d6396c39f41c7915e23f2022c0c1038e05ac0228d1304ad071e0b580c1038e011654e84cd0089071e00d87fd11f902dea2087f9016e417426a416b803605ac1f180a3006a1e7c0e38321035e066c00486e90d0203841fe8b83123d071e0b58899038e304c3208f2914da2f3a0e3c3e311321e7c01a80a314da071a0b6c59f1d623004602874f02d9071e2cf816f0c1a071c5df93051761071e758907718021f9c5e6416f8036313ca988bc718120eac070833b1e6505ae0b78221003605ac0d781a306420ce437a816f11e21fe426786210b321514855859f0d0203a20b5c01b0182071c0b7822100360304104816b02de03041328c5f17921d3c10e42658182344c00d9531178e087619c816d0b36167c3758c7683671bac0d9416f818205bc04781a3035e066c32f8271043a22441328a6d0a510a16207866684cb006c19c832104563c843408214843b0ce40d782710b3a066c047800907c21bd418b8a4b265a24cc9bf416f803603040b78209989e344c628416f82de03041048679043908260b5816f112203046898208842b22443b387f90b32409c86b82c5065a01dc0a881f72b4e05cc29c4209841229b400d87fd0691082600d91c914da2f7a0b7c01b018205ac0b781c7983a344c60d416f8182071c1048c5118be336c5e4874f02dd08260608d12838f006c6279531178e54640b7c33902d905ae00d80c117ea03366898bf680fb06040ba92bd02a1017e4a991c4803701f4732807d115a369403e912d019a023c37a826507c200240d781a3003614a403e859f02de197c02f816b074e07f20b7c01b0a5201f41bb82e3014105ae1f0859f003614a403e805f02de08ac19d8af713e23d140fe40cd84ca01f400d80cd02d6096410a81c704122f8210ac01b019a05ac12c807d041231420e3c0cd038e05aa104c3770abd071e00d82591e5105ae0518bf6819b01f400d892d018203345eb8bdb17962f3c3a783390b3e16640b68bb103f2062c31d816b0e0a1adc80587071bce0ccc45588b1297e11a20b6c0e11e65033603e80cd17da312c609816d269230020d6c30d003207cc233416d80fa10cc6618c4902da05ae31d816a82db01f400d8053177e41dc3ef859921d60a14611416b83f2062c2cc87f90e16402c2939226819b030479440ad8fc62ad4050407d9b4a01f473a80cc80fb071c03e81c7035e033400d86f502d60f8c684814b015a167c6f381f1213e05fa0b5c1c70dea0f84047865f038e06bc271801b0a52136c0668265035a19dc2cf86cd02461ba417989e5138e22244438a690f2e3ad410d86510ca6142c0b6816b00aa259412a8208838f0334210801b04ca179c0d681c7125a34240a58d3f1bce336c84f821517ae2f545ed8bcd17a22ec43a782b58d963b0a10ac01b019a06b40e3814b084234fc4968cdb1a12379c84f9103056a0d042af92f91af636842168447042a3b343a58c23265a2efa15acf291801071e0668e75019a06b42f382650036071c5eb8bd517c22f6c5e78bcd12ae1b343a7859f1e59071e1d18f2905ed06b62f38416819b36941a380cc82430ad41f040cd824206bc0d184e3003614a426d808f019a0f8c33b859f035a121c33280a104e207c416a41ad8242023c0d18339003614a400483e10dea4f143ef87e30296028413881f125f2226447684ef097606b2066c12100fa048432f808f035e068c271801b0a52136c06083e10dea0334374826508660ce433b859f0d9a58a44f389e51d8e17246b5825507f60fe4900802e819b048404783e10dea00242718265078e06bc0d1801b0a52071c050822b067219dc2cf82bf0d9a58a419b89e7093a35ac4f48a470ba219443298509076e09c42738663098603344dc8a30876f006c05b88f112e2133c46f88e31cce06b48338e0f116e1042090c121068f21bc00d86231a7e35c42118551100a1e849a187a885ef19c462841218182006c17b81210abe23b497c8d7b1b42226422386070afa3dec0d642f782960486060801b04ae04840608f028243030400d8120856b028400b8755068d095e628821d9e522f82090cc3d1e522f52021c61d14d1006e4b08043003604842048257185a30845f383e31b4a00d419c8c0d1d3a08742278bb884af006c1328257076e028c6d282f70182169419a8277102637ac71f8d71089e0ad41f592f91af61cd400c43eb9e4a0faa15acc3d18260ad45df43eb91fa3c3c3508c14876f048400d826504ae16946288c4718be2fdc24183390e9e279c4f4844f22810bde00d826504ae1694090865f03e21bd4056817f05ee0eda12bc1211b4a179c01a885f183a2fdc623867709060c64857401b8086102406082570242006c7818c2080371024060825704ca19c41f585a50aea1d3c6d288fb12ae006c60845759e063102208c4110cde0c3484e8018803710245f58339187a030412b8f33198e0bdc1de801a881310841d88e112612379c00d43eb84ae179c06083eb225a431c7818c3e87d744b42f3825701823c3c338401b866a204c6f583191ae2006a12bc07d011e1bd46d2804304ae02840908271035e167426d84e303e20fac43f886505ee17040cd81a31d8610221f5c12103e2095c0508271035e)) (q (ReplayFast.packedGroup 6 0x1cac6ff83bf14f5018600d862706420ce418b865f011e1d34271868b09b603842e989830b461684201806105ae27fc53d8ae102123f344b5838f087201543e78d652315018600d832109c61a2c19c86271306100c1fe83170cbe023c3a684db29be098c08b82f705a6205c112918b04c2276c14889f6805f1d3434583d704561f8ca6f802f062e473c19282e113a629ec5488ae112fe27b452081bf1f9a0a24103849303ca0132017c8d5067a0cfc030802f1f7103a600d832109c61a2c0d1808f01d20f8c01a82dd00121ba41fe8eb1123e066c56a814913ea2d5c29440e980361eac19084e30d16068c04784db0c4e03a42948339062e05240cd80e102da088400486f509e6045c8e58ad50fd6168c2d089f51532462c272416d80360c84271868b03e225bc138414984b20a1a08bc01b0c4e0c84271868b011e00241f086f508ca25148e585a312c503a600d86270ff20c84271868b011e08ac19c83171be6100c074822100121bd427983df15aa16e44fa811706a2066a074c01b0672189c32f832109c61a2c26d81f104e216740a482972616453453d8ae1061624e2042c0c10036021460d80291c263042042c01b005202146278e1318790216014808501d2006c09c83e3006a3c940ab802706720f7c787882282af006c140413980361c62074c7f90052021407483e3006a226416e859f027205bc0b68f291c262f540ab8bbc82df006c0b78f2917be055e12c93688273006c19d883911f503a600d80290e31038e448835e810b006c5fa8e1317d5015e1f6952d11ba39ac824404f86c6379448f404584b23aea014c085011e01140d781a30052030400d80350672002419083e30d02167c2cc80a10e9a064c02b80e1009e066c3ef87e30c7614a402880e90a01015e00d833907c6167ca598320809f0f8c2cf80a10e9a036c92889a08053030400d8045010a023c050874d035e068c19080e300522164201822d06c227dc4f889f5196a3cbc56a878f0b8e247a014c01b01c6021402280a1011e06bc0ab87e30a52197c2cc874d03460c8426d87171d7629b443f82590336038402b8621057e09b42cf86eb2ba61d1c33a815103c6218c1f0804f13ee27e45538d6b135a33842eb81390a6200a2027c0e11e8a462c3c288110bae25ec52b804f25d509b60708f2f24ba27c43c28f4480af006c0d7819b01c20c8426d82710b3a292c79781931352296c526805705c200a44de85232b71096619a83bd0539038e042836e80c30cf446a806119e21a5407182590589055e00d865f0142068c047832102ae0dbc17182bf04da2164201822d06c2356c67c42bf803618842cc8321080a1a54071819306c6167c4fa86eb15aa574c3a3891f02a2212c004833303dd09b600d86210be216643a6832109b60afc2cf86eb2baa574c3a3819b0cea078c07082f71c76462c4d48a9113ee04e465a95db05c200a4516826c85ef168c408802f05a6175c6b495da85c7006c0d1832105c6006c19081a3062e0bda18fc69329ad0c5e202869501c6260a17bc01b0c4217c42cc874d0642136c17b859f0b46168437595d32baa1d1c33a819b03c6535c07082e1064a25f4516852b1c7626a4548813904da013a17bc01b0e9a0c8426d8a4b1e5e27fc5488ae1150601b410e95db05c207242494259880a1a5412c85d085c7216416ac403045a38ba162cde31315055e00d80a10e9a0c84138859d02ae0ce47978a83149a27c416281931342216415f4193880a1a540c942bf8e9a3cbc52689f1058a2a0c4d082bf12261772162c0db240224541b142bf8e9a3cbc54189a1005e2444b14425994ae321c4fd8ad506d21e1c48f4157803609c42ce865f01421d3419084db1b7a055c52d8a9115c21b9410e83e50672193c7978ad515064aac67895db05a5087644693f082af36ec6af8d9d1c76292c9558cf106b902160428c13008a30540ab821d183a304c79487a5179d087600d8c1b12a63b4a0abcbe5058a1902042c045010a055c0b0c7a527b5055e04288fd01461e9412c411582f6425c1e24085822a1884022808502c2314410e93db0fbe166462482e302ad0456022808502c2314410e93db0fbe166462481570c7604520abc01b189e254c0ab421d803640146274161808a058410e82bf0fc21f9c17b42bf808a02140b0821d05aa166418b8c590e9a575401d86eb292e0ef42cf832d057e2f8218bc2c51a050bde31d859917b2204c171c051153a14042638e5503150b5600d859918ae1f843a695d500761baca4b83bd0b3e0cb45ef82bf86724f147b98d88843b02140b082c50c76166402282bf043a1f7c9ed811580a2045453642bf82c2021415f82c587320964714818b1a5a3aea15fc01b008a0a067878c5682c3021402280c102c20a043f08bc10b063162140c161043b340c0b5cf0f18b1058600d941918ad03ee31085992ba61d241ee9496810b2fdc0228565003640145fa404582d608740b580b702c201140d1808f02d6433c0608529003609c432f81af0642136c00d822b0672166431d87f91122205c092818b2baa085481390d70cea1b2403d831f0d8a063413287530ea2261c008861312f628f44db804d010a274c52d828101f64202042c59d1abe29240018057010a3c1a132c59d282e2decb144161808a1bd400481af0346023c0b5863b04ca01440b042658b32) (q (ReplayFast.packedGroup 6 0x2b545678a871e723554ae58f55219614a4112833903923cbc23a83470d9a48842d68305110e015223fc157011e068c190940909b600a4586909120aa018c51e85711eaa2a0c5438d5519ba0ce44dd8f2f126a338436a847f0a1915c611583470a51159e0ab8029011e012411080a082fb28842b381c30ca505a63b388f1107e1f74460890528620c340be401b803605a21a4c01b069115ae00d86c28acb006c362448d803612322a2c01b0b150f0e00d83c28353006c0d4454180362e4a293c01b2a310af600d82bc8a47006ca9844ef803621d2273c01b0d9d137e00d94f289af006c41c44d58036208a266c01b101d131e00d915c8987006ca73449b8036189a24cc01b29c9121e00d95488907006ca77444f803648ca223c01b0ae110f600d87fc8847006c967442180362cc220bc01b18b90c8600d83208823006c5fa440980362f1a1fdc01b18350fe600d8c5687d7006c62243dd803631921ebc01b18550f2e00d86c6878b006c43e43bb8036313a180c01b17bd071600d8c088093006c2d886270cbe138c0d1832109b61eac3a6804900120f8400b940908f6058c56a8ad7159e2a1c7958aa71aaa33fc3c58ce122d608740e2893482c74884a04874d161a3c7c848867507060b844f180610d921b5436b866b0926140c5af8ce106024dc45524061a08a3f2c57092b92b3d012600d865f0e9a189c27181a30642171440b822701d61b34024942320aa488453d8ae115aa222c4468939150e01843c58789044a0eec00d832120aa2b3c51084db0a62126c8d481630b5a070c02a40498036138c32f86270642215c0248ad5159e2b647958d5514fe08741ddd08b00360c842b080a881df355410480ee8093006c190885710b2138c33d83c70cbe189c26d9091123a08241c489b7064a1b343a6804914f62a44570806d043a0d6649c85bb1e6a124a024ca270e9a36ec0249167149612845fc8966809329241c58dbb00920d6c1ac8b9726dd03ae2d882bb022a0c3437e80ea844f006c3a681a30642136c374833b00060ff45488ae100da087484484530112124c4ce89e3044e0eec48d80ff1c5e2b54567926f13ca35049b981911fa50eee1fe833b10b208248488691159e260c6f98d4103225382113c01b0642068c37483fd09b60584104891b01fe38bc56a80d7045a2a1c3c8420990b210f20b0c3fd06761a4406e898282af006c0ab8c4f041200d401382271e4a4ab41f183bb184616944f28ad5078a058447e43c58036313c61e887520a90eee0a5820887573aec9fe835c8413006c0ab820886d716cc08a82bb06d601e215dc267022a4fbca9683ef05760d4c03b85210d5201e2028c61b066a01420abc01b044e0eac0ab882311f50b8e19c874d064a0e0c4b389e3044a17ea0abc157014640241d5822700360f2a166c22505c5099e35288610979051608a83ef00d60c341cd80eb8a3e19ca028c3bd059a0514028829904ce03aa1dbc39b0ce50eae0ab822701463c3c3d2801b006a315c0138f2507c64f6c5ec814b184a16949e2416b8c32425c35981f7081e0a4c3a141198b3229b46e1811882af089c0ab816b11f50e9e31e828f27dd065e00d80290c5a16645368ebb008a04642f7857f259e065c26b43a38b4a3cc21cec69d0dd64d1a1b7c0fb06d34ff475d435d8c5a29b4aa5929082d7254c0b54117a52223144638591022d0ad62d9869d0a9a4d1c0dc86ed07ba006212bc5a50b4e16a434e860b268e1f246fd41ef81f64eac35788630666095c0f790cd252109b607d93fd04af166499f80fa82af055c113c01b11f6089c627887512a60ddc6284227803623ec1138257006a189a12bc227112229b41364227803623ec014822707c6028c1ae889905ba20e412b81492062203c14889590006016452d81d68523006c2d29531188a0ad45e34257803623ec1ae822705ba20e4051829112b2310412b8bd486bb0ddc113426d82da00a212bcb571ab63bfa0b6c62d02d9089e00d88fb0052189c136895304ae0cd4316822684db006c47d862700522fd4632953105220ce4134826d029230ac34e8bc705e3043417f429180363ca45ef416d8ff216640b6829127560bc417588cd20ba07cc2b5435191322192162c61905890d1e3fd8ab51df6133c69d803d12960e6a19bc22504250ca6014869d04d90c2e42580e3004d0bde112877905c70d644eb8a4a85af186c00d85b1044218bc77d8d3b007a4e2c1dd85eb20ba1c442a8858f0d864b3c46442c58ff616d447888911bf219a41ce9431292e046c30842bf9ae635542d286db265236cc372830509bd05be3fd816e850305f400c42698ff618b42cc919704d20a042a0429d956a34ec30d8498852757d4a4b42918ff205b42cc922727550a1e63c882d059e101a140cd3b02364172136c1b901ca29b212cc59103cb07dc142416f9096009c448936882db1fe4316818b2a96014c82e8187204e045e196801881d316643fc88c4810b1bd47984061880608b495a4029818200a2017c22500a900a604281af0052006c19084e30d16068c04780e901421d3401783e3006a167c00483390e4e3cbc0cd8a8312e614a412c8318805f006c07480a10642138c34581a3011e136c32f8627005e14a4409833500c2066c145825900a20b341de82992c5e2324330829304ce588c10f93c70b0a54d47a081e30dd2) (ReplayFast.packedGroup 6 0x350479793730c0a169c2d48205086e0152017c1570cbe00bc014815703460124047832100120b5437a8051011305b4036c02904d20122028c5c50346136c38b832107c221a45708a91001202841ce8017166e3b7c0368d0d043a4114370893f08a6277419c843320964ae44b38130805f055c32f80510052012430c85b102ae068c047839d01121ba40b5802f11e60b143b38891011500be047808906420b54050874d0672098c054891923962b5456785ad0b562a1c79c8f2b1aaa1e2c0e4806d005d02a637488170642136c33a86850d0e02a4042819a8113205c2d8832109b60ff40448e2f014208ac162852881530a3c92b93ef052502263a6833b00060ff45288a9115c238bc56a8acf00da08741168225150e27946a080892bd602b2028c029009218642d881570346023c19084db10960e7402888f3058a1d9c448852901521ba4045cf0d08de022c268949709ea05a49d5845f0e8502a611580031e8210cc4e98ae10d0e24e449b8dbf04121b8417c849280a300a402481570642023c1ce885710b2205c0d180a10e9a01440f78108810b0b4c13183390e9a02a417189ff15220212084c1a30642136c374859306763d0456a8acf044a27946a080ad8b56144a028c08f01421d34190885710b2205c26d89170d0e082416980510dd20ce413183b50a520e9c0cd80a905c619144ff8ae11bfa042424940a991ae271c5258fe119820216570810900da0f92028c74d00062a44570806d043a10cc6b184928093055c0d1804900a200d419c86f507c2002403284e306420f8c33d814b04e216944e389e7010a2a9c5238acf1c06247c0b283f707fa135c1f88ca7053e21fc41640898676472c4b3854313be558a028c157009200d437a84e3006a002419081a307c619ec19c8211239501260288157009209c40f8849b0cbe138c0d1808f0642136c01485c501521eac0b186e9044e03bc1f086f501122b8c5708a871b3a0f0c9558b0d2122018c1698a2905ee1e3c19c8f57094102260ab80290642138c32f849b009207c413881a300a202a43d581630dd2089c07786f507c2023c26d85c5060a24d444380ad15aa2b5c54389f5154e0ce480889e512760b6422983c10112169c2d4899b147a278c295822523161e3c1b092e9080610144188fd325724412056c65f093607c449a80290642138c13887ab02c61ba40d1822701de0f8426d9011047102a613881f10936197c271808f0642136c2e280a10e9a02a400483e1002e58847b18ae315c21a3c3488a871b3a2a8c1e192ab19c20b4c03182f71452438a054c0a90dd21d3413881f10936197c271832109b617140b0885910ae1e0c0568ae315c227d479c8d9d21220e244cf833914960d942cd85a51fa6589415d40ad927210b405684050d220ce46f940a98936197c054832080a3055c024827103e2126c32f84e30346023c19084db005201443d581630dd2089c07783e10dea053456a8acf150e35547aa8305126a0894443833920223cbc24985a70c1d053604781a3064200a413887ab044e03bc1f094090dea136c1e18b0d21220b4c0a68ae315c22a1c1668f54829b0c840478b0d034600a413887ab044e03bc1f0940909b642440a682d281df205c0778acf1aaa24e471e842d01e20aec33d85a502f9089e3d5808f0642136c4258009109a0c2c3b388910cf6169442085030ca229a45248a471ade2b8456c8305126a42441048ab30ada223a0b1c49b0cbe032e03f81a280a3068c19084db0b8a02843a68051078e032c0b083e1002e58849108ae10b6636740b1416181de2b3c6aa89391c7a10b407882bb0cf616943cd40ef82b6415433a836a81971d3400480cb159e355449c8e3d085a03c41d182ba81970c8442b8859109a0f1c3a684db21220b4c4ed833904c60abc0658ae315c227944eb8225073d032e679901107c902b671e80f101de0aea028c1a306421ba4113888108f5012624d81570cbe138c0d1808f064200a402487df00a2028404381610dd20cdc294822b015a1dac3b48d3b099e0a7408d80cb276219d419c883f07ee37ca19bc1570052023c024805101421f7c19a82d685b3261464c83e4829b422c11c8935126e1b540a642d785ae0d1a0b0c1570346023c190802914a22b544fa8b570a52270c1a3408784420022028c7df0936197c27181a3064217143d5874d0fc614a4028808700120f8400b816124420f1c16c8ad515ae2b3c5438aa71aaa45ac6708cf3208a2cdc67786d70f1e08b419b42d9878e17c419084db25562c34848838300c60b844f18a3105b22b8c5708f2b154645ac67092b91b92158c23c84c0810f066c3a681a30642136c40b808702c20f1c07590552442508c56a888b111a1ebc4ff8ae113ea0ce40e4839308a6124c082836713ba08944ca8361059e0aba0b0c1a306421ba4054c00313fe11ec3d780ce80ff01fc1904087902e0c8426d878302c21ba4075808715aa2b3c4fa8d551a6203ba043c6cd064219ec26d816110ae21643a6909104120d640778ae115ce29fc054808706720b8c4f240a989b60c842dd80a881df0824366867b10ae216467983050b7603bc2498a7913650d6653e8ae319e60c141ac416180060584570820919e642242198493111a24da024c49b02ae197c271808f00520124050856700120f8437a81570346023c190802908fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2174396800f090a12dc03f85370d921b343548178809302fc40284b50b662c548da88e10ec616dc0c18b3d048e10341f940078b6212d4402861b000e012448193bd1de62c5403488e1099608ec2db405d900e217402e848506a502165fb806d9a26104202ec80710ba017400780f080a305ec354848a809f1aa43528076809316c430f846a805f3ab4169402982ae00a4024802f06ee0282017c157005200d400486f503460124047802f008b1e94294402f86720f8c190822b15e61f8c8f183fd0b4a1ba41508270805300bc0ab865f0092055c0d1802902da0ce402286e901520e9c04486f5015a066c1788270808b055c062806d04e100be01787df02ae197c02481a3011e0c8426d802901421d343f185290b3229b475d804510fe212c0cd833900a21ba41d583e102120ab421180850cea4eac165804f080a02ac13886db0b4a4d6c4f2843b087229a4540865081574eac1728d2d0d5e18b40e9805706a60c343898b8707e5013e48f804f15aa2b5c06b80dd13ea2a9c1b080ab19c1021619a85990c5a05a439f88350c8501460d183391d76212c536887f0642000c1fe843313fe2b8449e8cb30d9209c49a3839d06de19d432683e0808313443b8402f82ae197c02481a3005200bc042804100a209c4065816d06721ba42d2808f064205bc05483a707c21bd40cd935b23c6271c497843b045a0894553882d0426142467040cb82ae01441388049005205b4062c1570642068c00189ff2b0205240cd408984d200a2028c02901120122020c1570cbe068c0478321014201441f080410a525494ae5404182ae197c028801707c2002404780a1010a068c02082710db616940b0815704e2169436d801707c2002404780a10e9a068c26d833b01962c4c0988675148e086a020c1570cbe014400b83e1001202840428049034600a430c81190dd20e9c19c804127561abc35983350b3229b475d8813055a21ec02b842d061a3314379825124160a5202bc2e5081a06ec3988056808300a402486191c5a0c3402480290c320e9c0ab81a3067216c419a83e1011e0c840b594970dee058c3a4804103ee059c0be80c5078905f617295a9032a0fc20b3c1670051058e2cb93ea808318641d3816b292e1d24005804102fa058a0cac02106a505f619a83f708ba116410f8fd91ea905ae71687430e7e07dc0f9859700324fbc03b82b300ad05a61d386190b620cd45368ebb1026574c41a9497061a0c540b181678f2a4fba0b1c3f10efe3e720b0c3390e9a478c9468131138e08b4112843b04262a9c71841198052012430c8157011e1d340d1832100060ff45488ae10232058424b8675219631c448f4161aba61b246c2405182ae023c050865f005e02141908049034600a4028852902c209c42d2874d076a244c9e2408b8c5a16640dc954b03164d1c0fb80530c8615f484b90bb011505860b081ef0dd10586294808f01421d3419083fd0fe50146024802906d201420a6c09b112a13d2042c049005202140b680ad86520122042c157010a0f8400481a3011e028405693850a5102b60428157009202b4014869d01961ba4084c0ad00521a740dc93471d76065c0fb86ed094e12c403b830d0c71032e0ab82710092068c190800313fe062cac0819a815b0e7401440858052012434e8157073a0ad40428215014102160ab832103461ba41fe833b0092023c014808515e60d74294408582ae023c3a6832103461ba40018a9104e2475c4e9833b09b600a42e2885700a214a41158b57037e27dc4f88cb51a823cbc4fe85a7010a02b451284a0815b0c840d186e907fa1f2424981670c0902165ab89f11a8208ac42b88590006274c104843305a627b4adb89d706464992028c04906ba00a2017c1570cbe00bc1388051005217140ab81a309b6012438b808f06420f844348ae113fe002416a86f5010a1b6c2d28b1f26520c1443f8017110e032c37481090a5208acae58e2f23c62a0c202833d067e28843018968810b012401485c502ae068c26d8717011e0c841f0886915c227fc4e9800905aa1bd42d9869d010a02b4374854d20ba0424294822b2b9638bc5418cb519ba2b5c78f819f0a6620ac4188889110e4f1480885a70b52264c9328054821301240ab81a300520e9c19a87fb10ca066c83c83c513224fbc172842d21ce202a056c1a306420cec5288ad5159e17d44f2408587c20284041904480a3055c017865f02ae09c4024802900a2021436d80cb0dd205b4054c891066a1fec43288cd04b2425a042c21500910146024815704e2068c0478321005202843a68051015a1ba415a86db0b4a0214342891924c22b5429894c0810b055c13880290092023c0d180a100a202b437482b50b4a1d3417a815704e200a4024808f0346205c0508051015a1ba415a832105aa136c1d380a90336425c0c68084815b0c843a684db0676000c1fe8a5115222b847178ad523ae089412b89e480a3055c04780a10e9a09c40d183211096216402885a5015214a41158339149629ca054cebb0091022e31693470b3206e4aa5818b21b607dc9488053116a521a028c1570642023c42b88590e9a012438b81a30052171434e836b0dd20cec0018a9115c2475c10e808b0a5208ac5ab84331e8227c449c80511e5e17cc3df408b9d7a0122028c32103461ba41fe833b09b61a5c0e0819513e2) (ReplayFast.packedGroup 6 0x19e0038029010a19d40178d130822071412083fb0b3e0cec1fc88050b32010c20b8755157a2bdc5488a4d01ba1f94b1485d10602125c07080670811037620b83f920ee343420484bb153a1262042c0dd000e00a41208805005e010c0c58085020f041c1ee811798162f247588c1c820f1804083833b1a260fe41eb84c3082e1b6c3aa9298820f344c0e240dd800e00a4053c6210b324cec39f81f7292e37dc044c32d036900be0038029005e031404481a3005200bc00380dd06421ba41fe833b036602e413881af02ea19d400a80a681bb02240d18029005e001c82e83210dd2000c4ff865f232209c4ac080a7814e066a044c029005e001c04480c58366032c06281f30de211040c0807d03c2047c1a940c58fde417406e81f7018903763f7905d016a03166fb88c5118e165c96c40b58d46103c0b980b4815b080c9f7863c811302240568bf718162404014802f000e012462f80c5179230b41ee800314b626a41fe8b350b3202e460e8cdb01c24b0c00a819306c604cc4d3853d0cea27c43ad875d0f26350408387c0818b00a400380a7005d02260368007005e00a40d98d1307ae02241fd8599014e102424390ea814f1664aea818b0de21a8c0a8905d014d01263f783d910ba415c2a7402f81520374050865f034603140038029005e005c02481af0a5202ac138802f07c200243b980cb0336045c4ff811986720ada08bc59d0eaa357c5518abd1b4e3a54415833d067e14f4089c4731241037606280070052037462c802f009204266bf8be081ff166421440dd81ba344c1fc40dd818a00a4003802f0092344c06bc3010fca06a2065d5d503f2062c37686f102a2229c00c402f8ec2217408a82df061a00bc5b592910b7e153434f838d02a10126101880700924fbc3518df70095031605480070052031462c8bf71816240460e865f07ba20141fe80ab0166336c62f875511fa3cbc4d387e513e203845f08d0517920cd410f962e818b02a40038029018a068c0d786e906420ff419d80a1015602cc13883e1001216743aa864f134e2b54070891f05f6066a062c0ad0152001c38b80291a26108420883f907f6149c0e2833b0166130c20b875515ee271c52689f1154e25d447e87e506023aec4258df7105a20ac35182a30316137c2998698816720142cc885d008606d40f986f1066605443a240ad800e00a4055c6eb2ba602ac3518df681571bacae981b506660542054c00700ff09040144049866a080c9f781131bee07dc0b982848087217408b4007809204e402181af0b3e138c32f86cd064219ec0d18007093600a403f806107c2002405493b52442508c8d4833d067e2b3c443888915c2142c02a8a211272070c939407f8272010c0d7804909c6197c0d184db064200a400387ef0ebe126c19a83390152217403f40a98b3e1b3419083e1001248841ef88252351012609c832109c6010c0d7868b0cbe068c01480070fde1d7c24d804901661ba40308069001209c40f893b50b3a2b545678ad9190e35bc6aa8a7f1d2a1b94182865480930c8427181af0d16068c26d80290fde1d7c3b9804900124ed456a8ad9190e29fc054805d04e20ce48b190711e8e4842054c33503460c8401487ef0dd203fc7a080e1043e58bc0cd405d91e2335c1cd805c811302e4014406991e2383c56f830d037a025c380805c80c30f6459e8ea880bb383c2dc830d00320604339866d0432151c1e54049912221741af82011d51010e01480b9000f126c014800700ba02cc09c81a30cbe06bc27183210d1614a4050804307c2002400b8755276a374456a8ad7159e321c7958aa71aaa48048b58cf32c42411417e86d704960ce48ec404389c60c8434586e909b61dcc0218ae315c22b9c6438d9d2a6e29fc9da891d07ee100c02440438dd221743b084e306421a2c050877319e60ce484583170086018413882d101122b4a021c59f0d9a24d4182887f1082140c0f4865100861c72030c5b9022a018420793ef0656146444b83b680c316e4030800f065a0e6a02ec007093604e432f81af09c60c8434580a1034600a402e806907c2002400b8755276a37449108ad515ae2b3c5538d55105a20ac6798ad3208a0bf428182710d921b5c24985b90ce619ac19c8a3502f6131c8ec80770a5a1432034c33509c60c8434584db100e1dcc3b0885d067201fc034827103e20b441648935011310b443f802e80ff01fc5718ae1190e23fc304407f8d9a1a2c49a830f10fe0e1453d406990ba1d842dc806107ee4fbc6f984bd043e15443d440618b7204540078e010dfa0e6c13a830d112e0c7202ec4e306421a2c05081a30052201c374859306760ff40018f4115aa2b5c4c18ae1043e2a9c06d908919e635641f080170eaa3bbc59b91d904f9012640b8ab90a7614fc39085cf0d92166c2cf800e805f04545b5884310820cac1d482c10a3e103c140400f822a19cc290851f06a64a0a003c139093600a40d1800f01661ba4271865f0642001c3ed8009002e488402440078dd2001c014400f84ee0284271865f09b60c8424d8773001e0f1c141827103e201741f08009002e58843aa8ae11b3a42442ef8ead005e0b844ed8a9b0fda018202ec0bf00b900be84885df005d003e05084e306421ba40018ae1001e09c4b1083e10ec22174353400f8dd20c84007801708f5003e2d888070ec2)) (q (ReplayFast.packedGroup 6 0x55547438037828e296a019c3d70d9610843aa8d7f12f20c042168807066a0ef418c828b20f20af200ac0030002028c1f18029002a226447682dd12be12ec47d84cd00b2135c017c4d320fd0056001801d002a00ba015c4d511f50056014800107c600d40158015006e20dc34088fb12b201641b8401d800600041f18029003a0f5c1f586cb006602e41fc40338002028c19c83e300060f5c2d28035082e00a43aa8abd1afe3b844ff830111fa1ec43e684e6803b00a405c80010146000c00e806109aa00ca030c00107c600d4051800300561d5447d8959099a01645de8339009b0434297403791f6256426a84cd09ae01645de875500631694761401d80520074017c8fb11fa25642bb84d48057384c6204015900e0cd41de87ad006237dc0fa93890531001e5e08d7f1761000e0a58001802a00a400080bb00022fdc017806f0152180460e8c2d00060f1c01480150fde1eac00380ad00c2317c05283dd0672064c3408b350056296c891907f021e12ec2cc813d092e3c54b148a4d0eba28846b3865080571a0419c8a4914962bec0154001815201bc01780290ee6000401b83210346066c0d7940704e100de47d80dd12a624c420883d707f6102419c810d01c200dc79191ef0cfe296c6af838b089e15041a4847704fe2602000c003005e01bc0548601002a1eac00380290ee602b4030807b034606bc004852900020f82015c6811b3a14940158403123d0006190833904e21b6c044868109b60494aea800113a627fc52d8ae1009a1d6c3ae80db127a0e441c388890461036e3ae875b04e21b6c190842d125e10ec21c80db0ab21424321865103b229ac5238aa715b220bc48f829f23ed036e118819d08a50136190868109b627944f38a6915aa35ac3cb8651123e142c20284030706018c19289ef153e28a44bf87e9094601342ea864b0511000634083391abe367452485251496247c3cb8651080a100c0d280010c050226340926107be20947b2407b8c0200a43f787ab0ee6344c210841107ae0fec20b86db0672166431d818b0cea099403d875b0eba051c0088a5b1462420423e84bb0a9604f45348497261d000e054806f005e000c044811703aa23ec4a98106800700a4003801500920754017806f015218043f780e702660f745fb8c2d183a2f846058c5f07fa1a0400191ed0326296c06d85992baa1b2483f84bb027a125c78a9629149a295c3ad8a2113f61e5c377413383aa18042cc95d50c76062c364867502660c8426d81a30dd206bc00483e107fa000c219891f0b922b842248acf23b224f43ae8d4114420f4a099c1d50c02344c2108411038a0f5c1fd8301090e105c2b4807b04ca27fc52d8ae10eb61d740679427070e13f2073c029000e039c00a411787ba045c5fb4129a65231e45fd40dd81ba254c19c8410820f0f7424380dd92a60f5c7f684088113068c04486e8814f166431084cf0dba50a2037c029000e005404287ef05ce23c43af8019240a50b45a58cd709b246d200ac0a7002a00bc003802901ba02a419081af0d02197c13886db03462014037819b01c23a540838a4d10ba010c5108ebb03e649cc0b2812880df20142cc82710b4a028432f81a3031657540fc80ad00de11040ec812907c2002400b82ad0eaa2314696813282531104402885d16d6172c3d484b309520cba037d5d5031618ec402859904e2169432f86db0142010c32183e10012005c037857d0eaa37dc69684f7034e125c0948ae1127a10b4099c3f1053e0ce40984129864206bc3408d5f1b3a00342ea835b123d047e9c88934820f0c841838a4d19ba167c05084db07c2002400b87551d463cbc4158403080a0cf412d40ff88e23722053c015005e001c01480a718b22fdc06e80ff0252042207fcc59185a16941ee88050482010c60e8c5f0d021d5407f85111e62293207fc0ad0211037600a802f000e019c01440cd8dee07cc30c87ff0e8651fc86640a7800e005401780291a260fe408f802900ce0f5c36d83f901ae080c75d80ad066a4fbc6fb81f708d210b42414067810a20140538067019a014c01d806d276e4fba066c0a70c420904402859909fe294c265856500320cb40f2406dabaa07e4a99949680cf029c310824104060cd4536856503ee22ac0f2401580da197c033802f000e1ba419081a3000627fc1fe833b014202640148241010a06bc1388681002a066c07f80dc80db019c0178007005201b41ee8bf7181624041fe83dd18b202642cc8241010a30746168681002a23f45e487e50c7612445f0406d819a01b2042c1f30b320212066c067000e00bc01482411a260fe40f98599100a021406681f30b3202141fc818b020e047e42e8ebb01ad033633a80cd10ba3aec6488300810b1bdc7ee406780ce021437440dda34214a2044c1af04d60c82042c029000e00bc0d1832107fa0cec050865f100a09040d7868100860f84004801702421d543264067810a19d4017800700521664402824100ce02242088043019b071419d83dd07ae1b6c1fd83f9020e105c31d875504c902260668067000e00a41208805010a19d40178d1318b2302c4808c2d183a0ff400a8bc911fa57543f2864326fa2f82033c007005209040428675005e019c62c8bf7181630742cf83dd07fa090460e88050086317c3aa89a715ee03845678bc9123e57544258089292d) (q (ReplayFast.packedGroup 6 0x1fec01380d302d61c0402f811f01aa21fc10b91f482d7417481440d38442009c2de80991136163c37e88931192017c21180d501a5004e009800082d33544000416786020eb42044157800e055c08b8163874a10220b0d291212e232a0abc00102ae041c003415d8dda14e20abc0010102001c08b8f5112a61cbc76994fc82930004a0594d11c2252b418d923c80471a742d980010c5a3aec052879500460ba20a1cbe1075a2f22073c3a5176d011e00083350b6218648a9806f008e1164a5696230f8a008c0f987ff05d1013e00085b301ee109c122804f0002050c212841f01cd041e00f9102816f0004a338071017502be1d28bbc812b02bc000403180020ec404a4007816e00c408383d7000e0714000801f06ee1024086803507c60fac1488f7f0cba298c128855c820f052c05bc001006202dc1eb88fb09360f740e28007020e04d40638301081204ec06f4107800200c405b88fb0936001c02c852707ae0f740e28487003e0d042048107265a085429140b791f6126c003807f816e01fa0a1c0010bda17a43ce84af0eb104de21689392a3904d6189800082131a1c08441338002024c1a8407580021d9c03a884307523c44999948d01f20ae40484119a13e0002085c0010b7223c444887670e1e216c48288930a421fec1888ce682071f1c00040e5847e0772064c0010b7e08d406440758b661d9c03a86a5046d0366000875f2b8100c6018800706ee0004018800700b216643fc801f00fe23ec4a98b35181630b466d8bc9183a0d040728c510ebe0c4c02495c1203e014c62f807702b2063408180df0d0203645268c8702163daa06cc681021a0d0418385cf01b2125c90384bb0bfa254452d8a630eb61d740a38fe10c161b642188cb282170ffc0868341190235cc5108cb3252e042c1e48a812271037e00087f90ebe570480f80770d46037a081c0011096244411988bd22a2125c11e962901621d6c0a140e580020d040e38c5f1d9a1d3c5f0932d076229b419a842d16ce417206fc0010ff21d7cae0901f00ee07dc0ba817320ba006406bc32d04bd02b63fc905d1646409c211832d066601dc00c85530b11029e0008a6d01ca384203fc7f9010a029c0db949680b300040b680931d7500c60008139006a0f8c496801f029600c466d88fb12b2135c2668059188230445de81d71d861a0452d874f028d00c600080070272052c00f803507c602e447d895909de135c6208bbd0e9e133402c803080f7126c5e48bbd1bbe2ee2015c001096a03dc31a8a710bde03c43dc8d2d0699001e003800107f2035c03f40078002040c03d803507c6020447e87df015a045c0158717048216640a58601000e04645ec8a5d182a30941a08681021a04cc4d489ff14b64a5c1c98e79239a0ee413d89bf026a04dc06f81ea826700041f18241029618046af8a4b0b9e1d2c24b901f2b821e84a058077159a41aa08cc6010fbe1f945ed8bcf17a21d541a086812c52043424b85cd12a100ae47e81190fca00aa08cc001020602043994117803e0002081c07b020623f49ed87a50055040e081855e821f00041f39153013e107440a82ef0b32395c087844514724b9c262920b02b9043e00083e722a6027c20e881505d611a42cc85e50a021cc4459894c8213100448f41038206256403d88fd0fc21e9461e4103800223e43f0801f129103d6000885d0ec20ea499988e50b7e08f42ad407b800203d41fc807b01af020406b40f58002344c62c807b01020422073c0011bee455c24288e10eca1a6c45485ed0f321782070c557031217b2021c805010a010a06ec001004608f41a69333299203f433640db8002219c06e84b326a2036a06ec0010b7201dc1e5818522fe19b426e84ed2a55036e03a876110ce14649d340c18a424e9a05dc001281601dc12283f5000100a600e8028815b000460187e501022f32054c0010766187c47540a5800218b4127407b80fe01ec47d40a3803a0d5407a83068113000437581f907661894230874280ff0fe478783ba80f7254c62c8f0f18a101be000823f046a4eac20c404780020cd41d886190b6253442788e170b2e1abc3ca824303e638b44658f7508b101162478c588067126c33e402f8002185c352928e805319ec3d9401d86ae000200ac1030cad000e2a682b1003100060608001014600a4001801504e200741bb83e30b4a00d41f0833901422af44ff802d03360464022402d80c2028200ec27106420f8c0f8801d113223b416e895f0dd212ec017401d87c60c84271867b04e2169401a800907c20ce43b980a10eaa2af44f2804714b620145348ad51efe1234701891f033614140b283f707fa100c26b802d169e12d431a846a802b000c00080a3002a00741eb803306ee0fe2019c3e30b4a0ce401a8417157a27fc3d2806106020464204401d802a00041bb801500060004051803507c60074019806f00f6309460a8bc117b21a0419c80e1021a41dc790827904fe2c1a03dc60100f61d5438183391afe001c4f38bcf01c235ac3408f0680f72f0c9c38bda80df018452e81f90b3218ec0c590691a5a2b34234406183f2166431d818b2baa41a469686f925ce28e42ec4033802a1e94000401d80fe00560018001014600d41f180290ee60074300801507ae0fec20b83eb067219dc365896f081200cc1fc889911da0b744af81c50976) (ReplayFast.packedGroup 6 0x8340b580f921f1050e08b81b9028505a61208446818b031400340e3822e001c0c99102806304a4018875f07b21fbc42e889106221cb407188410d8241b463784ea823f1a9428a866a81cf16cc12f8b150ec607fa04cc07b013103462d980bf04be08e40f680e70bd9000e001811f01a1017608d81290ff6038402e81690ed206240c1825282c70fe41dd811702c63c3a0a6c097023603840a640d18252045406880028497095c04f423b823616cc34e806b043a08cc0c182ab061901be08b806f0287058c47e406f828601bc16e8006828701bc08b88f712a6126c628823b02862f8211dc0070236029a03ec44100f907462688041045e03e484b41ab835611ba035c12900d6057433641c38b6604a408d80e1043a075c0e182450a2a12020c3c179030e0c32007c07b001d06060c087f927a24ec483084c90305024e003811b01260742020c4d1049613a4186822f01f201020f1c1290236078422180fd04223c440b541538bc6533c108414382863ca2061c5b30252046c05f825f049a3c44061406f80de045ca9141378236054c220853480df01bc09b8007022e04a408d80e103c203f40a24137822e23dc4a98c5118b23d44787400f800e045c070811b0192045400781790d9204da0dcc11711ee254ca9f414d82fa0cd40d681f7212e053204bc43f05820842037c0070252046c070821d017a065c0e18245047601bc1f181e1088600841088097041901be11d8f25000e08740e180d5017a087c08d806f0372045c47b895302fa31445e48c2d03c61e2c7a88a8b135a456211dc0070252046c070821d0386091403790c1006a02fa037c14b000e04a447b849b01c202f40cb806e8373009c01a81b883870754117406f8c3201ba0dcc1b9004e001c0e1821d017a08bc05f823a8373009c2d88007038604a408d80e1043a075c1178249048a12ac28b959481cf1a9435481b901ce01da12fc1290b662392061c76f05d900060618000803b0074143425b88c6000212cc51b0001095e21a800084a71634000424f88c20002126c3d10001092e1ea80008493112c0004247895a0002122c44d0001090e1ca8000807300e4000423f90b6000211ec507000108ee16d8000829f053c00042398836000211bc51d000108d61268000846713c40004231849e0002117c647000107460e88000845b18cc000422b803a18da113c56f0001083e1078000844b007441e421d8e36000210dd17f00010866a748000842f242c000421195920002102c34d0001057e0af8000840718540004201879e0002040c081000107d61b68000818f031c00040bd817a00020a9c153000107ce3948000830b061400041ed8d3600020f5c373000107a693e800083c3362c00041dd869e0002048c0910001076e999800083b3454c0004093812600020ebca9300010756558800083a722fc00041cf928600020e4d1ff0001071e00e8406838b564400041c384a600020e0c3e9000106fea648000837b18ac00041bbab3a00020dcca0f000106de9ca80008367517400041a9a816000204ec09d00010696a338000834700744b6419f9e9e00020ced0930001065e8848000832b1c3c0004193a05a00020c6cf6f00010626704800082fb384400040f981f2000207bc0f7000103ce079800082f331ec000417386f200020b7c01d075d05b600e822e82d70dfc0004157870200020a2c37b000105061be800082530d2c000411f8826000208dc40b0001041e20e800081db0dd400040e7848a0002072c23d000103861d8800081a70ecc0004099817e000404c85bf1f8501e600084151edd000e0a880010696045404c85bf00f2000c28c86b88133000408a82c31c021dbc20a88610855025600083350816362c221955080f700042dc840b0696051200fcc150fc2304a003c007003e045c881401f8002020400f87a50002001c00994fd003e0f8c0b1807b01ce1a040578959006a0cd427988f715aa1f7c3f08c870e5e0c1c1a8889901aa108c83c88be80f70004040801f0266007c00380130e5e058ca7e87e111ee25643d280ae807b000440084cf18d6186c04a862f29d24294549401f8002001c083803d02ae001c00f80131ea2058c4a98001026a05bc0538ebb14da0fdca05855510fe417448d817514de04a200fc00102ae04d401e80070732007c7a88163015e017c228807b1122026203dc007015e058c073868b1ea2126c2798ad5159e35bc6aa8631074a01ea04cc001066a1fec872940b0132034c2648df90d820a344ae40d380020cd43fd90e528161d9c0b4813501a643a481984e1051a23241c080ed212d034e000940b01ca257204cc001066a1fec872940b09120cc40c3801900ee07b4708405f800205a419a81350ff6024c32c802700be502c0e8405f800203c42ca84b1119221fc91086a501c100f60008007020e055c03f80010936001c009816302ae04d4a7e8f51073205a42de83350ff623c4267822105ae009c073803d11c24ccc66b8dd71c1e481443f8fe900be43ec0e793931b4605041fb84a504921b4c56b85030a2a2a9c67092211881017e364811f073500f6000800701ce133c0b18135073205a42de83350ff623c402f809902d6076c08d81cf007a4e4c691814126ca51a414695108133000419a809911864f4484d945d2a1a0a3424a405f8b7a43ec3648221099e)))) (q (q (ReplayFast.packedGroup 6 0x5c1cc83a1049e07f2013c0070142097404787e30866009c1f08017198a00be1cc83a10076066a013c007011e1f8c219874d0112066c5608a0319823bd443f859901f657b40a84023800e197c37484330246007c0d780a1011e1d3413b802307c2002400b802704e2193c2ce8aa515c60a6c098928d10562a0c15182a9054e1b8c52a89cb146a05b4974878e804f00743758a6d2ba61a7c0a4402381c200741278175252229b200fc007003a023c32f80a1041e0e740cd8271003e000c11d83e10012005c29487e304ba3f945488a9715463f848b58abb053e10b4108401f800e00741ce8271041e066c34e865f01421ba4091801f07c2020c6c28ae31e720adc0118528803f00741ce80bf0d3a16cc0ca80a4803b003c003800b011e197c05084e30936007c00e81af0d16009c57089771b3a09c403d84f2804f001c08d8027022a01ec0bc85db04e1009e003800b025202841f08009002e13cc59b8ad7085a2a9c1f6829f22d50076003801f0936138c047865f0142009c29487e3005e0f847f28f2b15c60072017c0eb01850076003800f0016023c56a8b0d154a02843a683e10012005c27983c30d220072013c007003e16cc2e2811b0252126c050808f0e9a197c070821d017a075c0a2821f0d4a099c11a824507c2002400b81df029e047c6d486c9085a0c3449c8b5f0ab22b8c543818e803f001c005800f0936138c050808f0e9a197c3748123003e06bc01985290fc609740178ae315c225dc79589e51b3a3bd43df85a1004e222c0aa4033800e002c00784e3035e1a2c047874d0026066c019807915c62b845738c871e7227946ce8a7f246e4ed4586930d004e018c3c08811148a175c130812f040d01e6003800b0d1610cc047908919e624dc44687af07820f94522802715aa2b646438f3914fe033c959812b025a175c24f8206804f001c005808f161a009a019c0070016003c345808f0e9a098c18f802f15c62b845738f2b13ca367453f8027150a20448af83e4805f002c003800f011e1d3418f826308664224679893907ca0f04518802715aa3cac4f2896b2bae3782013c0070016003c0479237261a0b4a00fc00702461ba424d84e3011e197c050801f0a521f8c12e80210336072413881f11bbe00fc5718f391e564acc2fb8de08043001c005800f011e1f8c131825d08660e845608af513fe3ce44458dbb1b3a2b8c67a8b0d247242240fd401f8016003c00381230dd2126c271808f0cbe028413b802f04e207c46ef8303007e2b8c57085a91e723674586930d24720b4c1c184e5141a098406792b3021a05ba007c00709b5002e19080078066002c3ef801f004e03643af800f000e064c80f8077022e059c16e83dd00623c0c1f581f70236008419381b1034e08140ce4021804e002c3ef801f01b21d7c00780070326407c03b811b022e014c010816705ba0f7478183eb0b32056410081f72a6601fc0948a190c864f44827845526ed00ce013800b0fbe007c06c875f001e001c0c9901f00ee046c08b805302ce0b741ee8f0307d616640ac820122a206d4072845502ee01e2010c007003e0b740078117004e03140104027800e007c16e811b001e002c08b843d014e008624d8544801f007c00382dd00161f7c048801f01b21d7c80f8077000e4fbc0498117001e014c09480af004e01fc2cc81f702b254cc100802112a62f2460e8c2d0d02043405a80e5040a06fc01995a725e2293205ac00b0fbe024400f80d90ebe407c03b800727de003c094817704de0fbc9e8830c8043045c0078020804f045c0078026815f002c3ef8091003e03643af901f00ee024c08b800f00a6001c09481e7018a05ec22881868127024405c801e8123007c00382dd001e002c08b87f712a60082007c0070326007c00382dd000e007c04888370236045c09480a70936003c340809309e623ec5678f510a9202ba049c6810b3e126c00f8117000e04a41e38679027202bc2a486cd149a2b3c53c85af060e0d542c38918801f001c08d801f014e126c07080910616024c48c8ad5159e35bc6aa800f000e046c08b81290312051407e8252801f003c0034093822e001c41b868b015e23ea048c093003f02440058035000e007c3ef81170252046c0f084430296084405a80fd02d608140e0820d201e0cb4a539027158d02d608b80070482026e7eb81b88123007c005800701220fe43f281930601024600f800b000e064c048895319363162048c01f01c623ea035c07d00de37dc0818045009616fc0c1806a80df07dc05a40458ec643b2019c00b0fbe001c09480d501da175c24b85b6804f126c010d10311f5007e00593db000e007c3d28094803f002c9ed833501c2001c08d81630042007c3ef806f004e02442b98033204e08cc43f842d061a16042bd804512a6045c22d8dd101920a92022c0450015024600593db01c2001c08d8117025200cc0428233061a1c4c84d81448067045c019406f822e001c00593db029a00ca010c00b27b6045c003812903aa087407080f1032e027c04a80328017001c0a184430422078408d806f022e04a401a814b001603f4102816b0382403c106894d01360cb4a998ac70e6e07946fb950a8017050c01a8007088608440f083e300de045c0dc81a1039a3f5c6fb886d0042089c00582c7012207020dcc11b025211a4a99833320b2) (ReplayFast.packedGroup 6 0x32c035402f800e1d5408d801d09c6001c08d81af025209c440280cb033601f4086806f1f0237dc08186c9008a012c0ff4029802202640014023800e0044001865f0132005a010c003002200140684011800e1ba400282710006197c05080810a5200441f080170eaa00840d7859d0046111c179843304ba3b1c36483a12baa066a011c007000a09c401081af0b3a028400883e10cbe1ba409184332a1d0086003865f0022005c00180810a521ba4050812308660974010816915e9008600383990742013c0cd4011800e000c32f80110166111a008c007004221fc00880030ec2001432f80b30016001c13881af0b3a138c3458ad3100a3a22010c003000a02fc07a4011800621743b080050b6602fc0ca823f095e148410d93a6800b001c001865f000a02ac2234005800e0014001865f0142004408d807b07c2002400b875500460076003800b025206bc34593b51ba22b5c2168aa7003a0fb2008c007000a000c32f80a10dd200441f08009002e0084011c0ab09c50086003800f00161d540d7868b276a374456b8acf154e35544168cf305520f343e488b923950046003800b001e1ba400281af0006020429487730cbe028440b876110ba048c12e8433004231e457a8ae107320e846ce8a11033648dc8ce808909c64ed455c852d0176004403880f303b606dc0604021800e000c42e8761000a0204294865f014221fc445888d01ea210c42083a911ba0a7c28c8043000e003c00581a90dd210cc09181af0b720284271868b0022066c56089ff140a3ce46ce8a1114fe08ac91c83db150a1b241dc80db136e037405881708023034c05b4005800e000c1ce80a909c6126c0cd80070016000c32f80a1000a02641f08009002e1d540088dd102b610b456b8211154e007614f882c8023002c0078755078e19d4348868f00222b846ce8aa3123620b416781c6802304a482282730d9205ec0738df711b23ed2002c0070006020429483a10142097432f86e9024610cc57a87db002d000e003808f0cbe02840018011003a008429487e3004606bc00282710db600a41f08017005e066c7f28fd11e4500be00385290236034c0fc8467085a37d47f24029800e002c13886db035e1a04047859f0a521f8c3a6802903363c8c08682ff14b61b441a183451b76357c524927b19ea576c38685d08053025c2cc811b0252034c89f95d5035a006c2c0857904b643bc0398202800b001c001802300220074010865f000e002c00781af0b3e028404785290fc6046c1e3874d0b320214036862100a600a41f08009002e3f946c48a91068636ec5518cf519fe20b424b849d09f2001426589df024e0062014c621010a166408d8097052603ec00c87470036132c0fb80770aa2395a011c0070016028404780030022007401085290fc60f1c3a6865f041e066c01182710b4a02fc12e802907c2002400b8fe51b122a4454b83431b762a8c7f08cf5105a38c455d843b042500a62cc8129011643049d586b3026e0ccc0b04023800e002c10780a1011e14a43f1811b02521d340f78619019a16c41f08009002e07647f28a911b762a8cb1b8cff105a087c24b829f02e617949d586af0cb6015c18684570b2242da010c007023604a432f814d02fa18f4119801703ee066c216830d004206bc01182710db63e2449e40238de6038475d87132ba621ec0cf402181c2046c0ea824a803b001c005800f00060284047874d0cbe1ba400e81af0d02167c01085290fc6008c13886db02460a6c179864f1506222c4468a6919ea576c25c92728047001c0108529000600740d7859f0dd20044050808f0e9a197c219825d005e3b1a010c007000600740d780110142197c01182710db60082011c007035e197c01086c914da3aecae9855502910086003859f011e1d3438f82f2803b001c001865f003a09c436d85a50022083c050808f0e9a05fa00ec0070022083c0cd86e90142023c3a6865f024610cc00e85290fc62b045018cc11fca3bd41f0887f04d9007607080468023002c00780070006023c32f80a109c6126c33d86cd002200741e38129023600840d78549149a2b3c9da8b0d10b2028a010c0070016003c27186cd011e1d340dd819b004214a43f1803310fe008c13880279efe35bc0144023804e186c01140339d1a24d2013c00b0d9a212c84b8863284603e45708e3d045d008e2d880210236025c02088d90eda09240f581371e22006411b88448043046c070821d04920744948844102f207346d4401d800e126c00184e30cbe1b3400e81af0b3e00fa00fcc870051007600386e90cbe000c27186cd0936028400e8529024600fc01085a5033609c404e8243023215442b5401d8016003c00386e9011e126c00184e30cf6197c36680a104ee048c01f8433219216b42d58ae315c23ce46ce9423161a48e4986820905a62824272826122320e5c0b7812d14650046003800b0cbe0f8400b8f628007001c005800f0142023c3a6865f003a007c0d7802300060f840048017004e14a43f18fe5152233046dd8aa312122b94b1b8cff105620b4111849d053e00441088a3d085a51c449e40278006046c09480e1066a05f431e8233061207dc064830d02ba204c75d8aa104b219ac34f81d28047001c00f81af003a0284047874d0cbe1ba40918433004614a43f1825d004e09c42ce8d891d8e)) (q (ReplayFast.packedGroup 6 0xf8c32f80030ff2085437a80170a52014c0f483a1015a01f4374812308664cb200bc005000608540538a6d1d76041c82e8e5b02e9005600280d30b3257540c5954f02b9004e002801180fe000a002c0070016003c00081af09c61a2c1f1849b0cbe023c002819b002209c40f88f231ade08aa008c00b000e023c002819b00061fe400081af09c61a2c1f1849b0cbe16e4267822107c2002437a84f315aa2b3c79c8d55002214a456f83a100261ba408d8069003a1dac43f8183107e1b02009c0032192005488040118016001c1f1849b0cbe00040d784e30d16000c11084f3159e355484583e115b229fc7e682d91532133c2dc88f10ff21eac13b80e100ba1fac3748465219231e410f86c910fe43ec3e9938b03650016003800f0016000c3fc8001035e138c34583e30936197c09280d3002600e4002827103e2167411582971ade3c1c2fc80d50976003408d81c50c7e055a006c0070016167434586e90246377c9858ae0800b18a42dc84cf08d9000600180b90002000c1bb8007000200141f180350dea000c16e81230296001c0cd827103e20132000c011000e002c007849b09c6197c002819b000209c40138007001600140cd8003001a00040e18529074209c408681f109c6197c3fc801715aa2b3c8828d6f1aaa09442ff864915a5005e003800b001e000c006800103861eac138849b03e2138c32f830b01de0f842d983c7011e2c340ad83c30cea1a440e382cb002e006403b80f900a217b200cc0030ff20014029811b025212c42ca858909f60c343e8818d07da3c440c040178b66097c10b8219045d0006007800b000e003408d849b09c6197c002808f000623c42d8823d07c2002437a80010d9a4154910942315aa2b3c56d888711122b84510908b1272114c21687d713ca259c00b8529044609544c6829f0421005e01e8002800323c42d8823d04be091c69d876900010036006801180b2000a006c007001a14a424d84e30dd2197c002819b011e048c1d0801700223cec13840178016003c1d084330d9a43245718ae11e7236741c78ef9161a4c3491c8255020a0b4c1928967130e3cb2008c007000a066c29483a10dd210cc09180030216002c2d888f10c3604741188d870cea0efa006c0070016000c271865f01c2017a002c00701ee023c001820f0376034c00288ed113200d4099814b0dea14a40e78019002e1f7c3ea924b1fd60502002c007001606ec374820f09c6034c07b80030cbe126c00281cf001a19ec36690c915c23674a11891d09e6212c1fb8891120e057a006c007001600140dd86e90cbe10cc107849b001a00440f8914707ee07d2008c0f70006034c0e78ab4801b001c001884b0012224403a4005800e002c10780030cbe138c069805e8007001c0018035002200841208005024607cc08d81e10886084407e82050382403c06b82c6800b001c0508011010214a40108003000a09c41f18241006a0f84006802d13fe007a010c00700221dcc001803500120f841f1800500320084011812903e6046c0f08443042203f4106816a8047001c005800f035e09c42d281f109c619ec05087550dd2048c14d8ec32aaa58a44f2852f06062b3c53c84bf0a1e29a40888109123e1c8c3cb88e68043001c001800500220204294803507c20284010812303e60784221809b042100861f1800704e2169455e89ff0056007e15b819a80332b1ca534011800e0284001803507c21d541f1800504e21694008801900c21e940cd8529021a09741d081e3000e1ba409192c7027d0066003800300220f8c00282710b4a023c050803507c21d5400483e7041e006429480530fc618b42cc881503b2043c3ca809f092e129c0d482e505de4ac40ed81bd02e6054c091401980061e94008c00b000e000c1f184e30cf600140f882710b4a023c050803507c21d5400885290fc6005c0f981e10d7e066a00bc00b000e0f8c271867b04e21694004812313ca478c53482290446380c012848c8023001c00281f100060f8c13885a5014200d41f08755012a004c0bf40058296000e0058007000a197c01182710db6008405083e10eaa000c0408529002206bc340859f003e04a43b9825d002e21c443981a503363c8c52d8a5f1abe292429289091982173c3cb80ff1241005e00580070cbe00140108009002e488427180030b32201401182710db6020400881af0d0210bc0da82ad065a00642c0857f2baa04f40cd84971e4632ac9164023800e002c32f80050042002400b922109c6000c033801e8043007c008800500061d8442e8021011a4a4487681368043001c005800f023606bc340859f02520f1c32f84e309361b342a48a4d159e29e42d793b506aa1c940cc81a2803f001c00886e9000a197c00f82710db6008409181208043001c00180050022007c42e87610cbe09c436d81af0b3e1ba4402901f008a061409181a900ee076c2198201034a0e647d2819a803f001c005800f000a00440d7859f0dd2197c050801f07c2002400b875502460a6c17989e5159e1b84552810900b5007e0018043000e197c00180050022126c003800b001e138c0d78681100a1cb424b801f24590046005800700420014001865f00220024910824109c50086003865f002e00463ed8002800b001c00280210022000c32f80a1004600a41f08009005e111c08d8129100a) (q (ReplayFast.packedGroup 4 0x2400693b515aa321c9168497045a4a02006c007010e000a004c003000a04d43f781dd03cd00160038003001200141bb865e800b001c007800b000a003413886db001200040d786810b3e023c00180130dea00540cd817f1e460434761811b14b60bfc0538d5f1492242402983070b86194c0568191136a040200ac00b000e004c37a80090b32000c3fc8005001a09c436d8001035e1a04069818b0c76006caa782651cb6048c46d811b0359004e005800700061fe4002800d04e21b6c0048001035e1a042cf889114da409c294832d0026066c791813b14b61ba452481ab0ca609bc0b293d1061a05e2009c003112203a443187f914da07a486b81a48013002c0038009000206bc0028003002600d416e86f502460f7c0328da08027001c005800d000207c42718271001206bc00286810b3e023c32f849b08b61b44a1181cb08723c8c53d8ae10ca90036001807f0016001c2718009000206bc00286810b3e023c001822102960f8437a865f09364ee41ef86cd24422b3c1a2834324c222244438d550a16422c02a4009800e000c4258009112203a4003800b001e002401a865f011e215c42c884d000206bc00286810b3e000c3d584e309361b341128c87044209c400682bf078e2b3c0514005800e00540cd8001035e004c138859d000a) (ReplayFast.packedGroup 3 0xc00287ef0ebe002400088ed0df616645a5820a8003002c003865f001e09c400886db000206bc340800d07c2167400287730006031c0cd8f2314b6357c52481470a4a242478a879702261942008c009000a037c001400f80220022006c005000600c402440098016001c00180050ebe1dcc00081af09c61a2c00483e311da226401a82dd0b3e40944af83e1024609c40f884bb1dc200dc83f4009800e003c0058001035e138c3458003000a1fbc3af865f0936002413881f10b3a381c1158e8914b629ec64383050dca48442d785608013001c005865f000206bc271868b0006001409a87ef03ba))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458062 : (runProg 6 (evenMask 217) (s2458062,get4 s2458062 0) p2458062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h58 h59 h61 h91 h96 h100 h120 h122 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z2683 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3575,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1491,Z4083,Z1491,Z1491⟩,(R Z2196 u59 59)⟩,⟨⟨(R u7 Z294 7),Z2817,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z972,Z3763,Z972,Z972⟩,(R u1 Z1659 1),Z2335⟩,⟨⟨Z473,Z3088,Z473,Z473⟩,⟨(R u7 Z1127 7),Z3903,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1851 100),Z2421⟩,⟨⟨Z622,Z3359,Z622,Z622⟩,⟨(R Z1321 u122 122),Z3983,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),Z2553⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3620,Z847,Z847⟩,⟨(R u96 Z1520 96),Z4124,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R u100 Z2254 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z2841 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1011,Z3801,Z1011,Z1011⟩,(R Z1715 u36 36),Z2358⟩,⟨⟨(R Z525 u91 91),Z3204,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1164,Z3925,Z1164,Z1164⟩,Z1895,(R Z2456 u44 44)⟩,⟨⟨(R u70 Z661 70),Z3420,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1383 27),Z4005,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u57 Z2072 57),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2747 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3690,Z884,Z884⟩,⟨(R u96 Z1563 96),Z4142,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2272⟩,⟨⟨(R u1 Z386 1),(R u120 Z2901 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3839,Z1045,Z1045⟩,(R Z1768 u36 36),Z2378⟩,⟨⟨Z557,Z3255,Z557,Z557⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3943,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1925 6),Z2483⟩,⟨⟨(R u7 Z697 7),Z3479,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 Z1420 96),Z4026,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u121 Z2109 121),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2782 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z913 27),Z3722,(R u27 Z913 27),(R u27 Z913 27)⟩,⟨(R u96 Z1630 96),Z4165,(R u96 Z1630 96),(R u96 Z1630 96)⟩,Z2307⟩,⟨⟨Z437,(R u121 Z2943 121),Z437,Z437⟩,⟨(R u70 Z1089 70),Z3882,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1832 100),Z2398⟩,⟨⟨Z578,Z3318,Z578,Z578⟩,⟨(R Z1291 u58 58),Z3965,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),(R u121 Z2519 121)⟩,⟨⟨Z735,Z3522,Z735,Z735⟩,⟨Z1457,Z4047,Z1457,Z1457⟩,Z2158,Z2649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u100 Z2687 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z3582,Z814,Z814⟩,⟨(R Z1505 u32 32),Z4088,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2211⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2821,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3780,Z977,Z977⟩,(R u65 Z1676 65),Z2340⟩,⟨⟨(R u27 Z480 27),(R (R Z3101 u122 122) u128 128),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),Z3907,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1866,Z2427⟩,⟨⟨(R Z630 u69 69),Z3376,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1334 27),Z3993,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u100 Z2038 100),(R Z2562 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2719,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3641,Z858,Z858⟩,⟨Z1526,Z4129,Z1526,Z1526⟩,(R u100 Z2258 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2846,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1022,Z3809,Z1022,Z1022⟩,(R u100 Z1722 100),Z2362⟩,⟨⟨Z529,(R (R Z3209 u122 122) u125 125),Z529,Z529⟩,⟨(R u96 Z1194 96),Z3929,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1903 u69 69),(R Z2460 u44 44)⟩,⟨⟨(R u70 Z670 70),Z3433,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z4011,Z1390,Z1390⟩,(R u57 Z2080 57),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2752 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3701,Z894,Z894⟩,⟨Z1575,Z4147,Z1575,Z1575⟩,Z2281⟩,⟨⟨(R u65 Z403 65),(R u120 Z2908 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z3861,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1775 100),Z2382⟩,⟨⟨Z563,(R (R Z3259 u125 125) u128 128),Z563,Z563⟩,⟨(R u57 Z1235 57),Z3947,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),(R Z2487 u128 128)⟩,⟨⟨(R u7 Z704 7),Z3488,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1431,Z4031,Z1431,Z1431⟩,Z2124,Z2632⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2786,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z928,Z3737,Z928,Z928⟩,(R (R u96 Z1637 96) u128 128),Z2317⟩,⟨⟨Z450,(R u121 Z3027 121),Z450,Z450⟩,⟨(R u70 Z1097 70),Z3886,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1837 100),Z2406⟩,⟨⟨Z590,Z3323,Z590,Z590⟩,⟨(R Z1295 u58 58),Z3969,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1976 7),(R u121 Z2528 121)⟩,⟨⟨(R Z760 u32 32),Z3539,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1466,Z4054,Z1466,Z1466⟩,(R Z2166 u122 122),(R (R Z2668 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2691 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z828 65),Z3591,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u96 Z1511 96),Z4115,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2219⟩,⟨⟨(R u71 Z308 71),(R u120 Z2833 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3786,Z990,Z990⟩,(R u65 Z1684 65),Z2345⟩,⟨⟨(R u27 Z493 27),Z3172,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1148 71),Z3917,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,Z2432⟩,⟨⟨(R u6 Z638 6),Z3384,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z3997,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u120 Z2045 120),(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2725 u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3651,Z868,Z868⟩,⟨(R u27 Z1546 27),Z4133,(R u27 Z1546 27),(R u27 Z1546 27)⟩,Z2262⟩,⟨⟨Z368,Z2858,Z368,Z368⟩,⟨Z1031,Z3817,Z1031,Z1031⟩,(R u100 Z1730 100),Z2367⟩,⟨⟨(R Z549 u44 44),Z3221,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u120 Z1202 120),Z3935,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1912 6),Z2465⟩,⟨⟨(R u70 Z677 70),Z3441,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1412 96),Z4015,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u121 Z2093 121),Z2604⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2760,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z898,Z3710,Z898,Z898⟩,⟨(R u96 Z1615 96),Z4152,(R u96 Z1615 96),(R u96 Z1615 96)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z412 65),(R u57 Z2926 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z3874,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,Z2388⟩,⟨⟨Z567,(R Z3263 u125 125),Z567,Z567⟩,⟨(R u121 Z1260 121),Z3957,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1949 70),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z720 71),Z3508,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1445,Z4038,Z1445,Z1445⟩,(R (R Z2140 u44 44) u58 58),Z2640⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2791 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z948 u91 91),Z3746,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1644 1),(R Z2327 u125 125)⟩,⟨⟨Z457,(R u121 Z3039 121),Z457,Z457⟩,⟨(R u70 Z1103 70),Z3895,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1842 100),Z2412⟩,⟨⟨(R Z602 u5 5),Z3333,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z3975,Z1306,Z1306⟩,(R u71 Z1991 71),Z2537⟩,⟨⟨(R u96 Z771 96),Z3563,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R Z1478 u125 125),Z4058,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2701,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3598,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1516,Z4120,Z1516,Z1516⟩,Z2250⟩,⟨⟨(R u71 Z312 71),(R u120 Z2837 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3793,Z1001,Z1001⟩,Z1698,Z2353⟩,⟨⟨Z507,(R (R Z3179 u58 58) u61 61),Z507,Z507⟩,⟨(R u71 Z1155 71),Z3921,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2438⟩,⟨⟨(R u6 Z647 6),Z3390,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,Z4001,Z1375,Z1375⟩,(R u120 (R u100 Z2054 100) 120),Z2577⟩⟩,⟨⟨⟨Z88,Z2736,Z88,Z88⟩,⟨Z876,Z3666,Z876,Z876⟩,⟨(R u27 Z1552 27),Z4138,(R u27 Z1552 27),(R u27 Z1552 27)⟩,(R u100 Z2266 100)⟩,⟨⟨(R u1 Z377 1),(R u120 Z2891 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3830,Z1037,Z1037⟩,Z1744,Z2372⟩,⟨⟨(R Z553 u44 44),(R (R Z3234 u59 59) u61 61),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3939,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1920 6),Z2472⟩,⟨⟨(R u7 Z688 7),Z3449,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1416,Z4022,Z1416,Z1416⟩,(R u121 Z2102 121),Z2613⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2771,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z903 27),Z3716,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨(R u96 Z1621 96),Z4157,(R u96 Z1621 96),(R u96 Z1621 96)⟩,(R Z2302 u61 61)⟩,⟨⟨Z425,(R u121 Z2936 121),Z425,Z425⟩,⟨(R u6 Z1076 6),Z3878,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1826 100),Z2393⟩,⟨⟨Z574,Z3276,Z574,Z574⟩,⟨Z1274,Z3961,Z1274,Z1274⟩,Z1958,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3515,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1453 u61 61),Z4042,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2144,Z2644⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2796,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z955,Z3758,Z955,Z955⟩,(R u1 Z1653 1),Z2331⟩,⟨⟨Z466,(R (R (R Z3074 u58 58) u59 59) u188 188),Z466,Z466⟩,⟨(R u7 Z1120 7),Z3899,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1847 100),Z2416⟩,⟨⟨Z613,Z3341,Z613,Z613⟩,⟨(R Z1317 u122 122),Z3979,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),Z2545⟩,⟨⟨(R u96 Z784 96),Z3569,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1486,Z4079,Z1486,Z1486⟩,(R (R Z2191 u44 44) u59 59),(R u120 (R u100 Z2679 100) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2684 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3577,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1499,Z4084,Z1499,Z1499⟩,Z2201⟩,⟨⟨(R u7 Z295 7),Z2818,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z973,Z3775,Z973,Z973⟩,(R u65 Z1670 65),Z2336⟩,⟨⟨Z474,Z3098,Z474,Z474⟩,⟨(R u7 Z1129 7),Z3904,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2422⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨(R u27 Z1323 27),Z3984,(R u27 Z1323 27),(R u27 Z1323 27)⟩,Z2005,Z2554⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3632,Z849,Z849⟩,⟨(R u96 Z1522 96),Z4125,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2255⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2843,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3803,Z1013,Z1013⟩,(R Z1716 u36 36),Z2359⟩,⟨⟨(R Z526 u91 91),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3926,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1900 u69 69),(R Z2457 u44 44)⟩,⟨⟨(R u70 Z664 70),Z3424,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1384 27),Z4006,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u57 Z2074 57),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2748 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3692,Z886,Z886⟩,⟨(R u96 Z1564 96),Z4144,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2276⟩,⟨⟨(R u65 Z396 65),(R u120 Z2904 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3840,Z1048,Z1048⟩,(R Z1769 u36 36),Z2379⟩,⟨⟨Z558,Z3256,Z558,Z558⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3944,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1935 70),(R Z2484 u128 128)⟩,⟨⟨(R u7 Z700 7),Z3481,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1421,Z4027,Z1421,Z1421⟩,Z2112,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2783 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z916 27),Z3724,(R u27 Z916 27),(R u27 Z916 27)⟩,⟨(R u96 Z1634 96),Z4166,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2309⟩,⟨⟨Z440,(R u121 Z2944 121),Z440,Z440⟩,⟨(R u70 Z1091 70),Z3883,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1833 100),Z2399⟩,⟨⟨Z579,Z3319,Z579,Z579⟩,⟨(R Z1292 u58 58),Z3966,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1971 7),(R u121 Z2522 121)⟩,⟨⟨Z739,Z3524,Z739,Z739⟩,⟨Z1460,Z4049,Z1460,Z1460⟩,Z2161,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2688,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3585,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u96 Z1508 96),Z4089,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2214⟩,⟨⟨(R u71 Z301 71),Z2823,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3782,Z978,Z978⟩,(R u65 Z1679 65),Z2341⟩,⟨⟨Z481,(R Z3102 u122 122),Z481,Z481⟩,⟨(R u71 Z1142 71),Z3908,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,Z2429⟩,⟨⟨(R Z631 u69 69),Z3378,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1336 27),Z3994,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u120 Z2040 120),(R Z2563 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2721 u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3642,Z860,Z860⟩,⟨Z1532,Z4130,Z1532,Z1532⟩,Z2259⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2847,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z3810,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2363⟩,⟨⟨Z530,(R (R Z3210 u122 122) u128 128),Z530,Z530⟩,⟨(R u120 Z1196 120),Z3930,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1904 u69 69),(R Z2461 u44 44)⟩,⟨⟨(R u70 Z673 70),Z3434,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,Z4012,Z1391,Z1391⟩,(R u57 Z2081 57),Z2594⟩⟩,⟨⟨⟨Z141,Z2753,Z141,Z141⟩,⟨Z895,Z3703,Z895,Z895⟩,⟨Z1576,Z4148,Z1576,Z1576⟩,Z2283⟩,⟨⟨(R u65 Z405 65),(R (R u120 Z2909 120) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3866,Z1057,Z1057⟩,(R u100 Z1777 100),Z2383⟩,⟨⟨Z564,(R (R Z3260 u125 125) u128 128),Z564,Z564⟩,⟨(R u121 Z1249 121),Z3948,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1944 70),Z2488⟩,⟨⟨(R u7 Z706 7),Z3489,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1434,Z4032,Z1434,Z1434⟩,Z2126,Z2633⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2787,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3738,Z931,Z931⟩,(R (R u96 Z1638 96) u128 128),(R Z2323 u125 125)⟩,⟨⟨Z451,(R u121 Z3028 121),Z451,Z451⟩,⟨(R u70 Z1099 70),Z3887,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1838 100),Z2409⟩,⟨⟨Z596,Z3327,Z596,Z596⟩,⟨Z1300,Z3970,Z1300,Z1300⟩,(R u7 Z1977 7),(R u121 Z2529 121)⟩,⟨⟨(R Z763 u32 32),Z3545,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1468,Z4055,Z1468,Z1468⟩,(R Z2167 u122 122),(R (R Z2672 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R u100 Z2692 100) 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3593,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1512,Z4116,Z1512,Z1512⟩,Z2220⟩,⟨⟨(R u71 Z309 71),(R u120 Z2834 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3787,Z998,Z998⟩,(R u65 Z1685 65),Z2346⟩,⟨⟨Z496,Z3173,Z496,Z496⟩,⟨(R u71 Z1150 71),Z3918,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2433⟩,⟨⟨(R u6 Z641 6),Z3385,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z3998,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u100 Z2048 100),Z2568⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2726 u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3661,Z872,Z872⟩,⟨(R u27 Z1547 27),Z4134,(R u27 Z1547 27),(R u27 Z1547 27)⟩,(R u100 Z2263 100)⟩,⟨⟨(R u1 Z370 1),(R u120 Z2886 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3820,Z1032,Z1032⟩,(R u100 Z1731 100),Z2368⟩,⟨⟨(R Z550 u44 44),Z3231,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3936,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u6 Z1914 6),Z2466⟩,⟨⟨(R u70 Z679 70),Z3443,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1413 96),Z4016,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u121 Z2096 121),Z2606⟩⟩,⟨⟨⟨Z188,Z2761,Z188,Z188⟩,⟨Z899,Z3712,Z899,Z899⟩,⟨(R u96 Z1616 96),Z4153,(R u96 Z1616 96),(R u96 Z1616 96)⟩,(R Z2299 u61 61)⟩,⟨⟨Z417,(R u57 Z2927 57),Z417,Z417⟩,⟨(R u6 Z1071 6),Z3875,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1786,Z2389⟩,⟨⟨Z568,Z3265,Z568,Z568⟩,⟨(R u121 Z1261 121),Z3958,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z721 71),Z3509,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1450 u61 61),Z4039,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2141 u44 44) u58 58),Z2641⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2792 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z949 u91 91),Z3749,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1647 1),(R Z2328 u125 125)⟩,⟨⟨Z459,(R Z3050 u91 91),Z459,Z459⟩,⟨Z1105,Z3896,Z1105,Z1105⟩,(R u100 Z1843 100),Z2413⟩,⟨⟨Z609,Z3335,Z609,Z609⟩,⟨Z1307,Z3976,Z1307,Z1307⟩,(R u71 Z1993 71),Z2541⟩,⟨⟨(R u96 Z775 96),Z3564,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R Z1479 u125 125),Z4060,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2181,(R u100 Z2676 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2703,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3602,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1517,Z4121,Z1517,Z1517⟩,(R u100 Z2251 100)⟩,⟨⟨(R u71 Z313 71),(R u120 Z2838 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3794,Z1002,Z1002⟩,Z1699,Z2354⟩,⟨⟨Z513,(R (R Z3180 u58 58) u61 61),Z513,Z513⟩,⟨(R u71 Z1156 71),Z3922,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2439⟩,⟨⟨(R u6 Z650 6),Z3412,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1377 27),Z4002,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2064,Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3668,Z878,Z878⟩,⟨(R u27 Z1553 27),Z4139,(R u27 Z1553 27),(R u27 Z1553 27)⟩,(R u100 Z2267 100)⟩,⟨⟨(R u1 Z379 1),(R u120 Z2892 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3833,Z1039,Z1039⟩,Z1746,Z2374⟩,⟨⟨Z554,(R Z3236 u59 59),Z554,Z554⟩,⟨(R u57 Z1223 57),Z3940,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),Z2474⟩,⟨⟨(R u7 Z691 7),Z3469,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1417,Z4023,Z1417,Z1417⟩,(R u121 Z2104 121),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2776 u56 56),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z905,Z3718,Z905,Z905⟩,⟨(R u96 Z1624 96),Z4159,(R u96 Z1624 96),(R u96 Z1624 96)⟩,Z2303⟩,⟨⟨Z431,(R u121 Z2937 121),Z431,Z431⟩,⟨(R u6 Z1077 6),Z3879,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1827 100),Z2394⟩,⟨⟨Z575,(R (R Z3286 u32 32) u56 56),Z575,Z575⟩,⟨Z1275,Z3962,Z1275,Z1275⟩,(R u7 Z1962 7),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z729 71),Z3517,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1454 u61 61),Z4043,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2147,Z2645⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2797,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z961,Z3759,Z961,Z961⟩,(R u1 Z1655 1),Z2332⟩,⟨⟨Z468,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188),Z468,Z468⟩,⟨(R u7 Z1122 7),Z3900,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1848 100),Z2418⟩,⟨⟨Z616,Z3351,Z616,Z616⟩,⟨(R Z1318 u122 122),Z3980,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),Z2547⟩,⟨⟨Z787,Z3570,Z787,Z787⟩,⟨Z1487,Z4080,Z1487,Z1487⟩,(R (R Z2193 u44 44) u59 59),(R u120 Z2680 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 (R u100 Z2685 100) 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3578,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1500,Z4085,Z1500,Z1500⟩,Z2203⟩,⟨⟨(R u7 Z296 7),Z2819,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z975,Z3776,Z975,Z975⟩,(R u65 Z1673 65),Z2337⟩,⟨⟨(R u27 Z477 27),(R (R Z3099 u122 122) u128 128),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1130 7),Z3905,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2424⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1328 27),Z3987,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z2011,Z2557⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3633,Z854,Z854⟩,⟨(R u96 Z1523 96),Z4126,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2256⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2844,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1017,Z3805,Z1017,Z1017⟩,(R u100 Z1720 100),Z2360⟩,⟨⟨Z527,(R (R (R Z3206 u122 122) u125 125) u128 128),Z527,Z527⟩,⟨(R u96 Z1191 96),Z3927,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1901 u69 69),(R Z2458 u44 44)⟩,⟨⟨(R u70 Z667 70),Z3425,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1385 27),Z4009,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u57 Z2076 57),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2750 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3696,Z889,Z889⟩,⟨(R u96 Z1569 96),Z4145,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2277⟩,⟨⟨(R u65 Z399 65),(R (R u120 Z2906 120) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3841,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1773 100),Z2380⟩,⟨⟨Z559,Z3257,Z559,Z559⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3945,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1938 70),(R Z2485 u128 128)⟩,⟨⟨(R u7 Z701 7),Z3483,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1425 u91 91),Z4029,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2117,Z2621⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2784,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z921,Z3733,Z921,Z921⟩,⟨(R (R u96 Z1635 96) u128 128),Z4167,(R (R u96 Z1635 96) u128 128),(R (R u96 Z1635 96) u128 128)⟩,Z2311⟩,⟨⟨Z442,(R (R (R u121 Z2945 121) u122 122) u125 125),Z442,Z442⟩,⟨(R u70 Z1093 70),Z3884,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1835 100),Z2401⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨(R Z1293 u58 58),Z3967,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1973 7),(R u121 Z2523 121)⟩,⟨⟨Z746,Z3531,Z746,Z746⟩,⟨Z1462,Z4052,Z1462,Z1462⟩,(R Z2164 u122 122),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u100 Z2689 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3586,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u96 Z1509 96),Z4113,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2217⟩,⟨⟨(R u71 Z302 71),Z2824,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z980,Z3783,Z980,Z980⟩,(R u65 Z1681 65),Z2342⟩,⟨⟨(R u27 Z484 27),(R (R Z3104 u122 122) u128 128),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),Z3911,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),Z2430⟩,⟨⟨Z633,Z3380,Z633,Z633⟩,⟨(R u27 Z1339 27),Z3995,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u100 Z2042 100),(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2722 u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3644,Z863,Z863⟩,⟨Z1534,Z4131,Z1534,Z1534⟩,(R u100 Z2260 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2849,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),Z3813,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2365⟩,⟨⟨Z533,Z3211,Z533,Z533⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3933,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1905,Z2462⟩,⟨⟨(R u70 Z674 70),Z3437,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,Z4013,Z1395,Z1395⟩,(R u57 Z2083 57),Z2597⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2758,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z896,Z3707,Z896,Z896⟩,⟨(R Z1586 u91 91),Z4150,(R Z1586 u91 91),(R Z1586 u91 91)⟩,Z2287⟩,⟨⟨(R u65 Z408 65),(R (R u120 Z2910 120) u128 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z3868,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1778 100),Z2385⟩,⟨⟨Z565,(R (R Z3261 u125 125) u128 128),Z565,Z565⟩,⟨(R u121 Z1251 121),Z3951,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1946 70),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z714 71),Z3491,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1439,Z4034,Z1439,Z1439⟩,Z2135,Z2638⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2788,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z937,Z3739,Z937,Z937⟩,(R (R u96 Z1639 96) u128 128),(R Z2325 u125 125)⟩,⟨⟨Z453,(R u121 Z3036 121),Z453,Z453⟩,⟨(R u70 Z1100 70),Z3888,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1839 100),Z2410⟩,⟨⟨Z599,Z3328,Z599,Z599⟩,⟨Z1301,Z3973,Z1301,Z1301⟩,(R u7 Z1978 7),(R u121 Z2531 121)⟩,⟨⟨(R u96 Z768 96),Z3546,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R Z1476 u125 125),Z4056,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2168 u122 122),(R (R Z2673 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u100 Z2693 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3595,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1513,Z4117,Z1513,Z1513⟩,Z2221⟩,⟨⟨(R u71 Z310 71),(R u120 Z2835 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3789,Z999,Z999⟩,Z1687,Z2348⟩,⟨⟨Z501,Z3174,Z501,Z501⟩,⟨(R u71 Z1152 71),Z3919,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2434⟩,⟨⟨(R u6 Z642 6),Z3386,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z3999,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u120 (R u100 Z2049 100) 120),Z2570⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2729,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3663,Z873,Z873⟩,⟨Z1549,Z4135,Z1549,Z1549⟩,(R u100 Z2264 100)⟩,⟨⟨(R u1 Z373 1),(R u120 Z2888 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z3823,Z1034,Z1034⟩,(R u100 Z1733 100),Z2369⟩,⟨⟨(R Z551 u44 44),(R (R Z3232 u59 59) u61 61),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3937,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u6 Z1915 6),Z2468⟩,⟨⟨Z682,Z3445,Z682,Z682⟩,⟨(R u96 Z1414 96),Z4018,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2098 121),Z2607⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2762,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z900 27),Z3713,(R u27 Z900 27),(R u27 Z900 27)⟩,⟨(R u96 Z1618 96),Z4155,(R u96 Z1618 96),(R u96 Z1618 96)⟩,(R Z2300 u61 61)⟩,⟨⟨Z421,(R u57 Z2928 57),Z421,Z421⟩,⟨(R u6 Z1073 6),Z3876,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,Z2390⟩,⟨⟨Z569,Z3267,Z569,Z569⟩,⟨(R Z1263 u91 91),Z3959,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1951 70),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z723 71),Z3510,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1451 u61 61),Z4040,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2142 u58 58),Z2642⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2793 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z950 u91 91),Z3756,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1649 1),Z2329⟩,⟨⟨Z460,Z3052,Z460,Z460⟩,⟨Z1110,Z3897,Z1110,Z1110⟩,(R u100 Z1844 100),Z2414⟩,⟨⟨Z610,Z3337,Z610,Z610⟩,⟨Z1309,Z3977,Z1309,Z1309⟩,(R u71 Z1994 71),Z2542⟩,⟨⟨(R u96 Z777 96),Z3566,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R Z1480 u125 125),Z4061,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2183,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3610,Z840,Z840⟩,⟨(R u96 Z1518 96),Z4122,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2252⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z2839 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3795,Z1003,Z1003⟩,Z1701,Z2356⟩,⟨⟨(R Z521 u91 91),(R (R Z3181 u58 58) u61 61),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1158,Z3923,Z1158,Z1158⟩,Z1890,Z2445⟩,⟨⟨(R u6 Z651 6),Z3415,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1378 27),Z4003,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u57 Z2067 57),Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2742,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3670,Z880,Z880⟩,⟨(R Z1558 u32 32),Z4140,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2268⟩,⟨⟨(R u1 Z382 1),(R u120 Z2895 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z3835,Z1041,Z1041⟩,Z1760,Z2376⟩,⟨⟨Z555,(R (R Z3237 u59 59) u61 61),Z555,Z555⟩,⟨(R u57 Z1225 57),Z3941,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),Z2476⟩,⟨⟨(R u7 Z694 7),Z3470,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1418 96),Z4024,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u121 Z2106 121),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2780 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u27 Z907 27),Z3719,(R u27 Z907 27),(R u27 Z907 27)⟩,⟨(R u96 Z1625 96),Z4160,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2304⟩,⟨⟨Z433,(R u121 Z2938 121),Z433,Z433⟩,⟨Z1079,Z3880,Z1079,Z1079⟩,(R u100 Z1828 100),Z2395⟩,⟨⟨Z576,(R (R Z3288 u32 32) u56 56),Z576,Z576⟩,⟨Z1277,Z3963,Z1277,Z1277⟩,(R u7 Z1965 7),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z730 71),Z3519,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1455,Z4045,Z1455,Z1455⟩,Z2154,Z2646⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2804,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z966,Z3760,Z966,Z966⟩,(R u1 Z1656 1),Z2333⟩,⟨⟨Z469,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z469,Z469⟩,⟨(R u7 Z1124 7),Z3901,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1849 100),Z2419⟩,⟨⟨Z618,Z3352,Z618,Z618⟩,⟨(R Z1319 u122 122),Z3981,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),Z2548⟩,⟨⟨Z792,Z3572,Z792,Z792⟩,⟨Z1488,Z4081,Z1488,Z1488⟩,(R (R Z2194 u44 44) u59 59),(R u100 Z2681 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2686 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3579,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1502 u32 32),Z4087,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2206⟩,⟨⟨(R u7 Z297 7),Z2820,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z976,Z3778,Z976,Z976⟩,(R u65 Z1675 65),Z2339⟩,⟨⟨Z478,(R (R Z3100 u122 122) u128 128),Z478,Z478⟩,⟨Z1132,Z3906,Z1132,Z1132⟩,Z1864,Z2425⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1330 27),Z3988,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R (R Z2034 u36 36) u56 56),Z2560⟩⟩,⟨⟨⟨Z35,Z2713,Z35,Z35⟩,⟨Z856,Z3635,Z856,Z856⟩,⟨Z1525,Z4127,Z1525,Z1525⟩,(R u100 Z2257 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2845,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1019,Z3806,Z1019,Z1019⟩,(R u100 Z1721 100),Z2361⟩,⟨⟨Z528,(R (R (R Z3207 u122 122) u125 125) u128 128),Z528,Z528⟩,⟨(R u120 Z1193 120),Z3928,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1902 u69 69),Z2459⟩,⟨⟨(R u70 Z668 70),Z3432,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,Z4010,Z1389,Z1389⟩,(R u57 Z2078 57),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2751 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3697,Z892,Z892⟩,⟨(R u96 Z1570 96),Z4146,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2280⟩,⟨⟨(R u65 Z402 65),(R (R u120 Z2907 120) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3854,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1774 100),Z2381⟩,⟨⟨Z560,(R (R Z3258 u125 125) u128 128),Z560,Z560⟩,⟨(R u57 Z1234 57),Z3946,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),(R Z2486 u128 128)⟩,⟨⟨(R u7 Z703 7),Z3486,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4030,Z1428,Z1428⟩,Z2122,Z2627⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2785,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z925,Z3735,Z925,Z925⟩,(R (R u96 Z1636 96) u128 128),Z2315⟩,⟨⟨Z443,(R u121 Z3026 121),Z443,Z443⟩,⟨(R u70 Z1095 70),Z3885,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1836 100),Z2404⟩,⟨⟨Z583,Z3321,Z583,Z583⟩,⟨(R Z1294 u58 58),Z3968,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1974 7),(R u121 Z2525 121)⟩,⟨⟨Z752,Z3534,Z752,Z752⟩,⟨Z1465,Z4053,Z1465,Z1465⟩,Z2165,Z2662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 (R u100 Z2690 100) 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z826 65),Z3589,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u96 Z1510 96),Z4114,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2218⟩,⟨⟨(R u71 Z303 71),(R Z2829 u56 56),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z3784,Z989,Z989⟩,(R u65 Z1682 65),Z2343⟩,⟨⟨(R u27 Z490 27),Z3158,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1146 71),Z3912,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1875 u5 5),Z2431⟩,⟨⟨(R u6 Z635 6),Z3382,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z3996,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u120 (R u100 Z2043 100) 120),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2724 u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3645,Z866,Z866⟩,⟨(R u27 Z1545 27),Z4132,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2261⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2850,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1028 u5 5),Z3816,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1727,Z2366⟩,⟨⟨Z539,Z3220,Z539,Z539⟩,⟨(R u96 Z1200 96),Z3934,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1909 6),Z2463⟩,⟨⟨(R u70 Z676 70),Z3439,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1401 u32 32),Z4014,(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2086,Z2601⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2759,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z897,Z3708,Z897,Z897⟩,⟨(R u96 Z1614 96),Z4151,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2289⟩,⟨⟨(R u65 Z409 65),(R (R u120 Z2911 120) u128 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1065 6),Z3873,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1780 100),Z2387⟩,⟨⟨Z566,(R Z3262 u128 128),Z566,Z566⟩,⟨(R u121 Z1252 121),Z3952,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z717 71),Z3500,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1440,Z4037,Z1440,Z1440⟩,(R (R Z2138 u44 44) u58 58),Z2639⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2790 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z945 u91 91),Z3743,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1640,(R Z2326 u125 125)⟩,⟨⟨Z454,(R u121 Z3037 121),Z454,Z454⟩,⟨(R u70 Z1102 70),Z3890,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1841 100),Z2411⟩,⟨⟨(R Z601 u5 5),Z3331,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,Z3974,Z1303,Z1303⟩,(R u71 Z1988 71),(R u121 Z2532 121)⟩,⟨⟨Z769,Z3550,Z769,Z769⟩,⟨(R Z1477 u125 125),Z4057,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2169 u122 122),(R u120 Z2674 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2700,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z834 65),Z3596,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1514,Z4118,Z1514,Z1514⟩,Z2222⟩,⟨⟨(R u71 Z311 71),(R u120 Z2836 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3792,Z1000,Z1000⟩,Z1693,Z2351⟩,⟨⟨Z504,Z3178,Z504,Z504⟩,⟨(R u71 Z1153 71),Z3920,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2435⟩,⟨⟨(R u6 Z644 6),Z3388,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4000,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u120 Z2051 120),Z2573⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2730,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3665,Z875,Z875⟩,⟨Z1550,Z4137,Z1550,Z1550⟩,Z2265⟩,⟨⟨(R u1 Z376 1),(R u120 Z2889 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3824,Z1035,Z1035⟩,Z1736,Z2371⟩,⟨⟨(R Z552 u44 44),(R (R Z3233 u59 59) u61 61),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1216,Z3938,Z1216,Z1216⟩,(R u6 Z1918 6),Z2470⟩,⟨⟨Z686,Z3446,Z686,Z686⟩,⟨Z1415,Z4021,Z1415,Z1415⟩,(R u121 Z2100 121),Z2610⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2770,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3715,Z902,Z902⟩,⟨(R u96 Z1619 96),Z4156,(R u96 Z1619 96),(R u96 Z1619 96)⟩,(R Z2301 u61 61)⟩,⟨⟨Z424,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z424,Z424⟩,⟨(R u6 Z1074 6),Z3877,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,Z2392⟩,⟨⟨Z572,Z3270,Z572,Z572⟩,⟨Z1269,Z3960,Z1269,Z1269⟩,Z1952,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3512,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1452 u61 61),Z4041,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2143 u44 44) u58 58),Z2643⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2794 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,Z3757,Z951,Z951⟩,(R u1 Z1650 1),Z2330⟩,⟨⟨Z463,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188),Z463,Z463⟩,⟨(R u7 Z1116 7),Z3898,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1846 100),Z2415⟩,⟨⟨Z612,Z3339,Z612,Z612⟩,⟨Z1312,Z3978,Z1312,Z1312⟩,(R u71 Z1997 71),Z2544⟩,⟨⟨(R u96 Z781 96),Z3568,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1481,Z4062,Z1481,Z1481⟩,Z2185,(R u120 Z2678 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3613,Z845,Z845⟩,⟨(R u96 Z1519 96),Z4123,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2253⟩,⟨⟨Z315,(R u120 Z2840 120),Z315,Z315⟩,⟨Z1004,Z3799,Z1004,Z1004⟩,Z1710,Z2357⟩,⟨⟨(R Z524 u91 91),(R (R Z3183 u58 58) u61 61),(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1163,Z3924,Z1163,Z1163⟩,Z1892,Z2451⟩,⟨⟨(R u6 Z653 6),Z3417,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1379 27),Z4004,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u57 Z2070 57),Z2586⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2745,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3689,Z882,Z882⟩,⟨(R u96 Z1562 96),Z4141,(R u96 Z1562 96),(R u96 Z1562 96)⟩,(R u100 Z2269 100)⟩,⟨⟨(R u1 Z385 1),(R u120 Z2898 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3837,Z1043,Z1043⟩,Z1763,Z2377⟩,⟨⟨Z556,Z3254,Z556,Z556⟩,⟨(R u57 Z1226 57),Z3942,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1924 6),(R Z2482 u128 128)⟩,⟨⟨(R u7 Z695 7),Z3472,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1419 96),Z4025,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 Z2107 121),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2781 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u27 Z909 27),Z3721,(R u27 Z909 27),(R u27 Z909 27)⟩,⟨(R u96 Z1627 96),Z4161,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2306⟩,⟨⟨Z434,(R u121 Z2942 121),Z434,Z434⟩,⟨(R u70 Z1086 70),Z3881,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1830 100),Z2396⟩,⟨⟨Z577,Z3317,Z577,Z577⟩,⟨Z1281,Z3964,Z1281,Z1281⟩,(R u7 Z1967 7),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z732 71),Z3521,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1456,Z4046,Z1456,Z1456⟩,Z2156,Z2647⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2806,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z967,Z3762,Z967,Z967⟩,(R u1 Z1658 1),Z2334⟩,⟨⟨Z472,Z3087,Z472,Z472⟩,⟨(R u7 Z1126 7),Z3902,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1850 100),Z2420⟩,⟨⟨Z619,Z3353,Z619,Z619⟩,⟨(R Z1320 u122 122),Z3982,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),Z2551⟩,⟨⟨(R u1 Z795 1),Z3574,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1490,Z4082,Z1490,Z1490⟩,(R (R Z2195 u44 44) u59 59),Z2682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458062 ok2458062)
