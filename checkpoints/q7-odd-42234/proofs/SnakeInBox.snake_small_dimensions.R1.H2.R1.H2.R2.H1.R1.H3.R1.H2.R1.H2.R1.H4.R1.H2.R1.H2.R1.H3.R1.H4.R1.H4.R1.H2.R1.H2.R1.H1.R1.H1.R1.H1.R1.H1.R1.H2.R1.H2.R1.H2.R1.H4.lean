import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2173072 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 1941709) (lf 132507192090855)) (node (node (lf 1695919) (lf 117659019165736) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 136904298930391) (lf 141304358887647)) (node (node (lf 119307817394325) (lf 119861129461846) (lf 119307817394325) (lf 119307817394325)) (lf 69823350956063) (lf 8265145767599913156766) (lf 3391803)) (node (lf 12013838499) (lf 56630687948871) (lf 136905372803303) (lf 3195259))) (node (node (node (lf 1122437) (lf 12080021521) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 335897) (lf 1794139) (lf 141304358904001)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 4362477601) (lf 141302345441441) (lf 3375445)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 9150666052579048063176) (lf 12080021509))) (node (node (node (lf 6198790635083801870468) (lf 15301640209) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452267) (lf 14698602707) (lf 141303419314353)) (node (node (lf 117108257235091) (lf 136351925076026) (lf 117108257235091) (lf 117108257235091)) (lf 103916399648939) (lf 1843413) (lf 3227907)) (node (node (lf 1302559) (lf 17047568510) (lf 1302559) (lf 1302559)) (lf 13624713411) (lf 1603340847750348836) (lf 3440993)) (node (lf 56628003266595) (lf 128107668971721) (lf 1071986469458493610) (lf 15435874309))) (node (node (node (lf 1417373) (lf 109961363914776) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 1761367) (lf 16712007896)) (node (node (lf 87421443301523) (lf 123158724870216) (lf 87421443301523) (lf 87421443301523)) (lf 103916399665309) (lf 69825364418591) (lf 3162383)) (node (lf 53330676293663) (lf 117111478853827) (lf 128108608643271) (lf 3309935)) (node (lf 97318121808009) (lf 129207314800843) (lf 132507057823949) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 1916935) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 7449862223) (lf 140203907735783)) (node (node (lf 270353) (lf 126455112319016) (lf 270353) (lf 270353)) (lf 846776247694688404) (lf 136904298930389) (lf 140754603065566)) (node (node (lf 972865490711134356) (lf 15705227350) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115691405471) (lf 9371950412022486253726) (lf 3227973)) (node (lf 15235080355) (lf 118210990497987) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 1105927) (lf 12885426193) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (lf 4362510361) (lf 14967070875) (lf 17249018049)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 141300197728433) (lf 15369789635) (lf 3490133)) (node (lf 99517413531813) (lf 1477220814650114056) (lf 9150666052579047833768) (lf 12885426181))) (node (node (node (lf 368657) (lf 1916945) (lf 368657) (lf 368657)) (lf 8781505959783715651750) (lf 14698569875) (lf 9445818464106941382832)) (node (node (lf 117108525703317) (lf 117660629778496) (lf 117108525703317) (lf 117108525703317)) (lf 102816351084699) (lf 1745053) (lf 3514795)) (node (lf 10805829787) (lf 14161600707) (lf 130307766132901) (lf 3375461)) (node (lf 127004935774371) (lf 7969930299079227113608) (lf 62129722662989) (lf 16107044869))) (node (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (lf 8855301943827497287824) (lf 188022327394326) (lf 1040443)) (node (node (lf 711652314142883974) (lf 131954818023496) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115557138605) (lf 123710025195679) (lf 3293455)) (node (lf 87045020344130017658339344) (lf 125907840344261) (lf 131407143526599) (lf 3457393)) (node (lf 1044931881915957412) (lf 1053962173398221003) (lf 15906676941) (lf 12885426183)))) (node (node (node (node (lf 1597587) (lf 16643981319) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 16040730831) (lf 131407411994831)) (node (node (lf 1319057) (lf 139649252048936) (lf 1319057) (lf 1319057)) (lf 170428463366166) (lf 136904298930377) (lf 140203706269886)) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (lf 140200551866543) (lf 1585320401457250336) (lf 3408201)) (node (lf 1351717) (lf 127008023060679) (lf 132506789388457) (lf 1105925))) (node (node (node (lf 581639) (lf 14227767313) (lf 581639) (lf 581639)) (lf 4228243499) (lf 132506252353737) (lf 1657386792661942320)) (node (node (lf 46730922074131) (lf 116560715481146) (lf 46730922074131) (lf 46730922074131)) (lf 8120606745) (lf 122610245066907) (lf 141303956250849)) (node (node (lf 10537361557) (lf 136354743648356) (lf 10537361557) (lf 10537361557)) (lf 1153027620231151792) (lf 15504007331) (lf 3424599)) (node (lf 6641602578041397330052) (lf 128107132035271) (lf 130307900334283) (lf 14227767301))) (node (node (node (lf 630829) (lf 16643981329) (lf 630829) (lf 630829)) (lf 62126769446957) (lf 22817710100) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 126456722931776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846779546229620890) (lf 53332690034767) (lf 3211529)) (node (lf 10671579287) (lf 8338874188302428700867) (lf 1044961022799544484) (lf 3506533)) (node (lf 1035920284480454790) (lf 8560262142083443753096) (lf 132507057873101) (lf 17046741118))) (node (node (node (lf 1302673) (lf 131951596797976) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 999917878962176198) (lf 17248919741)) (node (node (lf 18143619768341) (lf 119860995244116) (lf 18143619768341) (lf 18143619768341)) (lf 12953559197) (lf 122610245099727) (lf 3227941)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 1071984270166999206) (lf 3375481)) (node (lf 1400875) (lf 14027432139) (lf 69826572574823) (lf 14227767303)))) (node (node (node (node (lf 73733) (lf 10200743953) (lf 73733) (lf 73733)) (lf 12684992683) (lf 14966972615) (lf 140203773452495)) (node (node (lf 1234000593027235859) (lf 116560312827956) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 991285) (lf 9150593986187843240136) (lf 17249067201)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (lf 1144019321196232862) (lf 17248821471) (lf 3162443)) (node (lf 55528894341157) (lf 127008023109831) (lf 136905372803273) (lf 1089553))) (node (node (node (lf 1630343) (lf 14630469649) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 14430150867) (lf 141303419347177)) (node (node (lf 46732801155093) (lf 125356808634426) (lf 46732801155093) (lf 46732801155093)) (lf 1531963) (lf 1794261) (lf 3162371)) (node (node (lf 1319069) (lf 136354877866086) (lf 1319069) (lf 1319069)) (lf 1153027620096835744) (lf 1876069) (lf 3391835)) (node (lf 1368103) (lf 119311039013061) (lf 131407411765419) (lf 14630821978))) (node (node (node (lf 1679505) (lf 92369177608216) (lf 1679505) (lf 1679505)) (lf 106114751783085) (lf 14564368581) (lf 141303956185305)) (node (node (lf 5838675991) (lf 139650862661696) (lf 5838675991) (lf 5838675991)) (lf 106115557187757) (lf 53332690001951) (lf 3244301)) (node (lf 14966579351) (lf 55531042054213) (lf 196819964190790) (lf 3457383)) (node (lf 26940786663461) (lf 129206375243971) (lf 130307900350637) (lf 10200743943))) (node (node (node (lf 1433735) (lf 102265856147496) (lf 1433735) (lf 1433735)) (lf 1387141674136010772) (lf 999917328870719638) (lf 2089087)) (node (node (lf 119307280507029) (lf 15705210964) (lf 119307280507029) (lf 119307280507029)) (lf 1564735) (lf 140202699612319) (lf 3309873)) (node (lf 2617548835) (lf 56629748359235) (lf 132506789404901) (lf 3473785)) (node (lf 129204227498147) (lf 14027432133) (lf 69826572574767) (lf 14630469639))))) (node (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 1695823) (lf 140203907735787)) (node (node (lf 927837191354318982) (lf 119858042454056) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366241173668) (lf 136903762043081) (lf 141304358887615)) (node (node (lf 119307280490633) (lf 123159664394326) (lf 119307280490633) (lf 119307280490633)) (lf 8523341883) (lf 9371954918371161194654) (lf 3309885)) (node (lf 15235063971) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 1220741) (lf 12080783412) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 991273) (lf 1558297154224209946) (lf 141304358772929)) (node (node (lf 120409073868947) (lf 15705309280) (lf 120409073868947) (lf 120409073868947)) (lf 106115691421873) (lf 9445746397715736690848) (lf 3391829)) (node (lf 99517413499043) (lf 1646665) (lf 9150666052579048063144) (lf 12080685108))) (node (node (node (lf 7379382255801213173892) (lf 15302008932) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226791) (lf 14430134467) (lf 9445818464107210014896)) (node (node (lf 99516339626131) (lf 139650460008506) (lf 99516339626131) (lf 99516339626131)) (lf 105015911276715) (lf 1843405) (lf 3416479)) (node (node (lf 2214846487) (lf 136355548954736) (lf 2214846487) (lf 2214846487)) (lf 14161584323) (lf 128108474425541) (lf 3473761)) (node (lf 6912532515) (lf 119311039013001) (lf 1062978719843958954) (lf 15436128358))) (node (node (node (lf 1679517) (lf 116558433779736) (lf 1679517) (lf 1679517)) (lf 132504104607913) (lf 188022797295686) (lf 140754200363224)) (node (node (lf 118207768879251) (lf 125357748158536) (lf 118207768879251) (lf 118207768879251)) (lf 12685107381) (lf 123710025195735) (lf 3211535)) (node (lf 53328528777241) (lf 125907571876035) (lf 131407277777095) (lf 3375473)) (node (lf 128104984289445) (lf 129207314768067) (lf 132507057823917) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 1917063) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 14027448523) (lf 140203907735759)) (node (node (lf 401425) (lf 15704850472) (lf 401425) (lf 401425)) (lf 103366241058964) (lf 136903762026697) (lf 140754603065534)) (node (node (lf 972861642219094152) (lf 131955757547606) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200686117051) (lf 1843297) (lf 3211591)) (node (lf 12013887651) (lf 127007083520195) (lf 128108608430249) (lf 3441023))) (node (node (node (lf 73735) (lf 12886089792) (lf 73735) (lf 73735)) (lf 1433647) (lf 114912858317001) (lf 62129856946257)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 8120705077) (lf 14698569931) (lf 17248952545)) (node (node (lf 2214830101) (lf 126459138850916) (lf 2214830101) (lf 2214830101)) (lf 141300197728417) (lf 15369789603) (lf 3539285)) (node (lf 125905692598437) (lf 1477224663142154248) (lf 9150666052578913616040) (lf 12885991488))) (node (node (node (lf 630801) (lf 1917073) (lf 630801) (lf 630801)) (lf 1450033) (lf 8043744303020015894674) (lf 9445818463007429755056)) (node (node (lf 117110136316053) (lf 119859653066816) (lf 117110136316053) (lf 117110136316053)) (lf 855787295844221098) (lf 1008926177527169180) (lf 3547567)) (node (lf 10805829783) (lf 15235342531) (lf 128108474179749) (lf 3391845)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 62129722662957) (lf 16107217008))) (node (node (node (lf 385041) (lf 125354526933016) (lf 385041) (lf 385041)) (lf 12550840499) (lf 122610110881991) (lf 745531)) (node (node (lf 963857191877664902) (lf 136352864600136) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115557138589) (lf 140202833862871) (lf 3522835)) (node (lf 106113677910169) (lf 125908377247941) (lf 127008828350631) (lf 3482023)) (node (lf 1044928033423917192) (lf 1679437) (lf 15906676909) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 16644104312) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 13893198023) (lf 131407411994799)) (node (node (lf 1450129) (lf 102266661453876) (lf 1450129) (lf 1450129)) (lf 532533) (lf 123709622395033) (lf 17249067257)) (node (node (lf 32437539397651) (lf 125358956118106) (lf 32437539397651) (lf 32437539397651)) (lf 140200551866527) (lf 1585320401457250336) (lf 3424585)) (node (lf 55528357404707) (lf 118211393151171) (lf 136904835899593) (lf 1089543))) (node (node (node (lf 1122439) (lf 14228267092) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 8265082710607389065360) (lf 1657386792527724592)) (node (node (lf 46731190509587) (lf 117660227125306) (lf 46731190509587) (lf 46731190509587)) (lf 4362412057) (lf 999919527894007962) (lf 141303956250817)) (node (node (lf 12684861595) (lf 139653278580836) (lf 12684861595) (lf 12684861595)) (lf 1153027620231151776) (lf 15772442819) (lf 3473751)) (node (lf 8412490009117514285188) (lf 128107668906183) (lf 130307900334251) (lf 14228168788))) (node (node (node (lf 9887797121271134814212) (lf 16644186232) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 186922681532436) (lf 15168323762)) (node (node (lf 7822230220957683957892) (lf 15705047104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855786745484361882) (lf 69825498701915) (lf 3227913)) (node (lf 12819095707) (lf 1613893) (lf 1062975421309026468) (lf 3359079)) (node (lf 1035923583082487942) (lf 1486230763086635074) (lf 132507057873069) (lf 1187847))) (node (node (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 999917878962176150) (lf 2105533)) (node (node (lf 2214797321) (lf 123159530176596) (lf 2214797321) (lf 2214797321)) (lf 12685058221) (lf 140202699612375) (lf 3178801)) (node (lf 8265006124671624773776) (lf 8412670172896167501956) (lf 1044962122311188646) (lf 3408249)) (node (lf 102816082665643) (lf 13758980293) (lf 62129856897103) (lf 14228185172)))) (node (node (node (node (lf 172037) (lf 10201735192) (lf 172037) (lf 172037)) (lf 15906218155) (lf 16040714439) (lf 140203773452463)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 532521) (lf 8265118743802991411352) (lf 141304358969585)) (node (node (lf 120409073885339) (lf 136354072559706) (lf 120409073885339) (lf 120409073885339)) (lf 1581121) (lf 17248821465) (lf 3195211)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 136905372803241) (lf 1187973))) (node (node (node (lf 40134926082057) (lf 14630920282) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 14698586323) (lf 132507057856689)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 11584834534455803985946) (lf 14698586269) (lf 3187075)) (node (node (lf 12684861589) (lf 139653412798566) (lf 12684861589) (lf 12684861589)) (lf 1597507) (lf 195720318328900) (lf 3318163)) (node (lf 56627600613411) (lf 128107132035269) (lf 129207851638955) (lf 15033475168))) (node (node (node (lf 1286277) (lf 98966247473176) (lf 1286277) (lf 1286277)) (lf 106114751783081) (lf 14564368533) (lf 140754200363224)) (node (node (lf 47830836371475) (lf 116561655005256) (lf 47830836371475) (lf 47830836371475)) (lf 106115557187741) (lf 69825498701903) (lf 3260685)) (node (lf 14966841503) (lf 55531042086981) (lf 196819964190758) (lf 3506535)) (node (lf 97318121824421) (lf 129207314784459) (lf 15906726093) (lf 10201653272))) (node (node (node (lf 1695879) (lf 105564391079976) (lf 1695879) (lf 1695879)) (lf 103915996995749) (lf 119311441764553) (lf 8523735135)) (node (node (lf 119307817394327) (lf 131955623329876) (lf 119307817394327) (lf 119307817394327)) (lf 4362592315) (lf 140202699579599) (lf 3391797)) (node (lf 1306066984232058915) (lf 56630151028807) (lf 136904835916005) (lf 3506553)) (node (lf 129205167038635) (lf 1712333) (lf 69826438291535) (lf 14630838362))))) (node (node (node (node (node (lf 1335429) (lf 15435874311) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 5436465223) (lf 132507192090831)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 103366241173652) (lf 119311441666201) (lf 141304358756543)) (node (node (lf 720660063086346376) (lf 125358687682646) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523341855) (lf 9371954918371161129118) (lf 3350935)) (node (lf 11476983971) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 1351813) (lf 12482723857) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 62128917192781) (lf 9372026984762097385646)) (node (node (lf 12013723795) (lf 15704948788) (lf 12013723795) (lf 12013723795)) (lf 991257) (lf 14967070931) (lf 17249018097)) (node (node (lf 837756402579759250) (lf 131956428636256) (lf 837756402579759250) (lf 837756402579759250)) (lf 141300197744817) (lf 15504023779) (lf 3424597)) (node (lf 125905692565667) (lf 1477224663142154308) (lf 8855486620552901755048) (lf 12482723845))) (node (node (node (lf 7379454313395251101828) (lf 15435874321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452263) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 117110136283283) (lf 109964048269376) (lf 117110136283283) (lf 117110136283283)) (lf 105015911276699) (lf 1843357) (lf 3449251)) (node (node (lf 4228112411) (lf 139654083887216) (lf 4228112411) (lf 4228112411)) (lf 15235326147) (lf 128108474425509) (lf 3490145)) (node (lf 6912598055) (lf 128107668906121) (lf 1071985919098699946) (lf 1916933))) (node (node (node (lf 1679533) (lf 117657945423896) (lf 1679533) (lf 1679533)) (lf 8855234388183685070992) (lf 1540282755446259734) (lf 140754200363224)) (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 12685107373) (lf 123710025195727) (lf 3244303)) (node (lf 53330676293661) (lf 125908377182403) (lf 131407277777063) (lf 3408241)) (node (lf 128104447385737) (lf 981897982156300482) (lf 16175177933) (lf 12482723847)))) (node (node (node (node (lf 1597575) (lf 16107044871) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 14027448519) (lf 140203907735727)) (node (node (lf 663569) (lf 131952670539816) (lf 663569) (lf 663569)) (lf 516135) (lf 119311307448473) (lf 140754602934462)) (node (node (lf 972865490711134344) (lf 136353804124246) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200686117039) (lf 193520556818512) (lf 3227975)) (node (lf 15235113123) (lf 118211393167559) (lf 136905372803301) (lf 3473791))) (node (node (node (lf 188423) (lf 13422362641) (lf 188423) (lf 188423)) (lf 3288719399) (lf 132505178595529) (lf 1657386792662171728)) (node (node (lf 7748434236364146507923) (lf 105565599039546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557105689) (lf 14698569883) (lf 17248952513)) (node (node (lf 4093911069) (lf 15705342052) (lf 4093911069) (lf 4093911069)) (lf 141300197630113) (lf 15772475619) (lf 3359063)) (node (lf 125906229469349) (lf 1477224663142137864) (lf 131407546245323) (lf 13422362629))) (node (node (node (lf 368645) (lf 16107044881) (lf 368645) (lf 368645)) (lf 62126769446959) (lf 1744981) (lf 1859795)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 855787295844221082) (lf 1826911) (lf 3383707)) (node (lf 12819112095) (lf 14161633475) (lf 1062977070778040516) (lf 3424613)) (node (lf 127005338427555) (lf 8560262138234951729288) (lf 132507057873125) (lf 16643981317))) (node (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (lf 12148170915) (lf 118211661586583) (lf 207816154103866)) (node (node (lf 963857191810515078) (lf 139651399532616) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953559221) (lf 140202833862863) (lf 3277089)) (node (lf 106113677893785) (lf 7822338331541218279556) (lf 131407143297191) (lf 3506545)) (node (lf 1044931881915957384) (lf 5436448837) (lf 8855504637150434525356) (lf 13422362631)))) (node (node (node (node (lf 873787397950718084) (lf 17046683655) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686315) (lf 14966972619) (lf 140203773485263)) (node (node (lf 1712273) (lf 105565196386356) (lf 1712273) (lf 1712273)) (lf 434217) (lf 136904298930329) (lf 17249067249)) (node (node (lf 102815008792731) (lf 126458467762266) (lf 102815008792731) (lf 102815008792731)) (lf 864796144299262110) (lf 193520556703776) (lf 3457353)) (node (lf 55528894275619) (lf 127007486173379) (lf 136904835899561) (lf 1106053))) (node (node (node (lf 1237127) (lf 14362001425) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 8855446076609906966672) (lf 132507192107241)) (node (node (lf 46732801122323) (lf 119859250413626) (lf 46732801122323) (lf 46732801122323)) (lf 8120705065) (lf 15101288661) (lf 141303956119745)) (node (node (lf 1286299) (lf 15705358438) (lf 1286299) (lf 1286299)) (lf 9445602264933595480224) (lf 15772442787) (lf 3490135)) (node (lf 8412526037914533249156) (lf 119310502125705) (lf 131407411962059) (lf 14362386518))) (node (node (node (lf 1286289) (lf 17046683665) (lf 1286289) (lf 1286289)) (lf 91880723694654925561987088) (lf 186922681532436) (lf 2039929)) (node (node (lf 7822230220957885309060) (lf 131954281152576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11658630518499585654812) (lf 53332690001999) (lf 3178765)) (node (lf 14966579355) (lf 46734412128323) (lf 1062977070777794724) (lf 3408231)) (node (lf 1035923583015338118) (lf 113813212455107) (lf 15906726117) (lf 1105937))) (node (node (node (lf 1695889) (lf 139648178307096) (lf 1695889) (lf 1695889)) (lf 837768498751226002) (lf 972895731106496662) (lf 1941693)) (node (node (lf 88520954929301) (lf 125358553464916) (lf 88520954929301) (lf 88520954929301)) (lf 12685058205) (lf 122610245099679) (lf 3211569)) (node (lf 8265006124671624741008) (lf 1630279) (lf 1071984270166769830) (lf 3424633)) (node (lf 129204361732267) (lf 1679563) (lf 62129856897071) (lf 14362001415)))) (node (node (node (node (lf 303109) (lf 11274616849) (lf 303109) (lf 303109)) (lf 11879686309) (lf 16040845519) (lf 9372026984762366017742)) (node (node (lf 10403094675) (lf 119858847760436) (lf 10403094675) (lf 10403094675)) (lf 532505) (lf 9150593986187843240088) (lf 141304358969569)) (node (node (lf 102815008776339) (lf 139652607492186) (lf 102815008776339) (lf 102815008776339)) (lf 35738356162593) (lf 15101272225) (lf 3178833)) (node (lf 95119098552483) (lf 8486430125394151096454) (lf 132506789159081) (lf 10201636888))) (node (node (node (lf 79790579942186610048679940) (lf 15033171985) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 14295916739) (lf 141303419347153)) (node (node (lf 86321931657363) (lf 15704997946) (lf 86321931657363) (lf 86321931657363)) (lf 105016045559987) (lf 1794253) (lf 3195139)) (node (node (lf 1286293) (lf 16108044400) (lf 1286293) (lf 1286293)) (lf 4765294659) (lf 195720318328868) (lf 3375457)) (node (lf 56628003282983) (lf 128107668906181) (lf 1071986469458690250) (lf 15301640197))) (node (node (node (lf 1417349) (lf 102264782405656) (lf 1417349) (lf 1417349)) (lf 106114751766697) (lf 14295802005) (lf 17181909224)) (node (node (lf 5838659603) (lf 117661166649416) (lf 5838659603) (lf 5838659603)) (lf 12953559227) (lf 69825498701855) (lf 3293453)) (node (lf 8191210140627843104918) (lf 97926090784102505085681668) (lf 196819494158374) (lf 3539303)) (node (lf 128104447402149) (lf 120410416439491) (lf 15906726061) (lf 11274616839))) (node (node (node (lf 1433759) (lf 109962437656616) (lf 1433759) (lf 1433759)) (lf 103915996995733) (lf 136903762043093) (lf 8523604031)) (node (node (lf 119307280507017) (lf 136353669906516) (lf 119307280507017) (lf 119307280507017)) (lf 8523358271) (lf 140202699579551) (lf 3522869)) (node (lf 11208532131) (lf 56630687899719) (lf 128108608659657) (lf 3539321)) (node (lf 102816082649251) (lf 1679557) (lf 69826438291503) (lf 15033171975))))) (node (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 7449731143) (lf 132507192090799)) (node (node (lf 139273) (lf 125355600674856) (lf 139273) (lf 139273)) (lf 99517749035156) (lf 136903762043033) (lf 140203773386943)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115691405487) (lf 9371954918370892693662) (lf 3547567)) (node (lf 12013854883) (lf 113812943986883) (lf 136904835915977) (lf 3359103))) (node (node (node (lf 1613957) (lf 12483436602) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 62128917192777) (lf 9372022478413690945710)) (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (lf 4362510377) (lf 14967070923) (lf 17249018081)) (node (node (lf 981871590655615122) (lf 136354475212896) (lf 981871590655615122) (lf 981871590655615122)) (lf 141300197744801) (lf 15772459235) (lf 3473749)) (node (lf 125906229436579) (lf 12101424440460528091144) (lf 9150634525732254580904) (lf 12483338298))) (node (node (node (lf 237585) (lf 15436226662) (lf 237585) (lf 237585)) (lf 16040583343) (lf 14698569923) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 116561118134336) (lf 99516339658901) (lf 99516339658901)) (lf 105015911211163) (lf 1745101) (lf 3482023)) (node (node (lf 4228112407) (lf 139654620758136) (lf 4228112407) (lf 4228112407)) (lf 13624729795) (lf 130307766132933) (lf 3514795)) (node (lf 96218610196643) (lf 8560262142083443769540) (lf 1941613) (lf 1917061))) (node (node (node (lf 918828892453732484) (lf 119856968712216) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827497320592) (lf 188022797295638) (lf 1040475)) (node (node (lf 118208171532435) (lf 15705112648) (lf 118208171532435) (lf 118208171532435)) (lf 12685107357) (lf 140202833862875) (lf 3260687)) (node (lf 53330676293657) (lf 117111747322053) (lf 128108608413863) (lf 3441009)) (node (lf 792726454291169416) (lf 1053955576194228418) (lf 16175177901) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 16107233392) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 14966989007) (lf 140203773485287)) (node (node (lf 1187977) (lf 136350717116456) (lf 1187977) (lf 1187977)) (lf 516119) (lf 136903762026649) (lf 1153061708313116862)) (node (node (lf 972865490711117960) (lf 139652339056726) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200686117023) (lf 193520556818464) (lf 3375433)) (node (lf 8338730055520019054755) (lf 127007486189767) (lf 132506789388489) (lf 3506559))) (node (node (node (lf 319495) (lf 13422960712) (lf 319495) (lf 319495)) (lf 4228259887) (lf 132505178579145) (lf 1657386792662171696)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (lf 8120606761) (lf 14698504347) (lf 17248821441)) (node (node (lf 10805813403) (lf 131956697071716) (lf 10805813403) (lf 10805813403)) (lf 869299194305052832) (lf 15504007363) (lf 3408215)) (node (lf 125906229502117) (lf 128106595147973) (lf 131407546245291) (lf 13422862408))) (node (node (node (lf 368669) (lf 16107315312) (lf 368669) (lf 368669)) (lf 62125695672361) (lf 22817710148) (lf 1859763)) (node (node (lf 6641530511650192507012) (lf 125357211287616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855787295844155546) (lf 53332690034775) (lf 3178761)) (node (lf 14966595743) (lf 15235375299) (lf 1062977070778040484) (lf 3457381)) (node (lf 783718705347707014) (lf 8560262142083443769480) (lf 16175177963) (lf 16644087928))) (node (node (node (lf 9961593105864873607174) (lf 15704719384) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148170899) (lf 122609976533143) (lf 2105581)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 12953559213) (lf 140202833862815) (lf 3522851)) (node (lf 123708011454617) (lf 8412634141899923931268) (lf 1071984270166999238) (lf 3252619)) (node (lf 1044931881915941000) (lf 7315497029) (lf 1957999) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 17046757502) (lf 1089541) (lf 1089541)) (lf 11611234469) (lf 16040714443) (lf 140203773485231)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 434201) (lf 136903761928345) (lf 17249067233)) (node (node (lf 120407194837147) (lf 15705260122) (lf 120407194837147) (lf 120407194837147)) (lf 1144019871287591070) (lf 15101321433) (lf 3490121)) (node (lf 55528894308389) (lf 127008023044291) (lf 128108474212521) (lf 1187845))) (node (node (node (lf 1368199) (lf 14362484822) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 8855446076609772716176) (lf 141303419363561)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 8120705049) (lf 1843419) (lf 9482770504547611443392)) (node (node (lf 10805813397) (lf 131956831289446) (lf 10805813397) (lf 10805813397)) (lf 1153027620231053472) (lf 8634112179769926238370) (lf 3539287)) (node (lf 8412526040113556504708) (lf 128106595147913) (lf 131407411962027) (lf 14630469637))) (node (node (node (lf 1417361) (lf 17046839422) (lf 1417361) (lf 1417361)) (lf 97318524526761) (lf 14295916693) (lf 3080313)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 106115557187765) (lf 69825498701911) (lf 3195149)) (node (lf 12819095703) (lf 55531042021443) (lf 1892455) (lf 3424615)) (node (lf 1384489) (lf 129206509478091) (lf 130307900350669) (lf 1187975))) (node (node (node (lf 1302663) (lf 98967321215016) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 999917878962077846) (lf 17181802684)) (node (node (lf 84122774184073) (lf 126458065109076) (lf 84122774184073) (lf 84122774184073)) (lf 7084401006900703232156) (lf 140202699612367) (lf 3244337)) (node (lf 8265006124671490523280) (lf 47833655337027) (lf 1071983720075411622) (lf 3449251)) (node (lf 102815948431523) (lf 15906480331) (lf 69826572574799) (lf 14362402902)))) (node (node (node (node (lf 565253) (lf 11275477032) (lf 565253) (lf 565253)) (lf 12685025453) (lf 8781650092566125297862) (lf 9372026984762366017710)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 991297) (lf 9150593986187708924056) (lf 141304358969537)) (node (node (lf 120407194820755) (lf 125359358771296) (lf 120407194820755) (lf 120407194820755)) (lf 35738221944865) (lf 17248821409) (lf 3342673)) (node (lf 99517145063587) (lf 8486466157489772093574) (lf 136904835670185) (lf 11275378728))) (node (node (node (lf 110512261243017) (lf 15033573472) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 14295916691) (lf 141303419314385)) (node (node (lf 99516071190675) (lf 131953878499386) (lf 99516071190675) (lf 99516071190675)) (lf 105016045559979) (lf 1794205) (lf 3219847)) (node (node (lf 1548445) (lf 16644915320) (lf 1548445) (lf 1548445)) (lf 13356277955) (lf 195719848296484) (lf 3408225)) (node (lf 6912548903) (lf 128106595131529) (lf 1071986469458690218) (lf 15301910628))) (node (node (node (lf 1679493) (lf 105563317338136) (lf 1679493) (lf 1679493)) (lf 132503030833321) (lf 972894631594852500) (lf 17181909208)) (node (node (lf 5838725143) (lf 119860189937736) (lf 5838725143) (lf 5838725143)) (lf 103916399665325) (lf 69825364451415) (lf 3326221)) (node (lf 1318945) (lf 112713432342723) (lf 1612349146650951718) (lf 3285391)) (node (lf 128104984289447) (lf 129206509461699) (lf 16175177957) (lf 11275395112))) (node (node (node (lf 1695903) (lf 116559507521576) (lf 1695903) (lf 1695903)) (lf 99517816152213) (lf 119311441764505) (lf 1720444884026638398)) (node (node (lf 88520954912905) (lf 139652204838996) (lf 88520954912905) (lf 88520954912905)) (lf 69823350956079) (lf 9371954918371161194702) (lf 3359031)) (node (lf 11476967587) (lf 56630687883331) (lf 128108608659625) (lf 3187075)) (node (lf 129204361715875) (lf 15906480325) (lf 13503584176538181550126) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p2173072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb2520c4270e4a28342864a3f93821d2251ec37d0ab128ee21d86529473149c3294a3784d60b5c1414a35884e144a519c7530f121c3a518c64f0b7d28be51087bc9423284422a4a2d8e4628ae3c2873e94530cfc1ce456b8ad6194a513c12305a517862f08066944b17343224a2389b619fa510c01f003a14fa502c5e51409287e2f88558943b17c42ad4a1b89f6286630c8688942f0e442b74a1593b61cf24f3c68b13ce1a32509c243010528463928a0f8a2a283636287409417160432d4a0986ea156237dc7850df5281e3c2874a940b179c0334a0393821cf2500c5990cb527fe362877493fb167c33049fb82b60c5a4fcc26b059927de17182cc93eb13c41f084b293e717ac03349f18b1219724f7c4810d6a196a4f6c47d0cc1103623e865e8763120434e84eb0a4611cc23b8443081a196c1d8839c8037007c00d845293d713d423c46fd84c60ce2365c6cb0df927a613181ec93cf13f430680828e530bbc03346c98d921ca24f2c6a90cbd278e229874f8e9e27863b5872693bf1c444eec7850e45276e3c4878693b327043b849d789e611e24eac6c90e2d274e2ea867693a30e0423184090ab1273e39887770f152736359865c93970e442b949c98dca1c363b7870c938f10e423d8474938b0bb419c49c38d320bb433b49c18f121d4a4dfc3fd00cd26f61ac853e93771a744dcc4950cbd26de21c847d08e526d62a8854f07fe0db24d6c41b135926ce30d841b010526c610185c4935f07242c48572935b091c04149ab8d361a224d4c53100290f5e1eb8922934f07cc167499b86260c4404149978c16264634a868893031d2c3c2877292ff037c06e895892eb1dac3ac495b815e11421ebc3d712b616e410081fb107e1ffc3dd83f500ce12fc48886671252266c345868906261054041495b87ae080c0fd883f0ffe1eec4c8895b0c9a19444b989110cce24a44ba85bd0b8e25942ea891f132e0b3418588cd13020054050843f11e625fc47089a386b214ec3a786c70e4e26824bfc5c70cde23cc4d1897e934b1b1c3a749a3923e1eec32e89a30b3e14f444281b3032e0a2444f49818ca210f44798981027a25fc32e89a30a7614f41ac819111c20a242cf889f032e22124d1c74f0d8e1c9c4d088e10b3e0a6c44249a186b2113a4cfc4970cbd2676434899981b202e423384511317262c39649978f761ffc1eb820312b625cc32689750b7a20fc4b280ab022a25f24bac7bb0ffe0f5c101895b12e624443338929132216bc4ce495b87ae07ec41f87bb132e256c49486671222046c4ba495b87ae265c164895b0b6e194a4adc3d7107e1eec09a8965132208043ff85bd12da19dc08e86930106256c49349979332265c25989110cce24a44cf866f0d11267e4c88997096624443338929133b19dc4cdc6990d2625fc46649998ffe20fc1eb8991132e12cc4888667125216bc4b88313059a09ac33b889f0d320a4c466499793220f5c0fd89971222199c494899b13321a062d786810ced266e32785b30cee1a1416649998b7a19bc34582c30ca5265e41f87bb132b12f425f806693230b7417189911199264e296865293230a4c44f498f816a11424bdc37d06b225ec227898b8d9a1c824c4c5530a9a16540d849858d9a25ee396846292d300040cc896892e71124223801487af20fc3dd897312f6193c16883d71252199c48882e705ca25d625e806687af0f5c4b9897b0c9e0b44169883f0ffe1eec1898971131a17021ebc97312f6193c16882d3107e1ffc3dd897512520c4c188808307ae26224bdc973107e1ffc3dd89851252262c4b885c5131e0b44167827104e625ec00a498f8ffe20fc4c28929131625c42df87bb1319262e4c2892912e620fc3ff87bb06260b3c169827104e600544c585c3131b0b9c4b2498b907e1eec1ec898985ce0b94033498592e620fc3ff87bb0cce24444c283e312ea0b444c3c27104e600524bac2e712e926162e18983897e25924bcc5bf0b8a089c1fb806692e725cc099883f0f7625944bc4973907e1eec4b9812304e6046448882cb0cce24a41858965119a19dc4c0c69312ff0a7c4934973907e1ffc3dd896d12fe046c4c0801504e20b2c4b989650b7d25fe4be89110cce24a44bf892706260b2c1358299113d25fe3dd87ff12fe09c41628015130224444be866702aa25dc4944981907e1eec08d896512dd25fe3dd87ff12da20fc165815312e616fc2e283f712f600544be811b07c2019c04182250486063a4bec135024d25ee41f87ff07c60f7c48880830cce0c44494497382a620fc3ff87bb048e020c30a8417125225cc3338911023625924bcc973107e1eec09982e507ea019a4bbc6930d1925d641f87bb0cce244417283db00cd25ce41f87ff0f76170c2e085330a6a0054091811d1222199c49489718c2e185404146e38dc61b5e02986bf8d7e1b5a35cc6b9000125be29983e30b8525b62998535002925ae000896980a61ae43bf86d48dff1e2437f471d8dc21dfc38e49678ea615624b2c5dd0bb6019a4b1c26b05ae0b324b0c39108e1257e1c3895d87ba0d424adc0810b7a14d42e0895b0d1619dc10c82bf0409256e34c895092b3070c0e28957800201bc35e87830dc52556371806e92a70d141a085bc92a30a7c466494f8886111400a494d839215ca4a5c299053e22524a4c023013a04c4092807100cd) (ReplayFast.packedGroup 6 0x2bee06b846695f3290c39e447b8c06212a053c47b014e01d403884b90982140257bc787159f1e243b1447b88f62b3a57ac091011e0a641528823103611fc579c0cb021d2b3e053807500e212e4260850488f71b0c42784eb107e029c2668acf10a628344178acb014e11ec04a8091011e0434087846f15df11741e449b18a6a26c2567c69308192b1e2e38676957b1a4c31986310b8e17bc55e884a8d9b031414446c38d2a2ada119c1970a79029e02c8055014e08cc27584f3099508ce0538833099a016402a8857159e20fc2658441094e12a4119884f10962bbc2e7809501261b0c32385ef15e620ac55687870d9a1d243b8865710a616642cd858d0cee20bc40f884305da0d645638822955b024c0488aad0cfd2bce04980950b9e191c2f78af30d9a1e1c5754af38e7a1dc432b88530a1e059c40d8af1890e197a361caef0b9e1f5c3cd86370d4a1ab42de88531056193c4b68657056e1dcc40d86c301c61c8c4ad80ac95df173c04a80930d8a17bc32586a50d5a214c41589ff15d52bb636687710cad2bae17e867e8d8b025404986490cde1912119c05900aa2b3c26584a9094e029c220883f10ae18a441984cd00ea01cc425823310a61b144178ae30e7e1b0c391844f06a60d6442185d50a4e15342de857b0c491b1642b8669104e212c4198aeb108e17c43624ae7812a023c02c879b07920f3c1a98ae70b261d4c42183710d9a254c3a489c98b8e14ea362caeb108e120c04a808f0d8a0f241e7835315ce0c16182844e8d8b1f5c3cd837508de0e244c3865312da02b405784510ab20c164e087208467195c506882f0cd2209c42584610fa602143b887730eea1b3436186c50ea61e1c3918741089e14341a9842315da211c2f8867f0ab615641198305067a0e0c4e4806e95db1f5c3cd852d07220d444c38652941b2b8c506865695d7025404783910b0e120c1e74ae989061982573c59f103e2b960df855a95c7109c2864acf90ae029c271866710752b0e3c58a878eee1d5a313c5cf0c4d14660498091053e271441540a780ea01c40538ac30a0d09f6095850e814f01c403a8ac30a02129c28c80a7099a1f5c5438acf10a61274571826f01da024c048808f053e0414415827d0d320ce2571c8230532214a0e1c1c30ab52b861368ad98532208a567c833106e20fc048808f00e21f5c02a879b15b2003c13680d3104603b4082881b159e126a56cc6930cba193c41b87d70f362b84421884b15c6183c423897b105e0ecc24b83bd06a2206c56c801495c7193c03980570d161714161820495c320dc2bd85930b1a211c417884f15bf0df4213846315bb1cb4366873d0a192b6e02b879b030206c256cc26f10462b3e5608a96950f029c5618519099a2a1c5674ad78a4e212a543c69901260244425833706721a1c1858675150d2b5600780110a6d2b3e329882b159a214c3498acf1326212a567c833106e20fc03a87d7108e2b3c29483a115aa20bc1be84630e661b1c3ac865d0b2a15740df881e95ab025404784970b26206c1e5816706a6113c52cca590e452b3e4238833106e210c4bd882f092e2b3c40d8ad38b3e0acc40f4acf812a023c5678ad186960d141e54acf812a023c03a87d700b21e6c1d0837107952ade55b884a959b0a7c41549a98fae1e6c29789a89587145c28cc51910a62b0c564cac915970a9440d4ac98122023c0864a0d941a1dd228cc07500e2197c28c86930a0d2b1e0cb853e958b03640b384670e5a1b3439e850e958701c43eb80eb0122023c03887d701da026c087450994861dc2053c4a500b20154265851700e201d42848697014d02ae03880550156049a55dc0d908cd029e4198837099a02440478ac31036029c05784510e42043436680d71575029e048808f00e21f5c08380a701d92b0e152865f10a52b0639080d9157f1b3455dc72d08cd2a1e03a807300ae2a1c55d4abd80ea01cc02b868b0d1219dc55d82bf150f08140c5818d150e16f255dc07500b217042df84a7069e0f9255cc2e306292ade04a80930c06173c3234a5d94ba14f255ac05900aa116c2654ab387ce12ca558c6950ced2abe2138632955b0be4181833505ba209a555c1bf0ab92aa6136826f00292a9e1ad853a954b1604551c6a50cb92a86241847d105e0d6441946bd8f061af2371c6e300dd2a7e06c8468946728cc1d249678f12259a54ec0b908a52a6e0dc855a8dab1b540294a99832e26f254bc49710362a5605c84508d77278c29d46b98d761ae2549c37d08c52a4632b80b9151f1dec3648450951b0f2c4174a8b8a762a263a7844e93eb11044fa4a878ca60d342558a7a8e331dfc38c4a8586820fcc1b84a838d5a2a042638728950319dc2648a0494ff0294074472985e21ca253ec4c313e619dc262872894f70fd41f24a798d121a3418789ac94ef13140334a7587fa0db2539c3fd06e129c601a803908f21fda537ca6914db17ac4ca4a6b94d2179c4ca4a698cee0bbc4ca4a67888212cc23c80a3097e0492532c16f0219298e176828494c30e3c2b74a5f8272281252ec9810cad296e12e81ee94b31b0c39f850e94af067c52ac1c703d5294e22987230d861dcc32b49e18e2a278422949ff8f1627fc32b4a518ed61c52527c4cf0a1d29364ee87729497088c0334a498a5a15ba523c6031355273e4e78462948b1ddc3984a438f12)) (q (ReplayFast.packedGroup 6 0x158610185c30cea0b42055c51b097202ac570883f1512212c2968055014e194c2b083e309662d0c580866f0cb9158642188330a5a11843cd87d700ea01641b8856110462894417839b06b215bc22786010c1e1c8c5158948944b025404783d10796125c54b837510361c8406c87890e5a11a22b0c79b0fae2aa2055c84b15122894570883f0a5a146c02a807300ae1e6c3eb84b90baa20cc2a6854f06a6113c39087230f121e14396873f0ac2183c42b894909ae20bc231836306ea19a42b9882702fa261c05545618a5a15c42b086c4944b0254049860114492b8625b851a95b71ddc392844e95431ddc3924a898b0e20bc2bd88430b02212c02a851b014e12dc25c883f10660d6422787230f0a1cfc4a48a0f8d262c924a4c84f10ae1c4e26b8ae28ac305f44b945198eee1d32055c9730ca5015628d88370a32214c02a84870882158432987d7014e02ac23c807114fd158642580a70a3620dc220851910a602ac23c864f00aa120c4178487103612e4419879b0fae25b4293809b10862a8454489bd03220a1c58d40ab906e1464429805509061f5c03a80ab06962b6c1ce40ab8a3620dc22080a700e61e6c3eb80750ca615842598b43058a0b244c380ab072e212c2e2896f0b9e18922b0c0a70a3620dc220851910a6194c1ba8055090620bc243881b096e20fc049809100e601c402b879b0fae01d402c834707ce0e744c38561104e213c21389490d8a19d433785d5164a210c18c8aa1066a0e944158a0f0e25252624187d700ea0d1c1ce805907ce183c052c66910ad015628c8853164e215c053851b106e1464429844108e211cc25c8091011e01cc038805700aa1e6c3eb805913ca0c5c0528ae10ca502960528a7f021e034c135826d129200541a384b295ff1a7c32f45bb8b7612ca38ac7770e25146641b8715109e14643568acc8d8b194c2de85bf07c6062c59445618a361104053807300ae1e6c3eb807500b20e5c2b08653130e2d0c25983e70b9e18042df818b040915862b085690d892bd600880a315651c5628d84b910962bfc57a851b0e2a195c3bc876b0eb2193c22080a700e601c43cd87d712da2c0c18c831702460b7425985bb05a12c0e29a87d700e614b40ea88470a66146c22080a70126023c03a8b0308f20dd41ce855d07662cca581c79b0fae25b4327851b014e01cc03880a3164612cc18a85b50b761a2433982d095ff146c38a86570ef21dac3ac8441014e01c457088570d2202ac2f7884b0a5a16d44238a0914cd2b86327879b0fae19a4413884b12da048c25985bb05a52b6e296884a8e2b146c22087150ca6029c28d8b0315b502ae05380ab0d192b6e2208479014a01c456d8aff14cd2b6e3cd87d715c2005238ac51b096e20fc4198441014e1e6c3eb807500b20dd459a839707220db441784270cae1de4329876b130e1c541d2835910862c2c5a184b307ce17542a685530afe2b6a5a1c07100aa2d060548124966b0dd428d84b7107e20cc57a8441014e01c402a86570ef21dac38a87590ca62cd40088347071212cc4178125084e0e941ac8843109617545804b35908e0dd43eb8075073a0ecc049808f0aba06e4599c1bf03da207a592c60f0d112c36220865296171e6c3eb8aa90ca52bd628d8441014e11cc59280a70a361104049809100e601c43cd87d708e20a7c15182a5053220ac40f881b10460bb4071832f063228dc135819f0ca60d2c00a4aef81460b32291c42702ce145228dc0a7012a024402a80591076146c57784cb0a462c2a577c51b10760254048808f098220fc59a88531666213c57a8837099e283432b8b0d105e1dc440d87890e5a118c233837501ae2bba57acb3515e92cfe4b68652967b1a543048688967725d43994b3396761a545994b3b9076199c55b885696730e74008801306962cde13a8652966b146c59a865e8c4f0254049807300ea1b14313864a966b20ec3498b0a96672c2c41d4b318c622cbe3b58768965b109c1d24b2b84d6194a594c98704092c9e349865e949b195c526844e964b0a7c4158b238d321462291c6970a452c862678ade963f2be42314b1d84de194a58ac5df012a024c352858d0c952c1e21c8470956b14940d6857f0aa11b0e34485ef160e28f4423451b8d862ad442984951036146c58a89c516370a5c41149c5812602444e24b158d862ad4429849510360a74415444b801e004c22546e58dca01ba565c37d153d2ad6361851b0a330a6428c88228d8720ec048808f00aa016441f84cb156a1b0c082883f014e2b2c429847d106e133c58a8b0a96331d0458bc7770e622aea58ac47d106e122c41786930d1217bc583884716270df4588c4630e661dac3ac8558961f177c5584b0d8ee21e2439684cf15751b0e3618b0b8cce215a584ca150a1d1b0e361847d15eb2bd44294b078c1e212a507c167141d1b0e41b84cf01ae01c43eb80eb091a119c417872d0f121cf457186c3109d2c163bd85150e8b1d1c3a24afd8022048c559447b879220ba055c693014e11ec05549a98aba25fc23440ab8ce6029c039807100ae01543488b0505960b344d481270156003c57e8652935312b409189a90ca52c164298b0384d62b62580c65107c625bc16484b295ff0f8c42549a980ea01cc3eb879b135225b4310447b88f61a4257ec5b7040d1b1e39986c70eb21572577caef020d) (ReplayFast.packedGroup 6 0x12dc0fd88f312de135c4c388ef05a211040918b3e929f0c4c4b846f384aa01bc36286f29293018c03085ec8f2f055c0ad89b68eff132426380668dc3130c53b464993b2157231ac287050604ec068446b936a0bde0138550831f0bdc0c7807700f21f8c23586351562173c405463585da2ae2235c18f0d361a2c301880a831f2b343cb869b13ce1a6c3cb8a89159a266c0c7860d04721a2427589490c8e173c45e869b0f2e2a245668649031e183411c868909d6252432385cf076319ac48b420986b2237a0c7c797159a020c27e8a47031e283c2c6892c83a706842a7418f8d361f4c5668797010613f423581570d362a243708443073a11dc24389b7029a0ec4187899b031e231c43182b310fd063e3cb869b151211ac3248acd010613f43448a4703a619443268a0f0c6a2ac409f84cb00be01944a782090efe063a507c69b0cb91dfe0c88aad01551b8634d84fd0d1217bc0ab89b7148e0c3c3cb8acd133611ac54486e108e611e4243837514520e741a586530efe2ac413d8a3f0cba166c4968a0f1116284c5388a250566231a538c2b3118928961ac803b0e2e0ea2509c29b10bd1c5e38b87470eb61562507c8f711ca21b444483590076277e22789df07511dfe31a865c8c932b343cb869b08c213cc220868d0d12291c538860d0106054c0ab84b308f212f451242f788d62b3434d8a890f2e118413b82f709e61104346868914e2266c306808302ae1b8217bc69b0c921dfc17b88031417163432e42f7959a1e5c34d89e70c921dfc566879713360bdc55885df125911ae56687970d36182459e8a0b0b021a2c27e846b0aea26a601b8a128c932b343cb869b0b9e180c558868b0c920afc4cd85c1001a29ea3bfcacd0d361e5c55e847d0cb62aa44d4859b05ba2b9c507877e957b2b3434d8797157a171c5588ad305ed2af6566869b0f2e2af4569cad315cf1834188868a95a7202c3bf4abd8d362a2455e4acd89f6265a55eca8b156f22c433588f095172a2c556c35911cd26a634d82f71562173c32d859b13512aa621c8a81152f008c013845e951b22c44d088ae9513120c50042f78c92183430586030f2e1a6c23082f709e6110425e868d14e2020c0a98157096611e4512c34707cd0bde09f869b0f2e1924305860d0c06182417b80651016020c27e868d029a055c1d889b70995283e3f582a70fbd0bde09f8a0f0c921834305860304ee1e5c17b8a2509fa202c0414a3f8b1a1552512c69b0f2e182c306868d061e020c14a87de941f1a6c3e9c59b0cb919263cb869b0d121a2c27584fb09fa1f4c507865b09060c5411c86430c9217942194a0f8d361e5c345868909f613f43e984eb0b32166c4a483150472191c2e789a9852a222a4a4c3fb08651f4e18682ef05e20c8c0418795140a019c1fd86468f2f1a6c55b477f8106266c39ec4fd0d191c8e40980828dc32ce423c46c58efe1b82313c34107cd11ee48d848b11bd03c62ac8a3f0a7502164218085014a214c28d84b700aa12e44198461012a023c32b8a4d01e21dc41a98359103612743c4882f07921cb41ba8a9e81e3211c02a851b097220cc05284b7107e214c32b87730ee21e143c487230e5a114407884d708f6215a078c0af0122023c078846688f7146c053807300ae1e6c3eb884b0a5a183c344866f0b7a12ac3624085814a214c0428aed0e5902160528853010a2b32078c0d70209021628d84b9014a015423084b710a620fc042849d1066024404780f110ae135c32b84670ee6035c3c2872308a202bc08240f19646214a055c44f0e9e14fa042c84310661f4c04287970cae29343bc877106a60d5c3b5878908f61d6439689d113510296313884f014a211c055884301e2015428d84b9106612dc41f807300ea2c9c42b862509ae17c44bd8b11105e0dd4573884a8d872cec23140ab81e2189c02a851b096e20fc052884708c2025404787d700ea02ac417837d0d86215c4a484d7163d1b0e59380f18c4e213c02a851b097220cc25b883f014a211c07886930d8620ac4e28823052e206c24b882f0cba109c1be87311086165414a881e8e630d641d2872593be113a361c0f10d26146c313884f096e20fc25c88330d861d543ab87850eee1c8c3988843089e0d6439246c381e21a4c05380550d861c9641784970e4a206a398c7670d2619742c98595105e207c213825315791c96569865c81e30154052851b096e20fc25c88330c4e212c42780730f3601d402c88570c4a135c507866f0d5219644158a890f161e1c51287770f120d4c4a9836d0e4a1cc439e8455092e119c28780f110352a2605288470c4e213c2f8851b096e20fc02a8a2b89ae2baa507c0a5108e189c42788570be2146c25b883f00aa135c25c8833141e20ac4e28aad10461e2c3c387770f121c9439e8a97129220ba507c055014a211c28d84b91066215c31384b7107e135c42785f115d60244047878b0f0e1ddc3c487250e621cf422884670a1e02bc07880d7020a206a4b9c6930d11189e3528ab70a3612e44198b1510861a9402a84b7107e029442388570c4e135c2cc897b105d209e34d865a8ac3094c319447b812a023c1ba837d08f502ae2c983d1079e0d8c1d040a59096029c507884b0a3614b405586510f361f5c4b984ab095a15840528826944b0254047878b0f0e1ddc3c487310e7a118c57183751519))) (q (q (ReplayFast.packedGroup 6 0x77c18588ff0fe620cc183830901060d7447a875990661ecc33388f911e2149c2ea83e115ce170a1aec6ad11ee1aa447e81df061623fc3f98833060e0c24041840305f20c6c0eb88310fe223ec1ae88db0eb21dd635788f28eb317c421386570ef21dd43b587770ed21d643c586310c5a287433f8211038a1bce26e86f286bb23dc0ef830b11fe23ec2f886a911fa0c943f98833060e0c2404182f90d5e23cc1ae8b350eee1e2c33f8b3311f2199c26684d711e223bc2208485071a27d423c80a301d12cd63ab8a1d03720a9459a81ec966719fc33384cd09ae23c4477838d157f1104238435d8d5e23cc47b81df061623fc2f886a911fa1fcc41983070612020c17c87b306ba0f1432b8667157e1dd447885c70eee23e43c5899507c219fc0fd84d70b8623bc4b6812313e90d7635488fd157a23dc35488fd03be0c9418588ff063620c43d88a3703ca0d7432b4b29807e043a591c1ab0a9d297e0aa82cc8ba7297c33b45d18ba2174c033496392ca19da37ac1fb05950cae213851483bf0cac47988330f661bd40ef8b228deb0974370432b83be0cac59446c58d8a01ba195c6f511fa0cac46d86570ef21dac3b481df084e258c318824b1645258e37a88fd0656236c32b87790ed61da4213850b12c6077c41987b30bde17c447b88f90a5a2c8c125825d0c66171c2de82dd066604e41fa899509952c7e10d820692c7258c47f4b0393ce18b24b1c6f511fa258c55e4a1387fa154a4c3c4210a25258e37a88fd03be0cac46d87f310660b5c4b1833106660524125826304b6057c47d8083130e23cc276868c930f109c32b87790eea1dac3bb87690e8218c428985ef099a1a3a0efc1df1605178e26b8aba83bf1abc34c88ff0dea23f419588db03be23bc51888f283bf1a6447f81df0dea23f419588db05ba1abc47984270cae1de43ba876b0eee1da43a08a130fe620cc3d985ef0be223dc47c852d0ade14542b88399072e057c56785e30106261c58f41df8dea23f419588db0d3223fc16e86af11e6109c32b87790ed61da40ef8a13942618b20efc6f511fa0cac46d82dd03be23bc518c4d71419077e2f888f711f214b42f786f511fa0cac46d86570eea1ddc3a087790ed61da421387f310661ecc28a815f065e092c12d81df0c6615dc2e38399072e28c4041898716652c7e58f82cc8dbb014c39d86dc96670b341018b1f823a0052585c7690ed61d0a37ac8330f661aa437a4aad8902197a37ac2dd0cee0cc41998221080204e403346bd8d7a000235fc25500a61afc37a4a3194620b2a509c66711e21fcc41987b30b8e23e457382cb12de261a4f3c5c70e970b7433b432b86562c7c3a5872d8b3e1972195c74b06561ecc585824b04c6096c47d8b4d13ce2ab439688f70b162d0c1998b4511f20b5c16d852d01a609cc05086528e5b23f447986570ee21e2439687790ed61d643b488310f621fc450988ff143a287c1c0837f12fe2cca509c8310f621fc4345868d0bde1334318855b0ab2108c1bf897f08cd279e3a58b4d007e0cac3f988330f66035c4f388ff1666124c0b7810f14260cca5a6c59f0cc7125c3314b0b8e960cc416b889916162d2e2cf8b3a9693027409880d2968f05fc0db4b45807e0412567c187030a0b2a3a5cacf04ba20cc3d986990e952cfe01f849702192cd601f8862959f0b7459a832f0d5223f459f81ed0d3223fc58181b90cae1de43b58759143a23dc0e58acf16871fcc419816b01060e3c47c852d0c2215ba59ac32b0b3e23f432b87790ed61d642ce88fb0b1623dc41887b10fe21a6447f8a1f143a0e041bf897f16692cfe01f8ace9427026c5094b3b892e198259cc60f0d212cd63578b3391fa23cc26b899b9336195a58dc5ef149223e2195c8ef16360caa3a5c74b11fd2ca647d826316470b741984ab98b3e120c331432b86562ae458f471d88521c740374b1f91fa2b3e15288628e9726543a5497184060b2a3a5c66711e11c261c48474865725c44778485007e04340b5832b159d1bde13582ca86571ecc242803f0216043409b832b13fa23f40b58833053222641358963017e0b2c0938a37042e26521aec5f10746075c3b98779157e1e143b585c90b961d2c3b48759143a287c0dc81c506ea079c0c8853f06a60cf41ae83c90e1210843b786310dee095258dcaed11322c6c14b886296372bb444c8597090a1984585c29911f92bb60d68a36959f00fc24287f310661ecc16e83310666096c12e816d0106019c1c6842b07920d7c539497192e22b3c5764b038d5a23ea576c8ff05ba2bb4577c27315dd2bb63f980e902a20b3c41987b30cce23e44788ae783f62652567c97111fe23bc55c88fd01c62b3a569c38908e12b3e3f987b30cce23e4478896d0882194c1358abc92e323bc3f988330d321a2c34684fd12e12afe3b987790f0a1dac3a587690eb214f4317855b03222afa566c4f30d212afe12581b903cd2af614c8898957329c44774aad807e05bc249810c93b3276432b4aa9946e226253bc5950cb91d4e567875294e3167c5744a258b3e198a509c2d705b6034a507c3df06a1279e345868d083a0564041497192e223e24dac4d708cd266e55f877092f30da42a6413385a60b2c09989788bc708dc11e832f05b625e22f0c5e30bc1253e2f782f90fe620cc3d9894f11fe19fc33388f113061fcc41987b3132a) (ReplayFast.packedGroup 6 0x7e42df4b8d829e0cd25c5c00d001200da5c4c5270bb2154a01dc03b075915060cb854096cb12f425f8b648c0318042b74b8793a625025c2c5d512812e0e23e865a9703211440286e296ff15442a68225036129ee53d877e96fb14345bdc93d084e239a53dc5eb0a4e19dc11182190aa616fc2e18365082e29ea5bcca2d089d2dc629385d50cee15341fe883b827e132a3dcc83b0f722dc25bbc41b07352dd6292857b0add2dce292854c96e32d9c48b4b6f891e197a5b6c42707552dae2c3865a96d30234044851296cf13242638b6592ca2d8e394867696c320ec006800900161c125afc66916bb19ac48e4b5b87ea0ff41a846c18d821bb25acc35b089d2d5e44e84cf11352d5637583d296a72d4c15a82ab10ed2d4e43d82af11292d46151829910ed2d3e3348b498cce22d25a3cb471692244426f89029693134c26b8900968f24a448784cf12392d0e0fa85c0966b103c20c83ce966729e41a584748267080c0994b0b884a108c3714b03819a0bac1424859854a0a8c42c4afd82aa049a57ac14f02e12b9e0e685768ba3080c2e885be955317442de4a858102105453fc5c50faa081253ec419082a0d4253cc039006a11d217bc02505ed29d6213803b075529ce27f841d0a0a01f40ac86250ac611d2535c07d0a0d28a60128023050d140e29a826d0ca513fe281807f09fd25fe03d80770a0d25b631b86390b79205e21e88138a66194a407c15901d9202e297856e900f09b432981830505200e142828b04da06ca022c08f00891ffe14d829d10b11fee001800504e91fde09e845e8fd7003c13787ea8fe70094011828a8fdf00e401b85768c6705fc31947eb818a1f9e1438285044606ca3f1c5870cc11f7e1f183508fb7122c3ebc5930cc11f562de821b0b8918ce10b81b08a23144458586328f371abc53e40158f9600523ccc7b50fb51e4e3d987d68f231eac3ea47858f761e423c1c7cf0f091e063e887828edf1f1c3c0475f8f5e1dba3a3c7a30ebd1cee3ce87468e731f0c39d47358f7e1ce238dc79f0e691c1e3d3871a8e0b1ee438340838f36020a380c79b0e091bc63cc87008067008401940298f2600a200bc0170de11e56012896c8e9b08d43a6404580420112020c0210081010e0108042807b021c015803c81071e54041400d801a020a005c00b010500260048082802b203c00a47db8fee00523ebc7f300291f563f580148f231ffc00a4785902600523c1c81700291e0640580148edf1fbc00a475f8fc600523a3c7db00291cee40380148e73200c00a47358fbe005238dc7e700291c1e3fd80148e0b1f5c00a47018faa005203cc079002901de03b8014807300e400a4037806e0052019c033002900a601480148de31e4400a407b80f6005201ac0350029014e382805280df1cec03746db8ebe1b6a360c75f0d8100063b780008ddf1dbc37846d38ede1b4a336c7830cd91bae3c1871a8dd31e1439c46e78f0a1c020bdc70702f5026638380988dbf1d1c39a466d8f0219b20bdc6ef02f50266375809880df1ba403746db8dce01ba029c6df00a51b6636c80528d831b6c02940018d8200024acc02d12fd174e0178958812302442e949ff88922bd24fbc44915f9279e01c8a78938b1ab453549b384d627da4d7c039136505a6044816884ab022c12a419b803a066a1c1c03107050e160188384935b14c44d7403d803200f2214c08d0851260e2c98ae892db085c5a3494f8d521d2a3a6c0930e991e2635489c48f0f00e45144777804e29d23bac02714e510de01a8a7e874300e41d0439b80720e6a1cfc039073d0e7601c839c808b00cc0224095812a10da219c095086510d604a8434819f008c06740d180460342069c02301a50996049826484d3024c1344175812205d2020c033008105de0488176808700cc0214171812205c23b5c039135903a601a80e881d700d407541cf806e073a076c03501d90db6013836c81ab008c06a42678126099a0b9c09102e5074601b81d083ab00dc0ea4371804e0dc21b7c02706dd0dce0138372836f00940db41b3804a06ca0dac025036906c601281b08ed3008c5a4462787e6189a3b1c02715091d662ca86608e9b0854133467b8d5a19ea1aec03f0219077e1ae81df061623fc3f98833060e0c2404188330f66199c47c88f10a5a18441f089830b7914762e7867686bb1474131835d10661ecc33dc2dd0ba60ce2321c6430822192a28ec8f711f6147447e81df061623fc2f8835d05ba19ec47a89e70cee1d643bb874d0a7a064414c8aa88eb320cc3d987670c5e092c47c83390272259233dc1df061623fc3f98833060e0c243ac80828a3b0d7428e872d11b514761ae81df10661ecc33d88f305ba1d2c32f86e10a3a1d5e11083388cf7279c18588ff0be21fcc41983070612020c20182f910621ec43f887b3084e19ec3bb8757143a287c1be837911de18b43b187890f0e19fc3b484dd11f225b404b89588ed30c2c47f87f310660c1c18480830cce23e447882dd07c227d44a78ae68cf71d9c581435d8d5a1dd435488fd11f6077c1ae830b11fe1fcc41983070612020c17c89ff11b6109c33d86570ef21dac3b486670c5a23c42e388f916370f8429686110b7919ee35481df061623fc47e867b11b52b9e16385c48cf719ec50649ff91fa0e3c2c58b1b13fe19fc26b88f911de14b43088a1686bb)) (q (ReplayFast.packedGroup 6 0x306e34c868898270e042ac4c0d81be119a2ecc5d9000e00140018c13181a1e0a514ca290f45305e3358704982b1a6434646a3861e1a8c277868c98270c3c003800500061a7c3468159029e304c39d8007000a000c51482970e8d304e0118021020928a60138a288bb3176460a4c0d804e0a6451487a298130b5c1654a238b861dba4f3c69913cd17de2fb8a22980b2a443a34c0387da113a600c48508e51f0e1608204804f001c0028003004e1f0c3c14bff82c2143a407c4e70d191fce2678ae28f870a7c14c87910f4630143f947bf840216fa3dac15b02aa0b3a3cfc4ed132d03ce0ab810480bf120435a865e804f009c3d187f304d62ffc02dcc0d0fa1009e013805f0d521a9c079879d090e016c0118021021e042c17bc0e502e503ce02f86a905521eaa02fc65d000e009c601864f00be009417b87b50f5e000c0028007004e300c3d9846106b22e5405c82ad0cbe1e7c240859b0f76005421384550e4e2774528873f075a03cc28a47b5804e120c32f45179542114202ec37d1555009e3da802709821ecc0018007000a12dc38286a70c9e017c012865f092a124428b873b0f5e017417bc80f0f7d017602e84df0fa2305c600405d86b22b0422740278f6a194402d802700460084003800500061eec609805d0cbe117c35486730f661eac3f98747183a1e74087810b029605ca02ec7b500ba1f443dd8003000a001c609864f184a1ecc613801518361f0c61487af15c61d0455082f7181230643df42f78c9e0bdc4d087be9853304c003800500061f8c2c3873b0cba1aa433987ab0fe630743a34c1b8f76001c0028003002a1ecc6098adf0ebe125c39d8c1b1819309e3d98c130c9e1a9432e8c090b321efc60c87ae984b01743e88003000a001c611c4b91843199c3824c1f86b22de45714c1d82ce296454a4c1b800e0014001826b13321d1a60cc007000a000c4bd83590f86113c2c089dd17360052604c00700be0094407c53917262f223fdc3590b5b065c055405d8f6a01740018005000e16b4407826b0e8e1a4c3dd8c130cbe1fec2478a97852e1cea3fdc0050006001c135874700b6008c010805f0f66132c4cc84f709f212a43ce8083020a0c440b9868b05ba090416747c78c1e1a2a02ec003000a001c3da85ad0ca2016c02f805d09f2132c54b848f181101763da85ad0d260174345841d0106176630b87c680bb1ed42d6805d02b6306428087fb17fe176260cc6870c9e001454287c68f97161c1cd45ad8d26193c02e802700be00944b98c170b5a183c3048bff0cee17b42bd85508b5b305c4b987bb1826194402d8007000a017c00187390b5a132c54b848b0f5e2a4c522874115c61f2c30187c6982f1a4c3468973048e0c4c60ac0830c2a1f1a609c651000e001400184cd09ae133c3e887050d2625cc3468c13048e16b418982c50106105c25945ad8d261a3460b8973048e3054328831517fe01fc0a986770c4216b42594c1786161fec5ff87f2982b1a6c60a4c138ca2001c02f84cd09ae1f44344868d0c1e186430d8c12982b1944003805f1356291c346860d0c16304e1f380831823054c2594c0f931e06640ca80bb12d70d6c1ab896a981b19a43d34c0b8c2229fa5ffcc0500b6001c002800317fe3026600873a980f054c18a4c05800a000c17682dd04e9300e328847d152d30063fd87f305da0a743d54bff8d26197c0118021000626ec5ff8487101e04140a7817297ff25cc3468247062a055c0a681048bb31fcc05289948baf17642eb806697fb032c14246c78d8e11a25fdc37f0702255a5fcc2f305ea019a4dfc67705e60bd44df4a4b8cee153c09f8a4a886310c41e74bf7867e0e825fac2cd04320b4a5f9c9f905a208fc58f4bf1835a153a5f7ca070ec92fb61eb866b116d2fae1eb88b697d320fc00580090f0925a60ca89688c0314b43004be78d3e2bc25f2c15101d12f8e29785310edd2f862cb803f079929fe3278a7e97bf002c006803497bb11d420c8786976702340438bb297b7173c49f4bd984c2191a5ebc6b516dd2f561d7833f06dd2f4e1a3841307352f462628bd093e7023404586308bd317a44f94bd192c60bbc370471f806200b4234405380a61c7a2a0c35b0b921502157c2af175d2e7e2e5862e837706ec2ad42af8cd222445cf82af0d522e725e7c6d30db12f165e283a4855f19a444882af128d284e2938a13179d0fbe21283ef0c592f3e29385530a9e18dc2c7895306d90dde1bb8462979b05942874bcb892e1f5a5e4c54f0aa6164c1b64bc795c6237a585c08d16152f16521870e9787121c33047e3892e1f8a5e0c4270c6125862418960977f17342a64bbd8aa61b0631985c282d302ec22841438a1e14340a18169084a1b02376c15501591b6e0b486db0dd90956213862d0c62084412a4b6d806200ac5b687ec977700f41d5482390460024006800b0e8d2ee621c845e976f002c38d4bb580161e0a5d9c3ad10592ec605a8278880f101c2314b9f973e2ebe33488aa975b229c2f888a294db29b433b4bab86b20ea25d4c35914992e9e3348928974b149c2a74ba3830a08125cfcb9f16bd2e861568874973f19a44a0889110ae1f445b28b9d854e23625cbc497172d0d561aa844e97371cfc5714b6b89062daa5ccc5f111a12e5e2c9865a972b1ed4578879c97271efc2ea87c69723125c5b54b8f8a6a) (ReplayFast.packedGroup 6 0x152380c34d07462b5c039805700ea016430789530b7a16fc1b683e50876264c0c5870104e6081241bca1512d10d361a6808510862b5c64c854c869b0d34052c0a510a520ae13f8652869b2b84415883707460214421865515b215fc2bc884f19361524425834d10ae2b245188498869b02144218ad700e6015c03a80590c1e16fc2de863302fe0814135834d1471326e042884315ae326a64ccc9910952b66042884315ae2b6464dc84b0aa6326604285d510852b6664c8655074616a40428843035a2b6264cc085108616445e7482b88c201523c4c7891055325e04288430b2a024c04781ad03dd32560d68282992709cc3294187839e061c3294c918af61982647c69f16dd32360bf81b2941328241e44c8b815e0a2a4ebc44113ad322624680cb1651321e30186a1190b0c2c3454c838d320c52640c6930cb505e60bc853c98ff172c36a4c7d868e0e7263dc4450ca5021629c808498f3027c3294c358c4a16fa126c24d186931de2bd865c930b26143874c75862e06141694409888e194a203c409080d0d361a683e508921c024c0c35913012b5e56b808498e70d2c1ce4c7186960e824c0c657130214fa637c1bb0d7131b609182d0885307540f340538256014c2144c6b8a0a11ca634c34506e12fbe21383590c5a2fbc29d4c67868a0dba567cacf039d2f3e151881e95932f3c06b8ac88a3712e428d4bcf80e601c403a86570ee2290c5e789b516c212dc41f4a318a3612d4518883e98cb0434087809b01d9318e3338b6097ef0f3c5fb83d098c30e841a583470b790bc617889648def0b8c37b4c5f827a1ddc62ec01101a1316e10185c298ab0a1c141813b18a93166135828305c30b7c170806698af09b429582870506153c2a8813b07fe3156113806698a7080416582470b7d3146200813f00cd313e1358bfc989b04bc0934c4b898a1b845028c4985ca19da623c1cb0ae13116187868c98871a64620c61b061a1a2a61fc6ad04c6192a516ca2d08a1206e40d800b001a002439d4c3d884a25a261dc8770536225261cc3bd0eed30d612886e2937f0cf42314003800626fa5fcc00317f12f7e0018bde8bd3000c2f445d78006175a4b1c00312c52d9e0018b669497000c5254a6d800629b25b2c00316c929a60018a689717000c5c54a7b800629ea2e8c0030ba104ce001813280f3000c03c497f800625fa554c003155101de0018076806b000c01a407b800601ea01bc003006d29e60018a788073000c01c47ef80061fba599c0031665024600180908cf7000c33d477f80061dfa2f0c0030bc11b8600186e08c6b000c31a4a8180062a02502c00314092a0e0018a8294df000c537479b80061e6a394c0030e51271600189c4932b000c4ca498980062622033c00300cd25960018964931b000c4c640a78ca2029c2594c31827e04d41674c0f981e11425b1c3f707cd288e503853a938f000c4e387010cde19d42648c30938f000c32880350072288c00a84c10f0a2d8c3c186570ef61d1461a879908f2271c2668ae30ebd30d60018b630f06288c00a84c10f0a195c3bd87450ee2290c03d84c7086a12e43828035007200cc2678ae30a1e1d7c0af845b186a2aec39d4c35891a041a5b1cc3516c61e6261ac0030ca230d25b1c003099201dc2608701098e2d8c0b9879100f6288c21a84b9006a00e40198c390ebe116c24583cf0b3e1c6c08382b30e752d8e00186a916c530e600184b90e0a13043c284cf14460054327803700721c042138ae30e821d0c5228b2f15261ce42b985770b1217bc318871b04a61dbc3c886a916cd1f0e10c87c2986f087c1334c3588fa29e2511c4b90e0a30d4001807b098e12e41f287010efe193c10c8a22986b2ac4333878088b704f4265845d08b60f22613c2170409138661386990f02138461386990f021aa43c18a3700061c043338705132a06a4619c2a30e3530c64b1876e984f0bb46138676985f04e40b84c27984e1dba616c52d0c1e15da615c2f5185304f41424c2780061c044b282f50bba265409e8705050a09ac612c66b0e0d2f460018bd089c319a4383430189c20c0433f496989ae14321abc35b06ae25a25e8c6af17a1278e05c89e295331a5434549e386b2278c54c4c2386fa30862678462983313d42394c17873a11e24c3c98707912f3e26f8466977312245cac69d0cbd2a5e34a868c9453133c2334a018d3e19723e8c6a90cb91f3e20e85bc8f77185427b86908f6708e413347af8d2218dc34647ab8ea618c23a5c6990e951e9e4ee844e8f470b8c1444003800628a23cec25317811d1e05a80988bb311fc5dc4083979e00f202dc247062d0096100831105a500860a580ec800f1624330400380060a4c3d5400593ba2a52001c007000a000c04187d1004212dc6104023952a137c560402180b6000c002800700461f3c3548025146e1d1c04187d10bb2008454b45d98f761aa40028003000e009451b87470bb20a5c5ca45d985ba1aa40028003000e009451b87470f461e7424784970f6617643d747a3800e001400187a709ae2662013c6b31401008e02d80270046009414c87a305ae0a225c9c1cf0aed142628484688f4f308c3c945d98cee197426b8c1917250086011802100062bc4087810b02d603b202dc05b010730942ec80050006001c34c868b06160c3418787a7010613dc60b4c258bb2)))) (q (q (q (ReplayFast.packedGroup 6 0xb440a9812685b70b6c16c806685cf0b9c1728066995f199c4874cad950232ae172877e98971aac6254c5b85ae313a178c2c718b5015602a82f098a301546284c5580aa315262cc05518b1312e02a8c4a98af015462b49e780aa279a5e8c05517a1000e02a800297f301545fc45e980aa17a22ebc0550bad258e02a896296cf01545b34a4b80aa292a536c05514d92d9602a8b6494d301545344a7b80aa29ea2e8c0550ba104ce02a813280170154005400980aa0022006c055001919ee02a867a8bc301542f046e180aa1b82540c0551501281602a8a04950701545414a6f80aa29ba3cdc0550f351ca602a8728938b01544e249af80aa26ba020c0550081010e02a80428ed701543b5406780aa019a4b2c05512c9263602a898c92fb0b44165815312f932a602a80730012003400580390ae9329e2e785c0994b194421e843f050e067c01a4ca380aa2fe433b8ca1844a0a225dac055001a2ed2391c05509ee13e4391477f80aa1dfa170c05505c1327e1138225051532760638802993701542c383cb078e125c0204c9980aa25942df4c9788e211e424280e8932b01544ca4c7d80aa0b944ca4bb780aa00345db4be5882e2f1622084b313ae2b0e09a8a8494bf056c52f480b8c9e15cc4058ac1848a073a3d9cbc508d118d6008800f06e201940db444b8cfe2b0c2ad4113822609ac5f2418b9236199c4a3411380aa062c5fd8b4f1186044c2ea88b912ca132409e86750802171c31a80130a6a09b42818289089606440bf819f142a21e41f285c50a7a17bc307874911762704572463580aa062c0898965098a2fec5a788c30c6a185c03e80810d1214042ee84c91162175445c813d0cea171c4d187b3115d18d602a818b022625945fd8b4f118604f433a86350d161a240ad8209082a29fc142463580aa062c0898965099222c426288b717f62d3c46185d5117222d409c813d0bba19d42e385ef0c2a183c10489a3115e18d445987b391720a2c4018191157229744604635917605043d28825099e1ecc0ab86348f6722ec0a087a5104a1a340ac86358c6a21745a288028c6b2c441bf838115761cbc39989dd12ea11442ad80b10ba5044e02a818b17f619dc1798bf905c61dfc1fa8b4f1162230c31a87b3173e14cc346868b0e0e133420e86170012044c27e80af017e22cc2288ac110b92e7e2e185bd048208123d9c0550c6a062c33b82e317f62d3c4618bf907ea0bcc3bf85350b8616f4120861504121a3428184fd089518d602a818b0cee0b8c5fd8b4f11860bcc3bf88b117f20fd417688ad050217bc12386150c1e1a1c45d820902ae054c3d9800f0a6a09b428185c308961c0431a8451015e0a1a554c251173d18d639089dd13821dcc2ac865706ea230423b84870c691ece62d85c30c9a193c2998707015a02fc3c4c29d10b9082602a800b00120034383418b97f619ac10482ed1196062c14f891a850316f463e85c0831701545fd82b916be19ac10482f3027e19d417688cb17f20fd437089110efe2aa4613818b0d1a1f1c34584cd083a245430b8b6109fa240456f829b11be0a744418b4d10cd062e46582b90f660a042e185bd0482062c3c48c5b0e02003c14d888303ce0a1c32f81030c690a0602a82b90c9a193c29a85330a5a1c1462d85c1048e1854004815702a60754056829b050202fc441865d03ce167c0214aa980aa180c55485c10d1631f629a8c5b847e0812104c0550cd62fec4b184c911e219dc09e89d3122617742e38c5b12360a2c401865d0322167c10480aa98b729740c8828a984f22fc335891897f7015425e84bf17f2258a5f2c05505c630a44b14be380aa1aa45b246ed8eb61b7c26b8a928227193c32681590dd902ce209834707c9026636b86bd0166044c04c49cb8b16272a5efc61b0d212a160a88a84979f046c1684ba3807e12725c5c60b0d112e06187830d10452cce073807685230c0c1484b2d855e224a58ac1c903d503c61ac80f095cf185c4524ae187ea0f9a56cc4cf0a192b5e0ab8314959312cc09a8124950b028c0924a6186b22cb2518c05500122f7a205c40b07e210d20bac17302ea04dc01f810a942b13ec509c6150d1126a630b868a93270df41ac8427178a2a4a42bc2470c41214e1d0884f879a0f3c1fc8370909708e40f64847807e07ba30fc24500e70154039461d8c2e24d21abc61d0102187a0a1cb690285007600e8356908700c45fd45cd8b9a284a36dc0890db520fe3e08b8090671074542482f8c9a2cca40fc53115cd1f0e29a8c5a8f1308f45d14717882631f20c5c18b0f851c060bf8c268a37028c5f243a58a5a2f8a1a6c055001600240068738868701540058009001a1e42052ca6101270154004800d00161fba03ac055135101ce0058b8a80ab015405240718d5227c202ac07500e601c402a808f8532208a042c4d508c501561a18853179e015441780851086024c04781ad0b2e07ba1a1c789192e0a6c40f42c9815e0a1202ac055069a0d4c0428843162a214c28d8a4d1065029e190851280ab146c02a405986fa1c5c1d2405784e2194a02ac84b00e201cc03a8ae1107e0d341a9884f084e015442b8833193201641d1836d06821c045b0834300262b5c02b85c3040a194c16480a68e03134c5bc850c80ab02944278ae1107e32644258701108e109c1a683530cae1de452883a506fa) (ReplayFast.packedGroup 6 0x185c5a14daf80fa18926d6c61703ea16fa6d5c11f00ed369e0d482829b3f09b46894627882e189a6cbc2fd1159356e33488c083ff14d40ff85be8fd714d40fc85c28d0722bc4598a931175008608787eb0042042a21dc00902490b1e21d86831b2e111c1a08345058e357c6cf854b1ab626546d38da9929e0c5a6d3c2e51ac9367e25c843b1b2e0b1c2238d5f068a0d0434183fd06e6167c2238d5b132a253c17283171aca06d43294d5b888e367c6ad4d9787fa1a0c6d085430a96365a6d2c00b0edd368e13982710edd36861fe84b906e106d613581b49acb08fc11c8228952323e4548886e8d0710ec34182c7097235ea163c3450682111c2e18d3112a60b1c259815b1ac9367e18884f70019367614c88a09b3307ec2e14d5b9ab612ca6b7c41f00191a0e25c86829abf056c6b741b584e206d255fc4f3157d28e61358d5e8d0710ec3ba87770a860ebc1dd857d0b1e1a0c25b8a389b2734c40fd85bf0b860f843124a398eea0d4c51c8651089212b425584a51b2634c43e185bd00f618926c9c357083e26541728a6d05a21adc11f81f7061211645da4a399af234c461c8a3907c2170c16384b2947334c43128a390b7d35c60ab8a309a7726541728a6c8d071dd43bb858f0b2e152c21d8d7b06220c2c134899518fa07ec1144459949a1e4a15ec2c3057a08a221dc3fd1a76150c2a58d711a621a0c6cc84591b2616542c98bc9008a10ec22e831902ae05346c78107055e366e449829710b936660098d631066056c0064d938d0635c469d85431a62364c21d84ab0eee16f42be858f1ada189261cc4a70b7a1074312445988b230e26c9c6831ae234ec2a18d310972150c1a987770b2e0c646c78d868d0735c469d85430a960ff46c98d630d06365e25c8bc89b2b0a5443c4d93894e1a1c2de4d918f2629343c14d7585060a2c13780d08d0735c46b184b90d05358e2238d628d0735c469d85430a960ff43bb8c39077e165c3418d311aee0c5456b814d021a35d2341cd910ca212ac6c485bd0b86019c341821913a53646329850304de30ce61987829b1f194c281826f00ed358e00883e31ac529be3548a6e9ae335c469c4d7d82b613c403a800d048e15da6b8cd3b1afa004c0088d71094a150c3428653000609d26c6c4f10015362e136826f14f135c66be8011088e35c26c4c13d027e0a226b6c07f1ad935f625c8d3b0a96150c6be4d879aa636161578d83949a22c26c0c8b11aff19a447f4d7d87fa2f246bdc3531af324fc52688f89aef1a645374d65883a003269dcd3b1aca129c6ae815b09720ff43ba8c69002620cc0064d65897235926bacb530ffe235a6b9c2e9050934ee25c8d3a9a7b00340058d3c9ae30d046b14d6f80fe054c31384b29a770ff43b1877518d200442238d611a7612ca6b6c081063135ae3548af09a7735ac69c426184c234ea6b5c4470026004434286771ad32fe459b4d6791ea293449849a58ea2269436487790cae113c47e4d658eea111c3b180111ac712cc6b0c13502a6049251cc2c31471357e17082889abb091c5a182809ab70b143294d59926a17c449e46cd84de1b326abc47908e2121c28d4d558c46024a1f9c3f306820db26a9c8c11aa319a44a34d4f91662aec42e4d4d855e230a6a5c08106293526313834100f5351e14c88aa9a8b22e433489329a870cfc1cd4b938b122e4a6a0c94b0526235a69fc447089201ea69ec0090edd34ee35686469a7334bc4a04d2d813a34b269bc447089201e269ac3bb07f20dca699c3110626002a698c247047e16fa697c669117934b609881249a57042c086813701a534a615488a89a4f234445182a910d9349646a88a7055221c2691c2af117934861de83af08e1347e29f8d1d914a065c4454d1b9242135c4834d19928a242c26b89249a2f0df44734d1584ba08a2689c5310ca50ee61dc83f906d92f3e1708bce9a23090c18b415182a2028c0764d0f821e1d640224d0d835a0a2a3cdc4c50f35342e326852508ea11cc20c8c7299d7002c6754d0984c616140f64d0785e6179c33b47a384d61e8a1f8c35f07960fc41a8464180ce0ba43204b15833e2c52682c3fd05d1340e292856f0aee15fc0e74d01888a039c23c4cff8a5a183c50b4cfd8a4a15fc0d0846a99f733dc06583fd0efe2fe467cc1a90515020e0b28167010533de06585d899eb14942bf857099e71d8c1e54a998c1a2a62067c45f0fee033a678c25b03cd33be1cb803899db00343b74a5994b21142675c009001a1e02674c44508861e02377c6ef0db1339e1f18b9e99cb183c3b74ce3801200e2670c00d0012002c3cc4cdf827a034266ec1ed03d608741334cdb8a6214bc01a45218216041409781730a421a2266cc26f04da1e0211ac6a9066210041108067026a30c4166823504e209942e7820699af0cc4199825d0272019a102c5c10b7a06341024cd5861e1a2a284c5090cad190606382848c73190431c822885d30bac174806699a7197432f84970b49334623e8b068deb0b9437a4cc3854a0a7c42f4a819502330c667c677098e2fe25bcc35916f22b62666c225199710042f64cc98b0e1f42663c6a916cd33160cf8282998717945fc4b778ae22ddc2b94cc18c2e242265fc041079107fe0ff800a997b19a44594cbb8ca2068c65cc2f3051132de2bb85710afa0e6a65ac61b0d1532ce334890e9963)) (q (ReplayFast.packedGroup 6 0xff41b88447094a12cc4ca84bf002600441b983bf18d20d4c0da8459024a01f412c85a31af225bc10a821708510bee154887284b30dcc1b8835312a61a542ce800304b106d625c81f10ec60ff41b88447094a12cc25f801118d20d4c0da812500fe0bec6ee8d7885f712e40f8876307fa0dc422384a50966004425f81b5024a01f44ca8c6905f625bc10c896c85f70dcc2ce837100260d4c10589a51b0a000c5fc8639032214fc6b341b5897207c43b183fd06e2111c25284b3132a34d46348bd5058e0b946cc8121036a168c1ab841f001a095c0ee41b5897207c43b183fd06e2111c25284b30242265417283731a6a2f54163859d036a19da15dc295111d06d631b8d6f036909664d28d1f1acd07c625282c703e225dc2a541f184b21dd41b1833f0682111c19d8011097212941638353097e12dc2598111024a01fc03e854b178a35dc2e686910bde1884704896f03e20aec3e68851127223ac486892714660df42138adf0f6613544ac42bb9b06373c32b87730ef61b9c3a282fb05762cc4526831f11e637cc28a45cd86a6254c6bc454b84b21dd400884bf0682111c25284b3024a01fc2a1863f097209643ba854b00260d044ca8011097e111c25284b3024a01f46f085cd12de086433b4de18a96150c1058de09b0b361449f4de187fa2cdc6b48639000518fe6ee8d388b7301140824259894a0b1c12c897704b218fc2a58543058e26546bb82e51bde165c6f085b91b31378616389951c1a12946bd84af1bc1383632884ad17e9378612c8def06c618fc25282c70966048c6f082710d2201ec705c0790c4138264a18a4d11f52cc632b8a4d0ef22cc46f9c8f3084e236a6f7c543097212941fe835307e60db422384b3026a019c22ccd991af1096631f854b0a8612e425283fd04b2164c5e483f3088e0cfc259813500ce366425b8d571bdd0eee6ac8940875f09ac14142598c7e152c2a184b9094a0ff41638995097e12dc1728a6d0d6e096470483af07760d8c16083571be60d8c1a989f708b138261f9836d012a3664223833f06ae12cc20f8121001937ce20f84ab095e35ea22cc4590242380403b4459976a002c22c463f8a9612e425283fd0b1e0fcc1b68447067e12cc09a812100ce0b94536863f0c6e35bc31c4a39947209ac10b8df292a7180c4a942c19b3207ec25783e11c022fd416082ce9adf07cc6b74df9807200d423b4d7b896638045fa82731a9130e62bd858706e51f3e2c6859906e5189e10c85c2894b1f3c25484a7094a0ff41638e090c4e13cc27884f5097235ec1de83af0b26161c23a8c69187228c26bdc4b90c4e13d427884f30f9e382425484a707fa0b1c1b9836d0a8615ec0068c399bba37e44ca480f85b60b3a313ce090f9e13341fe82c706a630e44078995097229a434980030cee1a2c17282190bde189c4b78d7b1c160dcc2cf8d1c9c17164c2ca8e0d1c1624f2706c90b1206237444088c915c6109c1298b310e85382e473892315be24d261cce090f9e12a41fe82c706a6265425b84b91c1629ac00983451c1a0dcc2cf85871872383c1058a6904d238466918bf90452064449680ab11f129a63548a689c1f26cc68ec92d11f234740554e0d9c121f3c2bd8593096e2654705834514d630e46f74e0b89520b1c6ed8e0117ea09cc4bf4e098f9e0ff42c6859909720dca701c87d053623126fcc9a71a713646120823d0aed35ee27b84f9196a00324d3c2e5134d1f3e25c8d7b1b220d1400984a707fa0b1c4b787cf1b7237e400684f9029e12e47018b9f043208544b68ddd1c0e0dcc2c583531b0e38140014e0793a6381619786b692db25b433b4e0383f626526c8c4a9094a0b1c1a98ddb1b42265425c8de11c0209cc6c84e0184e207dc1694dff972616926fec4f109ea00326fdc41d0c4537e627284e90019345e68b8b109bef24b4473888b114a23e44f1886e84b30b6c12c80669beb229446982a910dd06d60da86389be70b8416541b5836a0b2a12cc1f304b107760f981dd045137c614f82a310f52bde4a08b7b127a234c6ac863115ee2baa6f7c9351282239c48489231ab230d63768a3c92e309c44b842c184e60b0403c8c349bcb09c46f24ded82420b4a6f5c419083a15da6f4c2711bcd372e6e5893e83bb07741244de780f201ec03b8d549bcb080c1694de385fa234a6f0c5430ca5377e0c285769bbb16f46dc86249bb71dd46d04a6b810229aa3bac4b90ee937664488dd7853623626eacae510ed374e4698d818536222a3bacd810b261dda313cd810d2612e433b83fd0eea26541118543179116e625386910c4e185c2dc82690451203e34e880e9b03374c6a984b906a636026e9cda109721ddc2cb854b06a635dc6e9888f0536235a6e9cd77132a12e46e7865716a60bcc14580af0ee6277422a8dd1853621fa6e7ca4d118d36065268d809b9b10641ce4dcb853222926e4c9d50ed927ae22089ea968319a4458412f825e2d026e3c1f504b3096411447cf87c21f3a6e2c8b709ae22ca6e1c8ab055623625cccb9911a908261048dc18cd233aa108c631042218b2519c8eb124e24e44868943084e0df4519855e9b7f25d45554b6991ee23bc54988da8ddf2da441e419b8dde066a3f7c093103e1fba6decabb10e936ee04d80349b7316f412085c29b6f19a445c4db59b6217c46d9c669117d36c633488ba9687) (ReplayFast.packedGroup 6 0x12f44ca825d0cae1de44ba855b0ab206e41ba81e707921e54205843508221702029c4b7124a1f2442683a306b6123424288fb1a32014a1adc5fd0bf617bc25b8925007e203442683a30972265447d85dd171e195c00187730ee21dec4ee8a430e8a0d6c06b89b51216110420280e300290d6e085810d015e057c22a850f0a2a0d6c26e871c9b8f371c49f8d051b8e373e45282ab11a5371e6e38dcf18fa356a6f0c4bf12c9376e111821f03cd28262f881b51411371e0e882b50b42168c4ca8dc71b9e0b9410f803f03ce36cc6d881b913b228726e7c2b5096e1adc25f89629b9317743a682571932170c20b86249b8f0ad425b86b7132a12fc11189629a0b074415a85a10b4634146c5cd85007e361e1768995035209741d5828304da0754121823d066219bc1144d1d83a20ad42d185a11a3a361617684b9132a12fc6bac1a91ae9347601f8bfb05da265433781a904ba3472682c4b7056a1adc5fd81d10b4612f44ca81a918b234e2678c48519ee33c41b08d8a99e333dc6828bfc838f071c6784d838f2a079a569cad31b1535be334885c856b271415a4d67854a21d25e7c1b3030605fc5e742b5856a074425c894711fe23644998d67175223b26b3c59d05362242649c27105a12e360ad8b8c97d308fc1664ad583e60b2a373c00d17d10eae0d481e6856b0eac15a893e8b9b2b5464942b583a20ad42ce83ab0972195c496877313ba239c4d088f887570eac2e68d671ab5173615a85cd07570ad40e883ab0dce36dc6b3c5cf1a6b265425384a913491b9e2ce85cf132a12e425384a90cae1dcc4ee86e7134b0b940fd8d990c9e0b421d5c2b503a2269425c859d075517364ca8d5b04be173c2e682e5075d26964d28db6951b237426b88e08757195c3b989dd07561b9e3348a8c8757173c2e6899505ca097c0fd819d0dce254c3c94087811a021c41a837d0755347e0e2855a875f07ec4a9819d0f050b7e16f81a9075d150e29a85431a3e002a645c1911915339e009853319cd347e30381fe9a3b06746e38428833b06740fc8228991b05bc19c4bcf979e0f6c2e145cd8a660f8c2a185cd04152f3e1358bcf00cd2f6e32684ab1b311b9e1148953032206744c0875e8c6f06a411442b5856a2f6c15a893f056a356c15a84bd0c6e0aee15d88a88c6f2fe433b89950c6e07ec5c7896f0dcd31b627a8201001104ce29a82710265304e2fd8c128dcf254c3c144058a660f8c37343ed8cd222da029c6570ef61d143bc89750ee62774526850d07da10140294c69855e22e25dbc009176d10162fd84050ab1014e4ca84510a1e14341068052982f25bc3c942b5856a0a8c60b8c538cd221e260bc5cf132a07ec172896f12a61c6c29a82710a86314c1688121176d2fae3348bea8fbf14cc3ef4bbb837a17f42ad4b3183f6019a4e4c031005e15724d2c5cf132a07ec172896f12a61cd429a827112e2150c2e682d102a6002a0dac353139206d24afc21719190ad644589c5056a234a0b2c1650a2907464d284a51662149c2ea81d10aa60c7c4af8d4c966325044d2c9a51ab6129459885d50a4e154c4af84a5166217542938553134a0c7c2ea85270c6616fc2f786570ef20abc4ba88bb15ca21e25dacb2f127a248c5bd862c971719a44494b31934a34ba519c2a510b526960e884bf0bd125de063828a92db11e41d984728da71b4c5dd45918532225a252c54703690f7627b8b8a843b0b141ee84b283a3000c0e885270aa60c7c69d821d0f9e0b064ca85271b260b0210ec5270b2218dc31985be83a3250449f81d10a5614a410e8d5912da12dc4ca84b905ca29b435b81df0cae1de43b8897513b6129417c867f10921f1449a89230ede136c26e8a4d0ab2156c04b833d0ba5129632782cd024612924b6c1d10a8a087425b899505ca29b435b8a3716a10746001855303a2257e0d589948c7f09cc224865283a3000c2a9821d0b5207440d2899483a3154c18f863306ae06c41118a6d12a612dc35b876f0c6606c41118953088e18fc0e88309060e003210ec21d127d254e1398c6c863f06bc4ca421d938a0efa0e8c1b1043a18cc18f812103a11f3e22387bf87c60d442de841b1bb91dd612286248dcf0e241a841d183a20924006463f92be01ea18fc633063e06c231cc0091769173630387be8b071c5c23c454b801a28c460b454387c218142de453f87ba0032252c5290a561dba163c2c708f111664fc82d1047e081a1dfc29f11a50c7e11182ce858f14a4295803480070ff40da8003097230e2134cdc9007509662c485870af6188c6ff4003836a1294163835300062ce425c8d788417111c00681210965000e0da84b907fa09641b9858b0b0612dc1058ddb097e111c2528341096600440928149132a0b1c1a98d791b0e25bc0018bf9042a381212cc4b9096e06d41058ddb067e12fc22384a5068212cc0088125029201f403f8013132a0ff416383530af215fc6c38bf91a06188c4b782151c0d082e25c899507fa0d4c105876318d21162105c995097206d41a985430afa0fcc22c41f191da24a45e08944836b129416381b512ee06d453484a509720ff40f8837306e2111c2cf87cf0ec612cc25f899500260044634835304b2049403f807d1bba09a41058e1084b312e41fe81f106e60dc422381b50b3e1d8c4ca8c6906a63664329826b1a3906d625c81f10ec6))) (q (q (ReplayFast.packedGroup 6 0x1460d89ff84320efa2d8c9950d122b34542866f0b61191e4b68647090a27fc0744a85885a2b3210cc25f0432168c0028d770a4e17542528553063e2d4a10cc219094a0aae542899484330014609800517ca185c30a8c170892111c328864d132a12ac2ee85c30fd61c0410c80770f220a0c155882298930dfc6244c1797ca12e44ca85dd12960bcc32b877313ba001430b850303aa06a412f85a119860a0c145803f04de02bc0f384510e9a305a630cd8f0b6a2aca624c9d112b130ce14f88ac97cb00145f28c138d322d925f2cbe5182319344ca84ab0fa92f96002825f0b42252c202c40517f600144ca866f0ce606a40018b8f17ca01fc630879900ee3016137828297cb06a434885b19aca0c52202cbfb1a4210144b68acd0a062b5c01a826f01462c3425985b1132a19cc0d48d6497b7106c20b835100f52f6603f807d0c412afe03f8d4a956712cc3f58daa9563106c5f24a91814628244ff449d893a32fa542c1ab171128861c68abe8a8b193c2a2828292b7149c4ad47df87c21f5204cc09912a91a860a681570219026604c85cb14ba083c317468f833e0a2a323c96d157e2a141c48ab28b1f0974197443b80fe352c348425f800a097c347864704be163c002843b09ee139c391860d0bbe1a545588995097a087c350464784be0014323868f8d2a34ea323c25f0b1e001421d84f709f213cc27385df0d2a2ac44ca84bd043e10cc32b86470ef225d43ef443b84be163c25280050bbe12dc34a85bb1aee2ac43478995097a12fc10f82230866154c323864d0a5218343d7843b07ce3042504c3f50965261e2938d3112b716fc3808552908b26542f38c4884bf097c002895b108a2a64391495b84be00144ad87230d0e24fc4b3c23f094e329a4adc005108b24fc2ddc6950b75097e4e2825e810f2114043882c91eb002c00687348e7313cc4ad87388b4f23d4471425f8b4e097c4ca8d071b9d256e22087c112da0f743d7860d1ae123d64958a9312091f7e2f7860d069a002c004800d19c228f43af47c991ee23bc51e88da8d1f01fc040860b062a1a3a1a7c01100260d3c59b443b887600345594739888213cc3e083dd0f5e18342a5842d89e6055c0a984b312da160a12fc5cf04bd04ce188813300f1097e216859d000a180c2d384b707ba265425e825f0d4310cc32345bb8c061a222d3c6950009150e32681230b76254a216c0050b4e1ce43ef86030d421efc2a1842d19ce0f74345830d0f9110b630186a10f7e150c5ec842d0d160c3400687c88fbf321c00247398e722d4a3e4c00918651f0627986888f7f0c3c27c868e8f33111c3ef4739800a1a545fd4685862634cc00682f180121e4a15ac0e30069050e34282f1096500160028941028600146a3894683a307ec38e896f0f01050e68e8005096e0ad4095c9470d6e25045fd8dc2803b02d400e400583a20014496800503a20ad42d18931096e04ac32b877313ba050c43588a109722a5447a414397f6361435b412b800a074415a85a30b4224c425b891f125e050c18d80ef0f7a12e425e899511ea1ca410685dd04ba067432b80030ee61dc43bd89dd14861d1409589050882101439a871d1b6d050e35b86691172014e6f0822c800b001449f8de1000a000c15a81d10b46050c25b82b5000a1adc1168d5a800b34140298005097226542ee8738800b00140298d0509721ce654888a4800b014c68281d1056a168c25c84bd132a195c3b989dd000a1ca43cc87390cd2224c54a885c8e7307ec4b78738800b12dc32b877309721adc1168d6f1716001415488c68e77102c21a84110b791ce612e819d03be1c74602873a8e3b07ec4a9422d897a0b9c33b405380a608b449f46f3932a19bc12e83308bf708f40c281d4845b014c6e38de104590ebe4ac8a1c845b074415a85a30006050e33488c105ba265412e8bdb075e14cc3df405383a20ad42d185a11b8e014c49a84b7124224dc18d80ef0286121432b89070ee61dc43bd89dd14861d141164143896e248401f81431a36241c32b87730ee21dec5038a430e8a06d423380d708c604341ba815f130d08b63e084b9132a23dc106812a82873784220803f0006101425c84bd132a23dc394825d0cae06743b9873913ba038c4ad810a80a7050c02985f103a20ad42d185a11b8e12dc11686570ee61de43b88a07165e25d45218a2113e6287450f8923121226d4609835b86fe2562116c4b7007e121449185f10636075c25e8995041a195c3b987790ef6281c59789750e8a27cc4e48a1d1412108421a86310a1a100c11686f28287014c0e882b50b4616846e384b7007e34142fd848d090a0d6c32b87710ef225d450e81b90ee6281c510877b0e8a290c18d80ef132a08342ee825d033a079c3ca896f02861c743ccc1df16811c764ee812b0e39050e3cc8953197904ae26b89b508a2143c09581428e3b1e144a983ec8bf7014c0e882b50b4616846e384b7007e341425e89950bba097432b87730ef2281c4ba8a1d141206e4205843503ce10443ca85c080a7074415a85a30b42371c682805312790d6e25e872880a71f2442684b700a60d6c24286571a32242c3bc87711336259c1bf838112ea25642ad435b80a612dc492803f06b6176c4b2816d021e043409880d70cae1dcc3bc8771140e25d452181b50ab226d41ba890b079227d421a435b8006) (ReplayFast.packedGroup 6 0x347646388990552218a2a5c4bd0bbe292a1eec6890d1a0f74306854a9a0b315c0d681ef03d6096c0ea4c57834e315a634c54d0a9e0fcc0d581a1173d306e1f98ad79b721c042e14a8b8302153a4b6c0d9037e1b1a2c1c29710bd152e22084830a96054c0ab85830965256e11180668a8b027409880d0860b236443a82a91155086625c81b984320c142c681b90d2629b46bb84a5132a088c5c4895a885b23241548864860b12dc4b68219037225cc2f785450b3e166c2168a8b15ae0c145b1c29311a10c161828b6316cb0a4c4674b63965a31a414988c518c22322596c293118d0c1648588e911f60c144974ad79146229c44c88a11136225c630889e951708642a281b90b3e1a4c5348b650b8e24b454588f88a8b25b410c85450b4a2b5c5968c3b092e1ffc43d82ad10bd2cb610c8b2703712ace559864d0b852b5e2a285a503720864349868d14d212fc18789950cea0884563c65f0672125c0b8454592da08640dc89730d261a341238599031e16ec4e28045097a12fc18a8ad7029a054c2a28a8581a6197c082849a8a8b00442248545096525b60dc82190d262c745fd896d0206256a4b6c21903721a4c58e8bfb17ca256a3e7c4bd132a2fe41128676837312dc10c81b90b2a164c25287ab0f06196453687bf132a088c5c48d228f5729bc2c685950b261f3c3ea8c1b1a9a17c415787aa8f9f16342528d390baa1f3a3dfca6d097a2fe20dcc4b7158e08643df896d0b3e166c3c189950cb2121c0218b2d1a4a32f46938a85168206e41f64b2d932a12f4534872904ba089437981e7067235b40a6807492db1efc2208219158e2cb44b68483055611c41a3841316c632fe1578b5296c729a43548b6516c52cb610c87bf158e1e0c2438b2c990f22ac476889113c621d23dfc2190f7e167c2cd8ac3110b321c3ea47bf958e08643df8599183634e45f188848f7f1efc5614cbd919e2284154886a950b22ac47688ff11b224a443a87c986b2109c05c8167142106e602181b9112e218415488c4837317c41ac8bef0b8e19dc6ed81b9143a1d544ee8455171602e46b740598be21f246348a8506b2109c02c8cbc994f1aa45b28d3898d3238418289028f93236c47788f30dda1f2260dc2af11752cb663482af165a22c443c88af13c621723dfc4b7158e1efc6344c17915623b43fd889081570d6405547bf9a9a0abc45988b1115e1efc45b4ac7843212dc60b8ac70b3e306c5618c35994e30d2563cac7158532e6334893a982f305c10c4c35986a24b2081ca690d5236146c389950cbe040c64f4ca7982e2fec3538c879a8a30d661a890f11da23fc4948c6186fa1cc62138730986b17c433488b3115e30d445b4c17963a305c45f4c1b8432167c3c184bd097e26542438bf91ae9305e58e8b36981f17c446288c9186a2332563c219163a16945638be5096e2214220896d09060aac238834708260f9e25e83e697cb2c7453486a9097e0bb44ca8cd3100f089464f880705052b1e10c8b1d158e2fec5f186a7110b22145a9c879053622b2442c3030897221414d88cc86070c0c14d866911210c0e46c88c910f62e6418184d7037e112a59bc66912892c763528ae59a0e2652403c09f01a110b6220842d04311f566d98944824b090c0ea40a989661f54054812500fe36ba0c4c26d100e194c0c48dda92b71a343448abf10ad1eae45988b710f222bc456837d037e109c12987ab0abd1f3e29385530f9e06bc0d38b9f07c2256c69b8b1d00f1256e312895a885b1e0c32c868d09561a242168a15048e152a569c35911d92b1e2d284410432120c238838915a625b42818dbb0fcd0c161ac830514791d4e3a98ae491eb002447a4ac39b6224ea010c0cb091e0082542c669115d27fe44088c9054e226a446c17d006d1e0e220878308e51efe26b897a8f0711c438b82aa8c8f374446345a1861e34f2255c68909561a3212fcbd90f7d086610c825f127d12ae558885685572b0c2594229835608a212fc25f094a08640028d7711ae0aac1e2c29b111d097e10c893f04be304c002425f843224fc10c825f088e11243c183b7932a12ac2ee87ea84bf08641e2825f0b42168c3238bfb0cde001400186150c2e140c31c8995035231840ea879912de0edc3a681e68c8f086420243c584320f1449f401d88a202ec00e43c5800a304c608821904be0f14202cd4111510f1600285a1080a168a10cc25f043227fc25283c50c9a2d4c56389950b6317ac0d285528b53265433781af0aa50f1612f85a9043227fc25283c517b2265425e85eb16a206bc17985530c9e14a414485451a5a12ca2d4c00504be08644ff84a5078a2f646bb8995097a17ac0d585530c9e14a42a284b31a5a32e46e74545882e0f9a290c8d50536223224ec92302ce21ba1e2c9ff094a26542f583c505e606bc2a28552878b001412f8219096e27fc2d88647097212fc25e8d770b5212940028691157e10d41e28d6109660f9c0098529166d0f16002869100222a441f383a1096612743b481530a4205cc1e281088c8f26542f58d77094a06ac2a986890ce615146e745b1800a2a145668d77097a12fc2d885a9157e191a2d8c6890ce626546bb81ab0b612b1e22484471a7e382a4ffc25f0b42168c10c800513fe1a6425c89951af20bbc6c58ac70cae1dcc4ee8a07114a007c4968849101223e4607853c96a7)) (q (ReplayFast.packedGroup 6 0x23f449c81b911ae0a744398943132623ac40888510f9a1a5401f80af08a21c844ee89c114861cfc233846313a22f34164850d01ba0dd41bf8421084a07041e585cb06a61aea34acbfb132a190e3398cf8885b1a54572414f8a4e2efa081c21f029e10b4537810317c910b64498baf00b213dc27c869f1702208c573868a86b70a74437414f843e053c45d8cb911461a4c5fd8934829f087c0a78893116622dc45688250f4a01642668b1d117e10b446185f105fa19fc3c58a45150e26d4231838106b510b63498bfb11790c0e349872c829f087c321842d174e053c10f8643104e10b4181414f843e190c413842d175e053c02c8a6b0f5606b462b81d503d230dc13382830442193c5f8414f843e01643218827085a2ebc59b8c35029e19a442dc88510e910b64138059099a1a4c216889b17f62422216c42d113e2fec491442d90b62fec3df842d19a6259e3ff88d2885b19742cf842d15be239a42dc895114e0a6c43b829d10b62d3453b889713262282413c827163a2eba413c05909ee13e458e8823166a18344b388a48c87087c44c8d7f0d262fec47c421f843e2304321821f0f91187614b887482df05bc24a8c64866b2e14499421f896e087a17fc5d507861c042df421f85fe087c45d8cb909ee13e41a68b630d3e0c3430e868a843f0bfc10f8ca7138a13dc27c8c9d0d3e133419a8cb319c20c344134cb394de2bfc24b842d197a32cc3734cbd95fe125c5f1869f061a1a2c2f78d1699670024006800b0ebe264c39a49a9861a26a219ac4f909ee133425f8af5066a32cc670433594d21a7c186868b0476198c19a4cb39332206a64ec69f15320c34345861711f1009e24b8026990f2a5443a4c5f861a2cd254cc009001a2a6259ac69b0c1a1a2a10fc21f0cdb0a4c456439f8e660df46df42f18cda255210fc2ff043e0bc42668277073e0abc62f814f196619a4494894511da25044c989330f562cea0a7c497007e167c59a850702b2053c59f4c5f84ee19a4182439f85fe087c17884cd073e317c14988c898bf0a4c46688d50d26317c5cb8adf1189317e4678993133e23123afc009001a002c3af442d925e25ec474439f85fe0bc42668277073e10b2413ccc10d150e7e149899910bd0bc66bf869305e229dc32342f198be1a4c27b8827073e0bc447c4a9980161e4a178c4f909ee12f425f84a7132a0dcc4b28b430fd61e641784827918e2d346e8421f843e1f4c6ca421f84ee209c157859b043e34e2413c3b905fe09dc64e88270fa627fc2668c8709ee13e465e83430c1a2a644b38dd2997b32f41538886997b25ec153887c993b1a6c64e8ca38936197a64ec69b0b3219721dcc6a50b1a0ee432d4c87918e1f4c153887e8fa71a943e948278b32125c4134c5f84ee3472628c25d0356211a17fc0591182190c17f4c0596b206640b486d697ff304c49f41998b96066429e4a7b8bea347a17fc27705fd116613984588033022400c4235846a253a175c2eb180926962ee89a494370e5c5ff43bb8c520eea3e0c4b914f50fde30787c10a5a1f1c50d868909fa0fda355c6ab1a0e1b82626c4c30e51139e307869d0d12139c29684ed0d16056c1fbc0750aee024c11f85c51a620fdc0594c1b85ce35a2559c96f156510ce25b84328de7198c37944598c9e37a2041c26b08b1006600c80828ceb2f2c68742358cea08d2606c065194530160308c9c97e709ac5f945a98b521efa51cc06514712ffe2978d7c978b004c67e480b8026202a5d2c4f317892dc653d8b70947f10e467841338c2e04ca1d5c25d07550eee2ab83ba858f193416342618bce09823eac26d1989174629a85d08b6314ac2d847c984ee35020a4c45d18bd04be0a4812e8f0b05246264663844e3142321c93f0cd2304c4a341c18dae1b544aa81c10d7117f626c8c0c878717545d242ff80b21012164c4d917fd07062fa81c10ab502a617f85fd0cfd016610c8d230786190c5f184b700b211043318bfb18d2140c5748783090e2654339866f01521f543c287c9116222b442e88af11721c1c0b38359084e09bc16447c98cd21f223c2c44b0f0a06a460242c9859228423eac3c31b661f26321866304320f0c25b805918d22ba43c184871a462f8c47f88d91252251449988ed06b2109c43a816717f619cc3378a11015202bc66c82848cc708641e18643096e01645f18ae90f062cec2438cbd1a4a198c45888b7115a217444987c9115d02a6220853307c6339c58684bf0151198e3348d230432190c25b805915d22f8c3c18487060901661e186431a46198c51f821916761f546d880591b6d2cee29385d50a9a306c2a74a3f84322cec331864317c619a469346639a46190c1e182190cc631a42ef8219167628fa634c5270baa0c7c2a74a3f9a4621d43218be3110b0a7446c46639a46190c5f182191a9a0c1459d86630a4e175463446639a460f0c10c864317c60c1459d88851275178e44f85e310b5192e463829d10c50d6e1ad855a8bbf23fc4a28933121e24ec4948c6111d9152e64389328787348c10c8643043f1a9425b84330cc61a942e78677132a2c7425b8433043e088c4e28d27055e192c33283c303dd0ee63528a6d0bbe152c29489950446087c51f83b90c95190e6918d38886712f425f8995140a19dc10f864b0c8610ca693c7891159348e10c8d218d261972216c42d1135) (ReplayFast.packedGroup 6 0x2a4420984b285830004220865304e609c416081b90a86160c241833f1b4637f426689950952269c17c85de867f120c22084bd183629b432c8b7f1a920db4259833f1aad160e2a180010882194c1398271058206e453c8583099a37f44ca84a9134e0be43eb85df8bbe178e45582951121177e2a0878f0e8a2df44914583888229e42388473075e0d1c07284b3097e1da40b986748a871654229c4bf132a17a459143af888211c4239834704f3146c25941b98002110413c826b0a0606e41d74279800209e422980530c9e160c091867313ea0b4463685428b0714d4299858288a7014c220865308a609cc13885838e360a6c3c842798002160c029800104f211042ef864f0a6614d42f1848314f2048c33989530a860b3410084f5062d178e00082790bbe010c29a85330c9e11042f181230ce6254c2a182cd0f2a1d3427a8d1103cd178e53c803700f2196466e45df8882194c13884a50cb2120c02184250f2a06dc03085dd1b32372464c83e10eea07b22c1c4870882197c330859f094a2c340dc853514f2038c091847513ea0e72252c44104e209cc53c84538cde34d458042e184663662000c2e100022f8c48443bb86720c2461742e180022714000865502060b84185869f05ba12f41bbccd704690b861bb8923000219540818a69132a08841bb82e10776177c3548a69132a088416e84bf06620c2456343bb8d520b74198833905f2057c26b8b090bc50dde5f1800085c329bc000c00105c20ddc229890886ef0b8448480010caa040c58e814707760ddc29983ae8777051c58e853507750b860008b1d0caa040c00082e104d60b8c34984a485c30b8432a8103000209ac17183b9932a068c14142e187720b8432a8103000209ac17185830506257c37b82f911f2112c3f380af08a21c844ed89410bc7135c2a045838caa040c18e80008a83356433f431d85c609ac18e82828773000458e80010772114e3498bfa877319540818001077214cc29a83ae87af257c0d9822312a50ebe13582e3132a1c7437a8079075d0ee61708655020600041dc83bb840609ac17186f70faa0b4408d89650506364c5e743b98caa040c000837784d60b8c1bb8282875f01dc18b437784d60c740d982251b261bd218ec1a913290b8632a81030582000216ac26b05c2316414281af018e019a160c26b05c60c7c14141478a4e175418f80a98aa6000c2a740018caa040c00080a9028e000432a81030772242413cc5270baa34ec339899503f636646c98233895e0b3a0a3c14716c6228a0dec9bf0709051e32a8103000206f40a3423194a21b4c37241bd8bde0ee40548231128a356429385d5037908c605483b90bde14e42f883bb066a149c0dec1bd0b7a16fc1f981fb040626220a3c0010caa040c0a382308287171469f8142846323341dc80a911b2135c46981bd162623120dec5d50a4e02a42c9854d06c60b020a3c147037908b65fa8206828f000432a810301520a4c0a3878b145622aa0a3c0010caa040c5228147119a225405488d909ae26d4549846306ea08b4117c29510f508b6462859301ae036442f83b9045d051e0008147045a0a4c4558629150e3754522889f09ae2a4c44b859308c60dd44da80d70bc608be01f8497167e2f841e7817506d201fc21a41bd8caa0f5c08141bb86fa29d20bdc37f0ab1051e00082930772229a0a2c4f906261a32096c17d03a9036e2ad8c4908cd02a63498d3a80031aec116800110421f843d088a31136227c44a88a1114e22ac5d684d71622036c3a08bcd0151036e1bf83810f42208418e400196ca2cb435d822d0caa040c15c829311a2232446c88cd0f521fa441488d51732135c1bb887b032e00043a087670f1630f433f80db0b96051405d81690a1e1cac0968278828b065c26b8b1106fe0e0436b86dd0daa1c0c16a814512aa2eec0de82310eaa1d740bd86fb17621ae20a2c147028a26d4399873712ea1d1c63740db846618b431787490ea208bc1278a430d9226d40b481471615000626b8b1106fe0e0428c8aa1148a2a1c0cc8541180a05a44da8bbb03761b644aa80db00010dde14988d10d76235411688d9181e2d2c2c1416382c6143a13cc6cb04f10c765228a87075e26d20b2c42717de172418e87410ece18c40ca84dd09b6059412641958f161d9c3a081950a250c761ac8ada832b19fc18e8630816b0d6428c8aa10e2a291454e8453075a0ddc05a803d0d9e1ae40ca89bc8f7f0df4530422d8caa040c349822d1bc2229432a81030d2608b46f087ab8526234a099c031005a00bc3634025826609cc09180248d0b0f8c10541338c2e0804099853307c61712180c3110d0902a658883810e821d9c3c58c3d01520c043628aa90da91aee32a810308131a9442241b98a661022081c103118235440dc810317fd1a5617684a58f9e0a0a0dcc103118206e46a842c9835a315c212421f8baa0c7c63484a50aa506e6081821f11520b243df81b90e46108449f41b98206087c45482c9037231a449f442583de07ac11b81d48593040c10f88a911fa10b4493890d126224fc08982c9099a06e446b83c51286235c49c8695015e0a744398425007e23ac1be835913c22982212c9950ce606a414181ef03d609b412b81d48593040c498890d043e22a42168927127e044c46b829b111e0b243918421894e26543378b428593))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188a05ac5510d7602d42a8899505c238343298459020e161c1c5880a820f0b842a889951c1a194c22c8271097e12f44fb8147016a0b9c31880d3008a0dcc36a86d90ace158c1a3820b096601f40f9815102e6092411086770cb2041c6fb46d9932a38341708351095e269c12c46d585c215444ca8e0d0ca611640a380b510160dd449188f9127a239c398892c8da71c9453041cd8ae207340c28ded1951187e2bb87ef030a37b205ac1470aa2162405a861f0a5e14c429684bd1b4210d44fb803900660f2a30fc0b50aa216244ca8e0d0ca60b8422c838b0c3e15cc0e5820a85c312f41738995097e25940fd82e0816b154405a86bb8a5a0e9425e89f6816b15442c48147097e12f44ca83731c1a194c138827304d61aec11980b50c3f26541a384af0ade269c31140b58aa216240eb820b06a2072c1ba85710bde234c05a890b124a346430f8944816b24b405a88ef11e623fc6f98837145502d649188a512121f1405a461f939e28aa05ac8091282239c5bd84d7145602d43c543dd94c2239a119c9651601060e2b9861f0add051e2a885250af6051c22080570ca609cc15e8cef0ae615bc0c1880b0396105c1f18622828f15442bd8525028e08cc04086c907b91b3e20b84130add0f7625e82e7159d08ce2b8841b0ae5051e2a8857b0a4a1b3c36483dd028e08ca1eec57b0a4a26541ee8e0d06c61164329423380a617541e186730c6608cc2e146cf8d9e15442bd8525097a2654706865307ba0db46a1880a8d9f1544365c57b0d93149422946bb873600dc2b946b98966048c16286850ca5035606a84288d3719d403c46858a5214ac03d467584e6289a02ec90511c624ac02e88868c6309ac165895f0505160e30e88aa826f04dc19c4551896e00022a0c52703f6175c2e145378d4e014a1eec551044a153202cc07d00fe1a12000c00101e213cc02c869b0e720f7432d44a786161a3202cc00101e213cc02c84f30d2625cc029868d028a215c3b58417030503c600080f100b2029c3548a69097e2bc457a89950cc61d5a219c7c51012212437143af8f7a200442086e2857b00e401a847881e30ebc053800108821aa45f18a6f046a2bc42e68309060e03c424182791b1a0af2078c001014e1aa457883af046a0c242208a6f17c61734074830701e20dd423c84f11bfa3692078c0a717c623e405389c514d2171c5378be312823564496893501e2239a1d7c0a7075e00021ddc1d503d90ebe3548a6905ba2bc44ca86f304ba0eea053c0a7163a00041d780a70d4a2a24219859b197d015e295805688532fa416843af8812029a13cca7901d21c220c1c4411aae12ca0b2c44108e211cc38b8278814f029c0b2818306af2364164c891056621d20c1c0a7030619a45a94269879e0f341fc843482cb029c6ec8001090e029c0c18059099a0b2465f86610a4205943c58a870a320d5c6e984410a0609a21abc8d105362222134c441068a09a450f4345919e0a6c443433f853621e2164c18300b2000469784f10a4e17542538ddc836b16945e140a7800229c405341659b6a19a46cb867e814f060c0b280a71a7106562ca82c882cb2e9c45b40a783060594053805903ae13340ca885a82cb165459d40a7830601642668001090e2f0c3ac81651282248c46985410f1e1d145bd80a715ed05960eb844102ca140c19f88ff12522514476893315c61d0428c8715036a29841ba84750f32038c3c0433f87da06561608db1168236cc334819484d30dd423a80e3006a06d43cc41958be222bc45c8359084e2bac0ca8bef0f1e1c542e485cb0e8a09a41d6416582ca177a18ec293115505965f58165058319a44564165968236c46d9866902c909a600c851282cb17c43d287e5104a22bc0b288b8837301cc66e418d95c212ca0c1c1b90002110416085cd0306121c24189411ab2063447c892d089609a4469418d8002120c243818d099a15043c78745063909a649e88e710de222c5bd835904d21e7218ec8d3124612745bd8512831b000424184870882173425e84bf132a0c7417380d106ea063218ecd5911a624d42ac8a03124612745bd8514831b121c24180431aae11e4074807d02ae0b3c7008a390f2a1d342144095883e12f404a4183837200042208183057a133427a80e908ea0dd44a085410f162a1c6ac818c857b110423983af0a3603a4259807f15c1095e1e68345109d060e0dc81831ba50776149829b10ed06362ac893483070c740dc82c100022f0c2cf89410cbe0d5c22081dd0c9e060c1a584711bfa2654254867303e60b420c1c64f0a6e060c0c6825709e213d40058995095219cc3378d6517e9095e220847108e60e74072867301020c5c16541dd80022f0c2cf865f0882194c1388a7903ba133427a8dfd04ae171c19f4257897e265425480d302e6269c12b82bd03ca043a19fcd590a822ed43c641dd888209c453c847108e60d1c1c980e5146212f44ca8c1b0cde12cc12b82c503b90b0619f82c10a5614a40dc800109061dbc25e84bf132a1ddc17385e914da254c32c82170aa90cfe16081b90002160c19f89668bbf22ac2a1c29311b10cfe29484410a5629e4091833f09e213d400480e31a16150c5cb40d5827603522c1c00103720b0429484410a5629e4091833f09e213d400485950cb6150e4ca867303e6254a2a0cde30a810cfe220847108e6) (ReplayFast.packedGroup 6 0x12e427981c1004a1cae14f81028e1312e426684f30382009408186570ee2290c2318703853e232237dc1c1004a13cc25c827d0206108614f88c686b710845fd427d838214b430b827d047e12fc64c427d838210843e341c18972070413e85510d3e310213ec93f09e624240e089c5127a07041ad84cd0456138c6bb86570ee2290c233877b0e8a1bbc231871f0ee6277400d877912ea248c49a892d13a22d640c9827d08a10d6e62181c189721bd42a888d303821f8c1ad41c189e612e42a884f703823602271c4b911f107062c484e283270dfc06f80dd0382210c2e5819314b91bd61df893e81ab03543bc46f380fa020459c852d02ed1b8e32284b28dbb0c4c34846d98cc6328236ac7c9129622a235dc29914651a6e13782848d0f06ac0f4464588260d1c0c6463197b218c231fc31115a9168e1c583508083168c02083ca8c63054c348461f835e2e22304c11f096515d651e89028ae31a645b341a58a5606942a7456386221a422a3c0cb051514fe18780928007151c00144e38c36072c2b884e30ae905ce29781730019094e0b5832e832f094c0cb8767155e164447541978a3214f45a8819711510f9e1f382aa89d303141d244e58c3210ea271c52f073512c6349868a84eb13dc27c800c822f149c08b811f0bae2a2c13a44ad8022004c13a881689532afc18a807510951296060845e88b3122c4fe434f862a1a1c0a984b3069e063220cc48b1449102627b8a1881d7160407543dd86fa25b21ebc69f09f231121b6c613188d06c62358b7f036201941b642c58d9e0d1c0c1423b8aa20b140014145807200dc03c83950aea14b431140ad80b602b43498144820f2ed439340eb8c1232a2056c05b0aa203ac27984f7020e161c1eb823b01590f5e009800b0736186c40f40ad80b603ac27980ed0aa2041c2c38589008a15ec27b83d70622009469b8079196a14bc32c8b2b01590f5e00683b780e600e40e6cc2d0edd041e02d80eb09ee15440e68107047700241888693196907362988271001634cc30d81cc820f016c07584f70aa21a4c083822d862232d2083c00d074a0e52075c05b0aa2051c08380eb0015041e2a8822d074a08b42a8805b028e041c0068ce5012508b62a8805b028e03ac004414786222f7a083c55100b603ae30c897281ab294412440ad9a5637da02dc55100b6041c29785310a5a02b4090815b047502b6204822d0aa2041c02d80ad09e20e940048307028d02b62a880ad045a041c29685310a5e016c535897f14d20b7458f8952815b08b42a881070a4a14c4327864d00b6138c27286b513e20edc2c3804502de03ac1d2812307ae00240568a3701a908b62a88107074a048c29685310c9e08b463e8428845b0c5c11643b78aa2041c29685310a5e016c27184e506e60e6c1db8075046615d21dbc3b7195215d403c823d0ce90ede6fd82410d350dce24882d38d4e196a083c409020d08ee03e807704e608b20fbc3fd06e5041e02d81f70aa2056c0a3810683fb257c16841f7820e2f8c083805b0aa2051c18384a91aaa37ec0fb84191726061a0e7c1cf1bd5041e2048106830f106420e856e820f016c2a881870c7e041c00982711a262c3425881fd00fa056c6f28623039a1f2c30f41078aa218fc02d8107088e11046f3853712fd041e2a8818700b6133411d807d09d213d40ad82e10c46041c5c9857b0b0e0dd4169410780b6061c11d84f509d2154431f807700fa133431181070ae20dd41c581cf08a60b4e48489850493092447c423b8aa2194c31f805b04760b4c29b80530a0e196425242d38aa2016c31f8de71aaa12dc2838a1b0952269c4ca42c587fe30e211dc4b7047507f600581fd05a605dc12385870736207a11dc50719de060a116c22d05a508de11d82370ae1061e02d8551010237ac20c841d0ade16240c3808100fe194469f84b118e9016e25b805a843b321c47f405b8812016a0c2c123030902562b6864480b7016c10e864d0aa214c4297807b024612cc1fa852d010201fc04a82e712a62c7c6d4425987c218444d8421d843a09c432984ad03ef09c425e899505ce07dc168421d812a016c69f863f0ca6087403d4185941227da0bbc18300ea1dac2b8405b8aa21aec04a85510c7e016c00982711a262c341db823302ee161c1cd87ef0aee04840c28c7d05a105de04a855100b609c468983b7046615c403a8309024205da119c2470c4505de2a8809500b609c468983b7030a0b4417181f280b718fc02d84471a6e379c03b8be3062d016e31f81770ca60b1425984bf00b6379c1a38259048e090c2bb405b85862f8c1198c9900ee016a0bbc395088e194c16284bf096608cc1a38106812b102404a415d82ee05721cac037007215ca04ac551028e0252124c923127a0f744964173872a25720a3c071046902d6006800b057902562a880b50882051c25e82e702e60e64238847909062bbc124809482e712f422081730a5a27dc1244173932a12f422082e1161a27dc138845902e633bc6bd86d9020d09262978531057905ce329827119de355a05ac551016a05cc327852f0a6201ec0918bf5132905ce2a880b5010201fc0b98587014a18444ca8e0d0ca609ac0f9420b852622920f9c7ab114905ce05a8147012b1544170808100fe12f44ca83731c1a194c138827308b22f6c1ca853f0129041e2b9856f048a)) (q (ReplayFast.packedGroup 6 0x1a642208099072e02d64f580e51985026600480b4812f11044ca85dd03f60b944a9896f012e25c415e4093803611040128017030a024c04bc3131a66003415e4093802e009400d8acd152e18840498121088212cc32289eb01ca09246614093946226bc4eb401b802e025c0498085012e024c00b84b90036040c012852d01322ce431c8d630c1e09d4202412f849e24c204ccb390c1e14fa00dc017012e024c00d80858c2a304c21d401b803605a404b401b812e04bc307801b1aee149c10f894a8037025c6098097002e16ec097860f012608ac0cb85ef0cae1dcc4ee801b0ee2290c3bc8975165e1df44a885fd18660a7c41488d511a2233c04281c302f6156c0e2895916b20262097c093012e009400b81c11ac6097c1558219074204bc29382fe825f12e404b80170b76195c3bc8a51012608646098025180e09644a8829f11aa234446787bf118a0a8c097887a8557025c00b81c11826009404983151ac614b4609894b04eb30446c7425f812e08ae609822a84b33044259424f8baa261c00182fe8127025c0128017012601660a1863900b20c4c12786dc8127025c01280170286024c670831304b1050e30a81430d1109663dd869119c20164127c1211bca0b8403b85b70ce9024e04b824f0c2a17bc00b802501260ae433c84a10cae065c3bc877112ea290c12c831304ea0d3212cc017004a024c15c867909421a3412f825904eb1b9c004800d001602142fe86f10ab60714178425f869a096602c81211bca01dc4ca86730e39093e00b86dd012e009412486890286093614f834282870f844ca866f03f61702049cb390c1e14b4189868901260f8412c87df028504b6096884683ef0a6445340978dea025c4e2893c812f242425c802503ee005c37a8d770d3218a412f82490206195c3bc89751a7a100c3b88a4314a2086449a88f9124624b43df85fd11ce0a8c445824910921f146bb86990972279c344812f0bde05ec2ad85d3012e0a6456488a50ca21a52124c699094d090610b8206810b0e04042420b93e6006c317862d180609320fbc025002e1bd434c868d143216820e6c031005a11a43fa4197806200b428487f483270a4c45341738afe1b2206ac65104e2035403d40fd86ea092206fc35914a5037606a8d1300f5035625c81f702e5010647583591261009600b84b9004a154430d8972804b005c13a80dd01aa243406f8617159a009429385d51a61009606e80d5121a037c30b8acd047e08e400b8689004a235c0c98943088212e4493807d039a03f40cb8a6708e2102c1ed8763090a21cc020866f05520904454419781fa005c0c980d5124e03744868943004a235c06f81cd0432110425c819708e60aac205876307a20a6c447803f03ff0a74439419781fa009400b80d5124e037448681931286235c06f81cd0432185c56682390486082c1e240fd81aa24c400b892701ba24340c98943004a235c06f81cd043212e430b8acd1ac61a2403e80810f060e7424f89d701fa038c07c8035095207fc44785c70bba19c44018196839b24c425c8617159a090c47e852d185a34c41ba83910b8e23ac1ac8a6114461c4206fc0d5127d009601280d5802e037c0c980d51826185c0e68acd047208fc344866f1aba0f6c14f82a310f6252c120cbf90c6e2652115c4b90841082e1da81ec839b005c0c980d501ba05a66098702825f1d8c205814717460f1a094c89714c2228206ac0df0252005c06a84ab0d320efa06ac1290882037c03e8081002e12e45ef861b048605a41f3818d13ae11cc69683750722127c09780d50cad04be2928cf50ca604bc2dc412981ba242206fc017025209044a54025804a24fa06ec1cd01ba35dc11588d281bb005c0c981cd01ba2354609893c81bb12e423080dd01be093c08180170cae1de45288219039a01f41bf86171826234446688cf0f7e231434882a310f6082c661437f802e234c13ac30d1829093e00b81cd004a234c120c311182908ae29385d51b5a26520e6c4b908c203740e6872a841700fc254412984d60b8c09441cd8622005c2b182410dee009410541c1802e1a420c9c60d1321051e2058cf2825318fc4ca40df8972037c4638c1309c5037e25c88fd0636108206ec461045601f404080170cf2155c5ef81470c362cf46218243047e037c0b480dd0326233c46688290fd21ea446b88d50cae1dcc3bc877113ba2cbc5218b5903820dd41cd846309b2135403789550ec217fc469852d0de616fc64c858b0b8e04a443d862f049e1b5a0e0cc2d11a505a6008852f02d215da0c9c017053e2f7c30d823f0d1224fc296866f0b7d05a622383471591037e62184b9084223f206ec525196d005e25c84f709f2070413a80730012002c01c8017039a1542014c57b0a4a060a00bc1c109ee13e41db834d0e4613dc27c800b04ea002400b8015085a023a00bc4b909ee13e454c84f319c2002c13a80090de2005c01484cd0cae1dcc3b889dd1486119c231829f068635dc27088f5104605a406e838106fe037c2e986570ef225d43b989dd16b2064c2fa855a876f07041db450f985a34f21dbc27509f213dc1adc00900160eda13ec52d0b120db20e0c1c118261bec13e84b9099a070401284f30206195c3bd87450ee2290c3b9822b0e1200c439888cd119223442338abb01be0e041ad89dd112a05a436d850e8e63) (ReplayFast.packedGroup 6 0x32240c6801310a5063607d818102d62ca406380e501c200fc03f8bf7084a06a41fd8066830303ec0e0818d030228c41c681da830303ec0c680e1007e096c42381ed033e0604071838908da11bc15e41c181c203ec01f80cb017e031c07a822b1b7607041e6838901d908ae009819f18ae295400580ed071a213a0e0cdbb06be0ba4033825d0381038607d803f0b162c540a380e114620e3c0c683cf079a032c05f8dbb08220d8c12b8a1701d903862c5803f162a03ec070815702d601dc594838b018e0f3c1e683f9043f0ba42c7806681f7087c03f82ed01f5087e07c848503b705a407641478396096c0f640fb81f2051c2c5803f162a03ec1458197146203840ab807719b60cbc1c581db0ae505f621583ca828f051c07c848501f60bb434c8333061e1a6c076414781f2051c176828a828f03e4242822b043e0ba4531826f01da055c12981e302fa051a115c64f14c5087e0cf821f006a121407c803f05da298c32880ed02ae094c0f1817d07e1087e07c8168828f12140a8819f035206b424b80f901f61234249803f05d2065c0e08263028e087c1e5835306e20044076807f02ae18941998d79136619bc102421f890a124c21a807f01da08561378d7283830eec0cbc08100fa096c0f68075065d063601f8b29079e0f340b683f9030b0ba467c806682fb00fc0be80e3071a0e24072803514ae28c20bec03f030a07b4423817d03030754040807d03010616131825b030a0ca43478a6304de09ac01c8347070e189453f8d38830b00fc531826f04da1094076827b02ae05ac199418187420044076416984de298a0b2c0e102d62d120aec5250afa153208fc0cd091e04e408740198e4e2774528873f075a006428a411785da1aa433b40a791fe021405381171239029e4a2831b112223fc499808511da142c053811f02871c9c097c44f11fd047e58d852d165e29443ce8a610bde0dd42df85bd0aee30446c883e31b1e01ca08bc89111da24cc4a28117084e113c5268b790e4e27744a3890f165e294439f879d14c200ec57185ef06ea21d42668487178611c42d2864d19d2377c2df41179252040c083ca4d128d040e35380fd8cee03de2618bf881cf001c2a840dd860a1aa453784b90aa223fc66489f10a95035625c805a8133005c45a409781ee11da049c0171a71021647f8ad3126501660d7854e80af15fc5f84041852e224a012c61b0d11005e25b8016803705ac19b40178972006c2a880170d2625cc346860f00ae01040818024808315ec2928a6d097a198c525402580ae010425c801b0aa2005c3498a19167a00943288447089201dc4d684bd010a368421a8c9b00b102164ca82f30771016625c801b0aa2005c349868d00ae0094224844700ee01044d68045029a055c25f8a84804b005c00d86930d1a015c0a983d7008212e42a889730c1e17bc50c8b3d015a00946af834f096626543e7840b05e619dc2e380590e5a326a02cc8f9051602bc083845080af12e400d8551002e25cc30786931432009469e40418972006c00b89e70d261a342a889730c1e26bc08181530dc62864223839b172221bc14e88d28037016400b8093010a024c02c8057124e006c01280170c7201044eb8ba501ca055c1f18873159a304c0c68d2911ad010602082190c7212e422089e711ae025c6348b3b1152061417d409793ce235c1ba8041127218e42dd8943097223f42208931012e17bc2ac875b13aa29844758185071221cc0c68d28812f279c46b85bb00820a6c44782190c721104566868902ae358c23989950cde0e745c783b503aa3372020c6390b76250c25c88fd1672183c2968157025e275c29c83750722010436988ea8127015c49f405980ae009400b8059127d015e04b8d770126006c00b805715622afc5664057812e35dc049801b002e110406e847100ae121466140578036005c2208093012e03744eb802500ae02646bb80d501c61a14595894a81bb110420d84130d722b3204cc3990c32340a04bc0930036005c012809713ea1eec0a18c13180d025e04b80930036005c4cb807f004a026455884ab19062b3204cc097012601fc00d8441002e026406a838d0b9a325a06ac4b9093e059204cc093003602642428a208133005c049801b0882195c3bc8a510132275c23880f90532229405ac2e304d60a1204cc4b9002e265c07e40978036005c04984090d3200942728cc308820e6423889d700fe038c24280d501b9024e00d80170882009404c80b502ae0c3c04980971ac6047c4eb8197073902d600b80250036024c04b811f0432110404c84b90d1a304c33780b50a4e0f0c10f8b3b0a9a2c340c2836303020af408b84bf01ce057205ac093002e006c2208c13004a026405a8093002e006c6098025088202640b48197830a330a0c6c4411b1e140c2da8609057906160728c0082d3047c04986570972006c56685ef002e16ec1ba877912ea05a45288c130d1a009404b82190882026438b839d0026265433781d515661c0410a81e90a42380c2258a61068905a62ac88f6823f005c012801b0126025c2208099167214b46b1830f1b1e252a049c0170036009422080990126040e220815702a61b8c4eb4093804a006c5668017152e188434686990126110404c810307ce06344eb811f0ad233bc4a5826d1619040e012801b159a005c54b86210d1a))) (q (q (ReplayFast.packedGroup 6 0x10c211ec6ad0a3908ce5e88d3c84570df43768a1e843f11bc0ac818281d327c407482198cce24ca107cb550e15081605b845081d32bc4102835901d2113c43a89dd09a62e6a102cb6b03fb199c47640e986b2109c227872713ba294439f803b01d22242087c47d023e032c085810f0d520bda0f9cac10ae507ae331813f0a66154c1fe83410c4e019a0f3c839002e21520ddc0f10375076624e88d283ab19342238449072a07245bb41c18cce219a0dbc6691169062613586a505c619dc5028d89026a07f20bcc2fd119504ee23e813b0cc103a62698ae2819f11f407480ce827710342ca859f0b1204ec67d877f0d261a9c354847d0872062423a847101c603940f984b900c2259457e8505082a26940bc418980ca1a4c23e84390e2e2f5409684b90cde06240db8197832e25020dbc7eb1b320d2c53c41978cce245a0c4c4b90d2605f65a7815c82f310e425687eb14f105765ae88c282771624206859f0d4e1a4c09d847d0872057406784b90efe19cc33782df1b4e193c0bc89b708ea29cc38b85bd1a7105e60ae877f0b1211f42cf80cf081a19cc6d3864f035210e4021818905be1fdc3548693027610dc03e81d503ce372469c415d8b12167c2ca80e981d205720b2cda700cd057623e843917ba26da074c0e900fe05643c38cd081d303a400884c706dd04ee2cd86a51705033e21c845f019e026c00889b71b9a11d2096c48f087e1292082c5c918fd04062ee86e081f7308c48e40f18e1e290c61140d786f20dec4ab40d38a7a18bc0bc820f03b2066a05ecbed122102564508c1d123d00de33b82e50dc100d63318cce803700fc0a38035091a006a01ac3cf0d420e2c671401b807e051c002801b006a01cc1878309006e14b469c4037800a006c01f8147006a01cc0ab816b020a04f406980a118f100d60f681eb04ba06da00dc52500360c3c0bb401b98a200fc0a3801b19520c2405e401b98a200fc06b80350036051c11980f107960da4033803703da0c8c4e9403780e6025401b40f1807e15b43b581ed0612097405ec03f01ae051c18c816b02ae041403b80bd00ce0da40ae85d71a7100d601f8147000a0c9419381ed108e01cc3508157091a041401a81b70a4a027c04a888d01af0e2c1b183ca813f019c2f48978806b01840d580d3014218d404f856b0795006e01f814704c63424423807302d6006c11186ad0671006e01f800504c6342442381c9006a05ac03381b7012a22341c583630796035c00d833902ae04ec08240d78c7a057204ac0bd02c900d60318065085e06dc1b485e1012a0f2a002c12d01ae019c002803f0b162c540a383fb006a02fc270838b06be0f2a06bc0050b1603c2002c12d000a12142468493092e00fc0e080d7077a0f041d980fb030a019c08083ab031a049410f40fb85da03ec531868f04de13841fa818081f70bb405f8101031a138407d825b065e091c11f8307061a34e42998c9881f702fc0c684e10202054417680fb02fa0a0c327865116b505f60be807f0c4a01940f1832f061234e44b283d9040903ee05f818d09c20404176800d07aa060414181e301f60cba0c0c64f0ca20d4207dc2f9017e138400680af05da078c19c869909fe2d1c18c841f03be17bc228872113ba276c3b9867f0455035e096803f01ae097412d8067006a02fc0c684e107f60d7c56883cb069203ec329417d8d320c3c19940fb84fe109201ac2ed006a00fc5318b450d1e09bc0b5817d09c1035e0968035007e07b40cb8a63168a03ec327826b02d6060406b4197908e067c01f81ed05da0014080819703a9085605f84e0838304b4002848d092616744e28a05187e0fec265417d86be00341c3817c83030014242849301f60204122824301c21a420b4c6490cad04b601a80c702da2d1207dc03f025a07b2078c1a904ba211a002c03506ba05ac01f810b017e032c0b48a6505da0634270800501e2070403381a904ba211c141858b0b3e0864328815101c2085428240f187120e1c070c501002e141a002c03f006a042c05f80cb031a138453280e1071603ec00b80f1132a00140d4842481f700d401f810b017e05a40c684e106ba05ac1c3800d05da03ec1868327060e258c69c40fb806a00fc08580bf031a13841a58349105600fc01a810b017e0634270835d02d60e1c006825b05da0cc434c878513660d2c1a381e7048a08f42e28d3881c300fc01a810b017e05a40c684e105da070403381a907560a0c51b864f04ba211c2c581d5048a090c34881d501af091411e8c991a7100d606b80e301ca063401a83890886325c07d80e10302167c0a880d7147e05a4071818d006a0e24221821505da039401f82191462141412d86af19190866040840f03aa0f241d5835f00cd0856176869908e219dc27581db8802132a0e3c0e501c6110c01a819f038e28dc18c4169818e03d60b68b2881af03ec06b8c89019632940b5845f01da0ff410a40d781f600fc06b8c6501da03d40b44151802e001206bc1810b3e054407080fb01ae00fc03f815702d6056459480af018e087c03281db18e20e841a384010dc2004c10c89b305da114419989dd0d321dcc5cf8d2f0457195c4a3421991de23f40ef88f30cae08643b888f1148628a20edc157043e06346dd81c186be0fec1e4418d833e09b417682828303038407d803f030201fc072816b1a0a) (ReplayFast.packedGroup 6 0x96203dc5850b1615fc03d83ff019a25240c280cb029101ee200817080f301ec03c800882e315fc2c5858504de09ac13682e9019a25242f689c7030a097406580430756159c2b2818104be05c46c283e882e301fc6b6832f06621abc0b8425f8ca2193c00b869907d229f434440cd819a095a12cc3ff06c2019c0218a5a84af327c3bf424f853e2362126c8ed1346171c4a7421d921e08744c58dbc849327d409a896516350916334866b121e005c48042438cd219ac46c8017119508fe27e84fb001108d62ca8a0084671a8c34e89a9041300242768a12840f0c2c11a4037806e19720e0c5270baa15341fe8a4a828b206440e8851169a20b2068c48105a502d6457866b11bd0286262896281372afc345841d0d1902063bf8457197501ce171826b01a201cc062828480e708240a280730102155c11980d10d261aa4353808f04d60b8c05a85450142026c214865303820c5c03f8a5f1a0211cc2418c7283730d644304081846603440a2869304d606e4222865301021494041c93b0cce2452040c1b904d6034422286530466003c0a286930d4e023c1718073010202d405785450186081c041852d10da24ec47b8921122a059c2698a58840f019426540a380ca01842654081841203442228233028a1a4c35486a704d60b8c366847d02761e5c4af831705a202040518c6a837308cc0a28693040e0514353869304662d1c04781b900e508ce0a2869301a90826068826b05c626cc04e828483830704103ccaf120107065a381b9817a06e4562887483730a740e0416f8cfe199c2f88918819b03344b240d1828a1a4c047826b05c603544be80d10efe085c14140d198520344142414582de05140bcc01701a905be1718677080209ac0078c2912c6019c5f9809d181905161718677080209ac4be821b1852019a047c26b05c6313c1418285015a031c05f80d9042e019c0478101880219da047c26b05c60a1405f8283189e02b406380d902fe05bc10b80670d4e1aa43498101028a2d1c0dc807d040e25941ec85330b7a17bc047867f0cce05e2047c78b154209ac1718285189e02b408080af011d06e6135812708520c5c4fc416f80f601e403b8014828b09ac14280bf018e313c0568487028a01ec03b85051bf1051613584430ca620bc29980e5024e020a080c69304d60b8c1418c4f015a0a1406380bf01b205fc080878119d2194c294814512bd036613582e301b105163ea878119d2204c4a041018d4e1a4c49482e3189e02b448e88ff0d4a2514135890f02021aa43498dd8820332545a5893311da03f62138b78811f199c22888f080e71aa434988d9011e01ca06cccb10ded023e354869311b212e405680738cce232a01cc8670cd6217201bc693022e0bb457f8039006e1e6c24885a480730bb408b869319a617a42a48976806f00dc199868d02722bd201bc30f061a30bc19c822104c900ce34f89a9142a0054187873c80530bcc33b40238d2e03f2006c5d50a4e2ef2005c101006d00260048015049a18e2004c009001a002c2708015011e18e200ac01519d600a4373800b0012003467686670cd21c1429b8706802b05141a180290dce06e424a881b055200a437381b909221d7c24a881b0016003400484890f2605bc670869d007201cc4118015176e0f74287834c802b05bc67080d9001600240068023002a00cc4f88195069a1cd41be8359153e1ecc3978733140e25d429d862b147906e60148b950dcd06c6361855e828b00a411986e680530514014875f0a16008c005800d001200e401981b104d206e45008342836305bc0a2801716c2142c070800d001600240d8865903720d0c2538c248373051400b8b6100521d7c24b881b02de03ac67041b1964e0516004800b001a008c014875f028a06c41a641458b0e05120d8cceb0aae003400580090cce1c1402dc4b90aa100a60b78ce1001600240068023002a00a41a6805b045633aa02dc00b00120034011801500520d34213816f19c2005c5b084cf15ba308a014c05b005233aa02dc00d06b500a6005800d001200a43c983a50cce271c51d87048053002c004800d0046005401c80290e6a109c0b78ce1089a2de4382801700b63704383416f82de06c432c84810dce002c004800d00460054241875f084e121c40d82430f2606e438d85950e6a0d644d1844f0b8e172c2e480190cee0d0c1768297104506e60b784870542206a0d8c16f090e206c0d882a1176d06c6005800d0012008c01987d1037105be593800b001200346758a790882318a075c4cf1589008e3e9802306860a6c5db4023939a01cc006800b001200cc0d88bb7004603ac1a681bf002e2d842cc875f041233841be855d0d8e1d6c06c86df1036308c0b786e68413063c011c073001a002c00480330362008c27088228363166c4f4402384ee33ac005800d0412093c02d8b61004608fc67084df048a23d42c68d3d0a4e06c2122cce10ebe002c00680090f2600e44bd8248847f008c3af800b001a002412787930412016c5db8277006628c411f873513c6206c2438d2a847f002c0068009007216340d889ef0489008e1048ceb049e016c5b0800b001a00243c98039006608fc01385051036008c67084831bf1093e3598b6f052e206a124c34d0b02180469e424388fa090a122c505058d08fe248823e848710e453c423f8b32)) (q (ReplayFast.packedGroup 6 0xb865a782df9546160402d42db81360b1e13f82c585560af6301827a85731a9465642ab8d16056c344427f8012038430689aa84f70ec445e4027969e24cc47f8583004e305a13ac90709be2452139c6a5141503e624185870722258420e80f884d31a7c642413184d60b8c3d182d1013a04c406c42198432244a133c68d061e00220dcc1b910c507ce0f9856e83b7076c33b41d585ea07520f5c6a905da045c4b185dd03d502860508663020504fe44d8b5709ae005c455400d801a04fa0bac52502e906b63ff88ac80af14940d680570bd219c44bb413785da28142f3863b026e200a132c83b0ced097e136826f00ed01662f58058846f13b411b425b8a8a0a1212cc41d01c109363548a7684730ccc19c823904c907ae09e872d100504fe29385d513a604fc033822303d62f22125c5270b862b5c0418632848f14b42bd8b3b07861754039854d07e6020c360423f8b122f0a006c3f507fa003211bc4ef0011087e1398076843b18143038008842b085416e88c314de2d7a10ac6a9170d07be13582d083d316fc20b85c283cb111422180768333123c065810a8287037424d40a7814e23b42c38ae8814f22ac226862911b20e8c2138199178616242bd8891010a050c59785611282171c05341998746113446c804310ea148c39f8199010a1e9a0ccc8ab11b218a42bd8525056622440bac057035a17ac0f7823704cd03762cf80dd11fe122c33040dd889a05d40cc85510fc603720ccc44d14e2167c0ba88ab06e62d1c18e88d90d522d3410e41758b3e01cc461819913e2199424581748333066422c88fe83331aa403988c3033211340bac55116bd01fe24b803f0b3e34ac59f801102ea01fc1d0826883331f8c42d40d38332172c06940f781ee02820f0c489092a196437084c505e6201c01441cf84e631ea0e5ca710085070615488ca831b17c4213835917de172c2e48019089d02562e48018810702b404a869300e6020c0b7c1711139054e333894481870b441658153062d020e05680830186020c04a86930526199c46c40958fa6025205ec1c1122d02560c6816f010602b403989f1012a2d3457880bd0396228c453889715be226a0e5cb4d15e202f40e582931189072e53b81cb06b2113c39089dd14861cfc0e78a93122a1fcc49b41cf95c6242a0e5c905125e2b7c49540bd9242240c470897b123e073c4914095831a05bc04180ad00e6072c55c80bd03c20a5c4538895112e307c04a8595038222920f0c86910e221845718741154221bc4d0886b039f16545b841cb93e206340b7808300e6072c0f081cf10ca21c456f872d10c1078e34087b4839f073c44d8c1d11910786451886d1332241a0eac9490ced073e4cc8ac51129072e44f899d120506364f880ad02de020c463818d11f623dc47c81cb11b623c447988ef0fe62be454941cb815a23c433388ff142a0c04346868b038f185c11f418d91e62d3455c8863158a23ba0b7c4cd010602b4039816f0d121a341238313001218540c689230f562d5a0c6caf11be905be0568073168e05bc4558af10c39060e49488d90a4625120b7c0ad010601cc3338157913a030e14988ca810702b403981df05ba253c35485c70802335c4f884cb05f20c2c09c83390496098c0418157123a227448889190be205bc5a38a7111be29dc5f780c282df24642f8816f0f1a2cbc5e088df14e22d34480899910cd055e5f680ad03be1aa44a7840105ba335c185815709a62d1c538824d14ee030a0abc1df02ae03bc05680730d5227c44a7840105ba335c17c830b099604e419c82630106060c3c5816f11560874538824d14ee24ca0c1caa1152a05c633388aa82af1aa44a7840105ba335c18581570cce21d20abc1df0d52253c20082dd19ae0c2c5a6815682cb225c549889a82af253c333824d0669043616d86a906ed03fe1018c9281f311d410f847081e7073c00440cd830e060a061c933123e134c489407b86120b2a03cc309001101d617680c300f201d42ed89650bba05b4063864105161a3c135826f00ee19bc19c833304b6078c0f080f3019901e617686ad140a04e437e4075818607a417680750d3201e4142865100f501e603a8699018607a400280c7017e063403b807900f6110c0ea83490ae6072c58f80d91a7101ee03d865280f301e41768071018607a403a86990d5e02fc0c680f900ee03fc32884470506078c1978785059a34e207fc0c303d2194c03a869900f503e605f8077064e03e451b8d3881f300140f2827f01f204340b2849881f303e40ab8c65038e194a03ac0c300f201d41768017080203fc09e8d0d129103fe03384cb04ba323203ac0c305da05c42bf8949042a09ac200818500ce097419c833101fe05ac6b68075075508560b8857f05da333414141e98c9e14bc298821514c505c60618171044a06b4665417185da0a2c063840100ce09740f780ff0671030e17680c30cde0bb40b88d0d0802061409c86fd022625220b8c07919bd030e1378a630506030c112840100cd05962218652829311242238076819b14b400482c5181501ee1358d3880f301ec20080cc80ef01dc03c40cd96060ba40b2407b80f60334137826d0c9e0e543288a8302922ad44a484010bda061411280cb0bda09740f781e90086072c1c585a30ade1b3c311801707d105261b283ff129217b40c282250196) (ReplayFast.packedGroup 6 0x26ec45b8c611166009c07e81b483b3009c45d88bf03a2154445a8b4f11862f9c5e588b3164222ba0e8cc8f039f230c3338127116903f60e488b700b622d445f81cf0d262d2c5788b6f14ee22bc45988b101fa22e20e7c8c300b62d3a0e5cb4f118507260e48093812609ea0e4c1cb11861a5c5e881c8839712dc5a741c9915a044c0dcc2931125068625c8b4e81a70d642e582510f4e1d94557405180a2034a0ccc01703a105560aa8630824f2f8c06a40c5887a049a03bc0c500ed046608c8076823b047403b40c1818201da05fc0bf00ed048e0918076824f10fc03b409d813a01da008c011024d003e0078126808b011443841978d3e26a4344868d0c2a0c3c00a4193848622b20a9c69d02960c4c188820882971a74346868b0c2e08da052c36d014904de3348d4e825b09c410f40a58012184405240d9827a1dfc25c80c5042e036208fc40106660cc409c822100cd043e17680750ced03b60658257199d023e4748045128624dc28584610cae1dc45218c231232005c68c8a92808b03b447d808f11d2011424a8925090e242c09b8551123224dc267897b125e199c4a2869314ee23ec492890b1232133c4bd892f01aa0036089800c808b04dc0768551008903b624784b9008b24640cb865e8043032c2478045023e2bcc0cc814b025a043c076802104de0dac5fe895b050d043e0878af0825b06642478af3029604b467b80ec811f023c0a98919002e04dc2a884bb128a19a406a88bf12ca253a0a9c08f092e2bfc0a940c380fa030a047c8d5011e064a0cbc69302a5023e047899f117e1a4c59b4179995605de2648962826f04dc00b869313e205dc1038c2682ef05dc34989f1127a00e6296860f0f8e139c592803905560c4407980e1082a26c20bbc1370d2605da071c0e319b5043e243810f0a3e2bca09bc9451b6605e409b417787ee24f20adc15b02ed06262a8818901aa092413e8008831f123c00341898882121c0728c18829b193c02ec26d00b9043619c8331029a30ba06ac10d002e035469c40258d1a28640128313001105be58c8512821b09ec03988a5032e1eac4a7830b080204320b2c2931139056635389b8826f199c48c40f989a6307a068ca95089e06e443540cf8552227205ac6150c2e002204dc13b0b2a03445e1809b016a14a407c8043019e06542ea83c30a9a0d0412540f98886004c0088483071211c423a815904f1033e09d88f9027616540688bc3049a026c2a88043032a033a05ac5951786093404d8137016a03e409d855101a229c459d80ce826f16545e181cb032903e62ca8bc30276093432540b58276026c12685951786034405a852711f204ec2a88073019f009c46981d9124621bc48b88a5152a30744ee84d30e7e250428a869315722dea05ac13b0b2a073c03b81a114e211aa051c1c91395026e04d813b0b2a0344041409b8a4a09342ca8bc30276009c04d8b75135a079407c8043167605d46fa409b872204ec2928595072e2f1403b80d113e2091c34981cf1a7101761378cef03e500e63e38b2502b6026c0704027814600e40138aa30b36191a01cc0b50072009c16f8aa30b32166c6b58a8311b623c443f88ef06fa2aac3ad86df1846017447940b5804e2a8c2c088f70147098401cc0390d4a2a0401c8073004e0b7c55b4039804e2a8c2cd8039057221fc43182ad113100e601382df154616642c082730072228c47b80cf02ca09d449d8a83043100e601382df156e2a8c16f859b05e22a8c2cc82df016a2a8c2c0859904e6033c16f803907ba0914459405d989608ba013c13701462a8c02e844d05be166c13986a502de253c0134137954601742cd82730d4a04da0b7c5e50c761ca4048833881472a8c2cd805d040e0b7c3528c5f03120024305868b089a1e7c0518997082a05ba0c4caa30b36017410382df0d4a0b1202ec2df0d4a07740c7805d0136086435582c680bb01740ee818f089a2a8c2cc86a51896328a02ec1dd031e2a8c2cd827303fa312c0c4805d099a1ebc4cb831304fd086616f805d099a291c13d41fd83ba063c16f86a513760b6a0eecaa30b320b7c0ee81fd11bd077610c8aa30b360d5c0ee807305c108660ee821900e60b7c55185990b021a9457886ab168e0af44d08721148619a4341421985be09cc10c41dd9546166c0ee887b052a22520eecaa30b360772172c29b119504de17681370ced098624786a50cbd059602e8a8302c908be5e8827a82cb09cc55185810b320b7c0b2805d04c2166c11742bd921e25ec49d422f845e0a5443f422f845e27742278b4f010908be3978295045d0986551894f0c7619ea117c87d11022a4c444416585be0174551859b040e317c0b2830f0012182c4cb840f082a09840b7c27b0b9e0a020b2c2df1546166c10386a5057a1a2a02ec05d031e0b7c0b78aa30b360174117818f05be2a8c2cd82a71106199c448405d85be2a8c2cc805d057202d4551859b13fe017415c8aa30b020b7c0b282e511750596551859b05be017415c816506fa2aac178c8830cd621e20b2c75b0dbe2a4a02ecaa30b0216642cd805d11de236c43f88f7073e2da202ecaa30b32166c02e8897052a21f202ecaa30b3216042cd827302ca169c399897500b9059655185990b360d64227872114860bc45498165052a2202178caa306b216042cd88a30b5a2222172c66b1229)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c48001008b1a9c32e4007800e1544000894100160572003c001035a12d4000c0a1008a001c069893b012a009c4a080a103ae037466388ed0002243c1be89451252109c46c881510aa24745a3805718462c440b081670e6617d42f9823081a7025409d80a0812b009c4a28045125202840eb88ff0eb224cc06e89e511da021446c84271342268c0698094808b009c022848b11da24a44a28427091e21d407388d902ce11f425c81a081cf08540224057925224745a38c2315f20762022c0a101ba0114050812701060572022c0450e822a8402b849b0142026c042812e80af150c0228741148a2a8405088ab11da23fc4948487121e03ec22789f100ae0212022c8ed1252039c0778487121e000448e87f3004e0112073c875004e054a053c7c7032e061c0ad4059802e1fe2001c6af16cd000625c81270002005c050855101ce009c25b88d910ea23fc4a280a112520aa405381428003005c05085510b12039c000802701aa14b447f89451266062424a8497125202144768427089e1c9c4ee8b2f14a21cfc53083750ade17bc0ee851503e20c8446c4001802e000402c84b9132a12fc00185510356251c054c2a31121016600b815101520282000c0170a4a00040b984b700a615e402c4173802e1b2c05040018a4a05cc00085a882e7005c0b98d4d132a12fc00085e905de16c40cc4107825a0b42054c59502a1000e00085e90aa900061a98017096e12e447f80030a4a00040834003800601664ca85eb034a005c054845300b2088c6a68199833225020e8c42309a214320e7c4b9123904ae09e8c5c818f2a3c32b405380a6230c0958b5e80a7251c4a086b700a605e446c8dc3056e09ac171828510ea031c0ed41b98182117a009c0130a6a06d2050c0a1039e164c4a0852703a2153c2f18073063e06e20e8cb85039d053e0a780d4839f073c4558891173a02840fe8891039e2e8445541cf9bb202840f589408143028444888ed03a207cc43a8209039e2a940ee8215998e2502104c8d9059207ce0f980210bc507ce4488dd703a2028401381dd91fe243c4768929128a109c10a812712662de448e40fb9276154407d41d183a235ac6ec41d9925228d44a241d191220a8443a41cf92760f7448740a1928222443538bd10142236415388aa83732d7c01c41b58b7e170c20b83e4835b25040128b5f03921a9c0bc410d8d520bb408641a1921e2d1c0b7407780ee0a120cac77f0cc608840864183882a1712005c6a7001506062bd8b7282a7060c476405d8a5a2c3412f805d07c60e5c11d818082971dfc17984c90efe17a40d7814b0512193c12f83650aa5052e3bf81af099217a422e85530b620822081c669007103f6008812c804b00945ca40e3832e0352012c0250072125400b827b0cd608cc4338099853a232a012c153004a1204248849501321d6c36f890901c624d204cc48102a6242401280fd06221a7411b868902a617bc04c849102a6239a07ec14b01a9038e4738acb10dd009634e8025045a08da066c0d5127d026651e89348083010423a847101ca038c06640418c9a25340f2403b8d4e03da01cc039115a010404c8589067d00e601c88b1008202642c388af0af622e41ac844f03e6010404c857b004e22fc2c3803911621c9c45e89dd0e7e294445788b906b2162443c842715c600ec266885d032e230c26b8d6b116502663e88d27004e22fc01c88b100822f0c32e87e3116619844578495116e109c34988c312d234bc3a08b3b1542268445c405f892a0b4a01cc05f03a201040c781a111861a4c45e83f70071017e42e804100be27c404c405f81fa21e402f86a9115903f6150885c80bf01040c787888083010402f8551116a03f40e488b7032a1d045228103090622cc2678d4e8207017c2a88b4f1186040c02085931901065602f8551116a06540e488b7115a2d3c46181030082164c0da8c80832b017c08180410b26154445a8a0103b903f60208bcb0205010602088ad0372072445b88af00be154445a88bb01fa230c01388bf032a2c84459869315e106560208103008606540d640fd80be15445a44041820603f445b81d9008103f635a89b90083040c42e804301fa065402040fd90ba0266150887880bf03f4081821700be1f6c01081ac80bf22ec07e8879004e22fc0df81030fb622bc04c8bb900be230c25a88b30be222d41be84df0361026608187db115e087c42e8027117e03f443c88bb116e086423e88b3039e06ec04c421995fe073a10bc0fd10f2224c10c82a7042d087e08181d917ae22da10cc69302061f0445e40fd804e086434981cf01f9086653b8102842f073c45642098a5201da103caf91845040e0138103040e03f645680fd0f11040e08181f3839222da081c02710f207cc00b88b5020622ec45f8209115e1694349865b1706123c45981bb10b908260f98693020605de245865e806b00d40bb420783e6040c2b888bc83e7077445a84b90205077633388c28207154408181ca836b125c241885d1166059c5274103917a040c0da889303ba00cc0cb88b3099a07cc42e81fd892e27920f9c999116107763368892836b040c013869303d61cb466981ac820722e445d88af004e22fc0da885d11620d644d1844f0b8e277445e873f020622dc6308523116600cc45641038206366a0dac027117e22bc45888b91176) (ReplayFast.packedGroup 6 0x1f7400287ed089e011e01b880506a60d6455a88008087011c3f48037100a010c66487ec808f010c3f68037100a0a743f187d88087011c40a80430972012633387f8808f01641d180490fea00b40188017004a1fe43fe804708ca015c399404380921fd401580310fe2016c0218059804e2032021c037100a010c3ec857b00b2017c3fe4059806e201402487f5005600c42138059074e0d4c0c085d510110166016870f14a2290c3a189b515b2016440a40438746012401b880501de010c02e857b192231dc24d86b10d6a1fa415982a90fba05d43f0405d80ba200202dc05b1001017602487f50fe200ac018805b86b20ea43878a430e3d012601b880500b627c403487d9006e201402d8b6b0fda012440087dd00d6120423e87fd0fe2278c3f08aa5101a20241fb805d01d21fe2035c05b0cbd01a6578805b806e201435487e900b608fc14d87dc80b71aa43f4829d0fb1015e5288b6c809300dc402857b13da1fc4648848117861f644c180490e22277454a844f0fc20d4c55a805680931ff401b88050fda15ec015803107522db41a9814f101900de4e4805b10021d6c4ea81330fea00dc024802b006201a455c87ed081a2eac3f840698fba012409987f5006e2bc415087d880b7012409987f5006e2bc43ec8a7700af0a843ee4049809200da025c6571021012602486a905261fa2024c7e10d26205403986690fc9011e26f84cf000200943fe4037902200bc018816880430c4c16581fb059a045403383eb12e20474299833b0042044452f8b39002e25942de86770bde180c34b8699006e1dfc32981e50cae1dcc3b8877b0dd2290c3a28047124224dc48a89070fe607442678c21070a083c2514047800e25c432981e50cae1dc4521877912ea011c47987b111e223bc26780db1841011e32b877313ba11440578285129500ee09f889e806f0c4c16682cb004225c408e8533022a25942de8a5f0cee1a6434b86930c0617bc0fd81111672005c0a0891b11ae249c49c89430a660cec3bf88fd0ca607944868007164223ac26787cd1022019c1f5803712622c441c0803b14f6156c4aa89590dd6119c1e9872f0dd2128a01dc007099e1d543ad8a8713ba1ba43a2876709462f3410583d30e32041201bc09f0b2e0f12010c20303f6047408a83d900cd00662e786ad0cee009c31482dd11822714335800d9232009c48d40078042001c25c8838800f008400c883500d201ac024806d008e012c045883f001a2144003881d0cce21540128693107a10644168207006d00860068851004e213400c883500d201ac024806d008e012c045883f000e154441c802110521aa401d81451642037441e403b801a214404585511072006441a8089011a00ec02d883c8077003402b885080430034428806900d60124036804700960084410807f007620f203fc019106a01fc006885101161544075883880ff00344288021104201cc04585511072009c4268019106a01a4035804900da011c025883f000e026c41e8b21169e04bc0a2402186360034428808b0aa220e44188027109a01a4035804900da011c025883f003220d4003881d011a09dc06980b91032026c41e802115b22c843a0882d148a2bec03f40d3801a21440458551107200644188835011a026c41e8a2d15b1026e00688510116154441c8057804a015a00cc00d10a2001c40e813b01ce20f40698829001a2144003881d106203c4416801901362102078c00d10a2001c538881c81cf039c00686a710a1039e0698829001a2144034806b009201b4023804b000e207455c8a77081a20b41d7883100322ab441e401986b201240258007011a00644d040d380d201ac024806d008e012c0068851000e20740698855046a1a7c1d78ab9105a103441883590e4a2eca069c007103a0034428806d00d601a402580470092009c04d813b024e2794538884d075e20c441c8481105a03e441e408b8116003442880e7104201cc06940e7801a2144003881d0b121f4414988288117001c40e800d10a21624690885480b700840b740578cce215201bc83d099e1bba010c4cf09ae079a006c00d107a02240468b050cad003614f882917a22122003c00700d201ac024806d008e012c02b883f004e2134045882d0042154441c800d1052016c42a80250d2620f459082b3106a2bc440c400d81ce1aa4010883100ae022c416806900d6012403680470096009c0eb803710421fec420800d0865021e0398b4e8043008407d883c8043008402d81e68043022c416806900d6012403680470096015c41f8027109a075c0438021103206ec41a847d13ca0acc41440879042021c1568818810f022c416806900d6012403680470096015c41f8143106a03c404341439ad60a9c414412f8d262152045c05b10aa1a4c00b80fb107a009c426808b0112023409785ef01aa12c44b984cd028614442e3867704ca01941fa85c1057e0a020a1c05b10aa1a4c0bb412f80d201ac024806d008e012c02b883f004e21343a989f2807700ec21940fb804a039e42a805b80ae016c333883881bb009442a8667107212d42a8405780da01ac034804b008e012402b843281a719a4412405780ae0a8c42887d1053620a202bc2a310a2015c14a882103ae0a8414d881910520bac4b28116814319a4000409586c2117a02bc57b000f0a8c42840018142)) (q (ReplayFast.packedGroup 6 0x12e025898d12ca04d407f404b80b602b4101804a802b0c4c188801480b7016c349817880b712e4000c0010cce001202cc5330b660464168403580722302006c001128d0016006891b000a00d2028c69918862864133404785ba1a6418584a70d16078c12c403395060b742b88699061619dc3bf84c70992086c06e4005801a246c002829911390016006891b0066011c48e800512262bb45a74005922e011c48e800d12362d3c0098a3711e206444c0800511bd011e06b8916808b0bb411e403d807a01bc3684035853e232a019c2a3110500a61838078800b003448d829f054a232c0028866804f028c1c881e508f1009634980888007000c0098571097205f2009c26b09721dfc0fd813101b2298a001c571198e12e40c58003002612e401286670562219a012c66709722272009c0030ae222ac43a8cc70ae20ac44a340038ae2000c6638a830026009c0128947125223b449d890f0cae1dc45218c23039d009e485808f124900965418013198e000c01289211272239468d8a0c804b000c66385f1004a23ac54688dd0f5a195c4cd87790ee225d452189d1143a05ec02d40258be2000c66380250aea276449340258456199c25c8900802710e45b38571000611fc3378013004e1dfc26384b90ce600a40fd8d99036a02cc1ef80c5160d004e5b3847f0cde15c4001802505ba1dfc26384b9002607ec019812d01820ad41658327021100ce23f843906c20e2429980330bb21cec06280970791009623f80250ae212e40e540298872009c25c877f098e004c01484ad018100ce1c98a0e805310e402384ad056a06d40fa8009106611ca013c5270a6614d405281b8804b12e40018027007e00944b28013005214cc06082b5021500a626380130e7600a42ec810b06c20ad2014c0c10712116a013c571055d009606480f48027131c3bf84b903f2004a006c00d11060b94014800d1106021c4898025113a245c2b88033032e23c448084cd0ff6237c4cc81fd10cd00960128117013e009a014c001001a220c5a78073052a2272013c0270d520bb4014813903b5003600688f1008a00d43dc88ca806b0034478804516de219c01a80ce808b009c00688f112321a9c09d86930d522444480800111960a74433818f008a08ac48a40458caa237c23d89fc806b00d4039869300b100d600688f1006a245a006c0511222011443380871226075c32a800d1696237c1ac80710d261aa400088cb0132245411f844f168e290204cc087031a244a038c04510ce2d2c46f8655001a01444888087122627c4578891518c22402028c04502b2219a022c0a7113a014448886a7008a078432f405180a201c404c4051814e227403980390142029c070890114e2237c05e84cd0caa00340eb89730bde038c213808712260d6448a87b71196059c2918a1117de1d0405b85c90a322a1c0e1805081c302f448a850b0caa0034043891308c231845a3830311bd02f648a80a7113a01cc01c8655001a021c48980bd1202318446f872d0d26028205ec0bd0e8219540068a71178d02f60438913014e227428c8b17120229c446f83590a76171c08b8098814f0704053891701de113432a86a913ca2f4424d80eb00660162053c59f0fa20702043c0a7010e1aa44654087814e021c3498000810f021c0b240a781ce29dc44180f1004a02f446f80a7122a03e448b85270baa00cc480837d037e03ec66a85bd082a038207dc4cd0bde06c207cc0f1032e245a053c0f10a4a15ec0538916817b164c05e40f18caa00043cd81b701d7246c48b894f05ba009c66389630bba020c074c1390471039e06a811302ad03961358c0881b7036c49f40dd802e203c165815501f9036e34c867712c6036c1858c310b5e1a2a06dc017123619ac46040d78d32044a069c7291a29027e3548b6f013d03163da85048173032c321877e8103020406240a5898e319a04fc10d04421dfa04dcb51057502560d38a368113199c000405186b226f429d82130111001e0038050811b001c082402b8056001c06b408b8056001c4b54089800e066a03fc0070d7d0076003802b003901be01586bc80db00ac003895480d700ac00386e480d3001c01586c480bf00ac003806e80bb001c36b405b800e256202cc1030001015e16b807a80971f0c1fa80128093162c29680a4808f05ac072810880530bb411c8047005100de2468036808719ac461403780862ff2016c2a3000a00b41358879006e224400b866b110500de0028036808f0ce411082388087097c32880cb012900de1358c52805b0014176802d10fe00c6142802f815e031a016c005091a032c62d8bfd050e0ba41b3845f0c9a10041fa8ad7111500ae021881100b6010c4088059005600b43f48037100a015c25c8049102900b6021829f102100ae021881100560a943ec402b805e010c408802b053e1fa2015c7f10ef2294401b880500ba1f743b88a43039a01043f6802b10021bfc016402b805600c45d5402f8086012a016c05d0fba011c40a8043102200bc016829105321f9457687e080bb010c1518810808f010c408804700b70a8c3ee404780862044023805985321f8202bc699021d01062c58391090a0102023c0570fea00dc40280470b1633fc40440478fe200ac01887ed008e277a02bc7f10086204423081cd0e5e2774152829f05320a8c3ec87e90fc2) (ReplayFast.packedGroup 6 0x41a029c0fb00cd00fe12780a10182007401f85cf000a0b8c0f780fb01d62cc200fc0fb01d6113c2288067041a007a00ec01d00b6020c0298667014201b607d80eb17f2258a00ec09300b6014c333801c80d30b8c33b401d80b6020c00e810901f617a200ec05b010603ec07582e70cee00942e3801d00ce08941358c5480b701bc14f805b11b10176036806900ba0234553401d819a24b447c88a50cae1dcc50389dd14ba007429d406f80b60032023c965008d01ae4a0805b8cce038a012c05b004a036202fc6691b89016e01280410bbd0166333800c809f14cc1ec85bc800b0014078821c807719ac0e44035822e0052012c059002e00ec01a804f004a003202cc0170076015614f8192809f005c01d803f002e00ec052403f853e0b0201dc2e3189d006e0278df1010d006632785350a6601da002c0f50056174400240018142006c01d8019000100ae06d85330b79006e02f80a1007600ac00d80ac80571ca404f401b8cce028404d805f01f6019c12e867900d61ca402d80550056016401f803b0002067400d809900de01e603981e9007901ce3278533000a0b4200dc03f0b16051c296809d0e76002400d825280d7028402f87290076026c02d802b018a027c033806b015901be2fd8d8280bf0284037869900be02b2037c0eb00c600ec000811701420b744b14059989a025a015c0d9015a00ac00080a10076199c07d80eb00ce0154296809d014a00f60fd8d99005203e4407402b81b202b401d807300f2028402c81030d5e023c3348035020a02cc01d806f0112015402d80ef0136075c050831b019a00ac3a08ae309a603ec075806703f602f404580b7032202aa015c5f1084e00ac1088bc115421c545438517131e070c05d807f07de0d5401e83ac805717c43b3876d15422a1c3a2898f15c613740154105821a028203fca7b00fd040e01d80d9015a028408182dd0149040e02a867681b30154050874b002a00ec08b402b8386156c2ac81c5005502f612e82d903f608a204ec52d0c22042a023c0470b79025e3578c8d04ba1b82035c66701f5017e33380ea808f0364033403b80760a6402388ab0083199c076403b8cae0a6408981f70166026c02388ab00aa016c3bc8a5100be025c44f806b0bde22945d6852d0b7a00ec0208a4907e60dd42a6812880d7027414c8047115602cc02f877912ea1dcc4ee803b0cce03ac07d80a10532026c02388ab0cd2224c16e80550206019c05b80a10532026c02d825d00d6268405e4103820a03ac033825d0b1e040c0928686813b0a640898097008e22ac334889300be1dec3a2877912ea00ec050809b00b6015414c889f05ba19dc196815f03ee01ac19580bc80d700fc02081ed1536228a02fc113016600ec23081f70532011c455866701c6227c0878bad0532043c451877113b61de44ba8b2f0136011c45581d701420c6c04e85f70cfe13742ad8559038a01ac02f870d0df209541c1833d1499043e04d857f0b1602dc5d480bc813b0a6404d804711560a342ad88a30b16043c05e403b8ee2290c4ed8299008e22ac089889b0cce038c44f803b136a0274147867e8227026c14c80a104c6011c455867b1715015602d80010226028408a80150d32259402a816d06660c2c08bc66b0069045608980ad0cce033407d89648227000414c896501f6011c0b840978532025c050411184ba089c646410f8cfa2832086c0030001042e07085bc813b07dc05986570ef61d143898771148617c420385f90bfa118c035870d037a293202dc6bb00de0a5c02d401180220272084c67701d60b9a082c52b03a5040e292857f164501f607d807c81cf151400540dd826a003c0d1807d81d6019a005c1ef0852002a03dc07d001601ea058c0e701ba002200fc0b1003d011e050802511260c2c34c868d0d16025c45281c7008d025e5e888a4809f0a7c14d8096800f013c00340d38982034a061c0610185035634c80d4820301842a040fd8942132a007c4a1001d00462508010800b048c00240fb897e001207cc4af000903d608d800481e3048400240ed89720012075c4bd0009039e27a800481c712dc00240e187c2001206ec4f10009036e1f1800481b30f6c00240d782920012026c4410009001e026800681a31134068401b8b16006a069c66f0329030e113880681170194069407b80f6030a00fc01f0115015e135805681ab0bb408040cf8cc6047a064c69901d903162cb8c50814714c405140c1877e033205ec59100e502de6ce804a81672af403840ad9a8e0032053c4b3000902963348034800300046e540a180021b5204dc0010135027e00080da80a7000402940998002354a04bc001111d023e0008926811300043e640878002235a041c0010d6d01e6000894280e700044754071800223f2037c0011151016e000887280b3000449c404b800224c201cc0010b55005e0008cc303fe235a00ac0170009000600080390caa19a400a800c804b005c3358004802b005c00280010cd600e2005c17f0481000606a800b00b6020c000894f00e60052000c05b00e626344b28001010604d416885af00de09a400acc3b052a0a4c43d400180b602b4002800112ca04d44c685af059e022430a801480032594012805b0096263402c80ad00021a2c4b982c303060052037c0ad0001009602d80ad004a001202cc64f00b1))) (q (q (ReplayFast.packedGroup 5 0x1c00080051282004c0214003800e000400180ed0cae1dcc4ee88ff000a0bb403e80fb01d606a40c28283015e097c22a8c5d005a0212001c001000a001c00188ff018e02bc531826b0085000e0038d67000200141768007006e000c4a04007800e006c0008021001634bc07582d4801700141768d2f012a09ac51b82d50016298c03d806300210086002800105da001c0a586570ee62774333801f00fa187c0d78353051602bc22a8b40803f1754002807d01d6007a00dc01b10b1007e293803d01c2040200dc007000a0004176801b1a1a097c0a5812a8033257c05f81b30a6601942e180fd01b5001e003801f1b6d001e00f8093003e000400282ed000e00b40128003800a0bb45fe80cb0a8e0064001802104be200c4af8039101617742e1814d17a5009633488b1115e260464580de8043001405c8b66803f007c496801f000e0014000802d146e316c0c888e7130223e200fc007007e000400282dd05d628dc4b2895f01ca015c0f7802901ba199c03981e8802f001416e826b01f603ac03381fb04b607ba003c859000e011c6974007808e36cc02380170cae1dc45218035002e0094023801f0082195c010877912ea2cbc3b989dd140e000401383ed09b613745a08669145e22e442e88bb0be229ec2ad8007040a017200fc0471b66005c02386570ee200c402380170082195c1f6877b0e8a1de44ba877313ba00940008667168219a445c885d02c6009c56185f10386007a013c02b004e184c05840478002010401f8046804f0134051852d004e012428d8b3301b6029a01fc667004500960208025007e34bc023c00505da09ac51b80e714c500fe0128d2f000a010401286570ee622944ee80d103bd00ae00282ed0a5a01d401580fb04be369c02340358cd237146a7403180be290c09b40258082199c0118669117222c45d488ae8047001416e80fb01d6259403381fb04ba067403c402189a60fb200dc00505da325200bc00517a201aa002c0050141003e34b86ab03aa003a002c023000a00d40128005002a008c08b801b007e00c40108016804b0b8c1358c95003500860028015004a0b8c135804b00420a1414185c7016a30ac07e819f009e02fa025c0230096009403882e304d60a1414180af032211443a7853c807f008c066403180460014066869701ed008e02a82e304d600c40128420803b0b8c1358069140a362409a800a801f008c00a82e304d61b8410d86d90dee07bc189800f002100160028059049e199c002c03f001a029407580c1003a173c00282e701fe035c02d805313f608040398d3080a70b9c16781fb00a5016e2e7800505ce01f405381fb01b6) (ReplayFast.packedGroup 3 0xbb404886fc800f000c0668003000a0004176809f000d002600f80a4800f003433380230149000e0028003002a1a6400080070f3603dc007803a800f00240028003000203541768699002a001c07e806101d1001e0048005000600042b88007000a270c3bf8225044202041768699188601446cf8b8d01e6193c274828880130014001800101aa270c34c80150016002407e80670222030a004c0050006000434c89c3019e0c34187800906160bb4615813d0c9e34343478949106602d4344400b800a270c06480d2800f00cc0494003800e02a4003800b11fe000c002800105da00bc6864003800e000c054400b81da)) (q (ReplayFast.packedGroup 2 0x540048001000e003c0088058801f00141768b0f001d001e008800500020bb404f800d014a00540008007000a09ac00d806d002e19bc03e80fb146e068c00c8a6280370004008800505da027c02c4015819a00460008003000a01140498005008a1ab400e400f80060014176809e800f001c00080050d5a) (ReplayFast.packedGroup 1 0xa00045e8801480030004003800b000a00545418003001a004c052400780020044003800f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173072 : (runProg 6 (evenMask 217) (s2173072,get4 s2173072 0) p2173072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2173072 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3965,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,(R u110 (R u70 Z1951 70) 110),Z2833⟩,⟨⟨(R u71 Z313 71),Z4038,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,Z2255,Z3245⟩,⟨⟨Z566,Z4123,Z566,Z566⟩,Z1544,Z2430,Z3591⟩,⟨(R u65 Z826 65),Z1763,Z2678,Z3867⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3983,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),Z2011,Z2855⟩,⟨⟨(R u65 Z403 65),Z4056,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u28 (R u27 Z1383 27) 28),Z2276,Z3299⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,(R u28 Z1604 28),Z2480,Z3707⟩,⟨Z875,Z1798,Z2694,Z3907⟩⟩,⟨⟨⟨Z188,Z4001,Z188,Z188⟩,(R u71 Z1152 71),(R u121 Z2102 121),Z2903⟩,⟨⟨Z451,Z4087,Z451,Z451⟩,Z1459,(R u126 (R u110 Z2367 110) 126),Z3321⟩,⟨⟨Z686,(R Z4161 u53 53),Z686,Z686⟩,(R u65 Z1673 65),(R (R Z2567 u52 52) u58 58),Z3760⟩,⟨Z911,Z1842,(R Z2750 u125 125),Z3927⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4020,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,Z2170,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z501,Z4105,Z501,Z501⟩,Z1513,Z2401,Z3382⟩,⟨Z749,Z1721,Z2623,Z3824⟩,⟨Z989,Z1892,Z2791,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3969 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1054 u69 69),(R u7 Z1978 7),Z2837⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4042,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1320 u122 122),Z2261,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z576 u92 92),(R Z4127 u53 53),(R Z576 u92 92),(R Z576 u92 92)⟩,Z1563,Z2434,Z3635⟩,⟨(R u65 Z834 65),Z1774,Z2682,Z3881⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,Z1105,Z2034,Z2859⟩,⟨⟨(R u65 Z411 65),Z4060,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u28 Z1387 28),(R u110 Z2306 110),(R u126 Z3303 126)⟩,⟨⟨Z633,Z4146,Z633,Z633⟩,Z1628,(R u121 Z2522 121),Z3713⟩,⟨Z882,(R (R Z1823 u44 44) u52 52),Z2698,Z3913⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4005 u53 53),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1158,(R u121 Z2109 121),Z2910⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,Z1471,(R u126 (R u110 Z2374 110) 126),Z3337⟩,⟨(R u71 Z714 71),(R u65 Z1681 65),Z2580,Z3775⟩,⟨Z928,Z1847,Z2765,Z3931⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4024,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1214,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R Z521 u91 91),Z4109,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1518,Z2412,Z3388⟩,⟨Z760,Z1731,Z2632,Z3829⟩,⟨(R Z999 u92 92),(R Z1902 u69 69),(R u126 Z2796 126),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),(R u71 Z1994 71),Z2844⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4047,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2266,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z580,Z4132,Z580,Z580⟩,Z1575,(R (R Z2459 u46 46) u64 64),Z3653⟩,⟨Z845,Z1780,Z2686,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1124 7),Z2054,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z425,Z4079,Z425,Z425⟩,(R u28 Z1391 28),Z2315,Z3307⟩,⟨⟨(R u70 Z664 70),Z4150,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1635 u92 92),(R u121 Z2529 121),Z3719⟩,⟨Z892,Z1831,Z2732,Z3917⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4009,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1178,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z469,Z4096,Z469,Z469⟩,(R Z1479 u125 125),Z2384,Z3352⟩,⟨(R u71 Z723 71),Z1687,(R Z2591 u122 122),Z3782⟩,⟨(R Z948 u91 91),Z1851,Z2782,Z3938⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4028,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1260 121),(R Z2217 u123 123),(R u126 Z3199 126)⟩,⟨⟨Z528,Z4114,Z528,Z528⟩,(R u126 Z1523 126),Z2419,Z3491⟩,⟨Z787,Z1744,(R Z2642 u123 123),Z3858⟩,⟨Z1004,(R u70 Z1935 70),Z2811,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3979,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),(R u71 Z2002 71),Z2849⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4052,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u28 (R u27 Z1379 27) 28),Z2270,(R u126 Z3294 126)⟩,⟨⟨Z612,Z4136,Z612,Z612⟩,(R Z1586 u91 91),(R u110 Z2464 110),Z3661⟩,⟨Z863,Z1789,Z2690,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1144 71),(R u121 Z2093 121),Z2896⟩,⟨⟨Z437,Z4083,Z437,Z437⟩,Z1428,(R u126 (R u110 Z2361 110) 126),Z3317⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4155,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1639 u92 92),Z2541,Z3735⟩,⟨Z898,Z1836,Z2742,Z3922⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4015,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1191,(R u110 Z2154 110),Z3095⟩,⟨⟨(R u27 Z484 27),Z4101,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1509,Z2389,Z3375⟩,⟨(R u71 Z730 71),Z1707,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3789⟩,⟨Z952,Z1884,Z2786,Z3943⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4034,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1294 u25 25) u58 58),(R Z2222 u123 123),Z3211⟩,⟨⟨Z557,(R Z4118 u53 53),Z557,Z557⟩,Z1534,Z2424,Z3550⟩,⟨(R u1 Z795 1),Z1749,Z2674,Z3862⟩,⟨Z1037,(R u70 Z1944 70),Z2815,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,Z1958,Z2834⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4039,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1317 u92 92) u122 122),Z2257,Z3246⟩,⟨⟨Z568,Z4124,Z568,Z568⟩,(R u27 Z1547 27),Z2431,Z3603⟩,⟨(R u65 Z828 65),Z1768,Z2679,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3984,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),Z2019,Z2856⟩,⟨⟨(R u65 Z405 65),Z4057,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 (R u27 Z1384 27) 28),(R (R Z2298 u41 41) u46 46),Z3300⟩,⟨⟨Z625,(R Z4142 u53 53),Z625,Z625⟩,Z1615,Z2486,Z3708⟩,⟨Z876,Z1799,Z2695,Z3908⟩⟩,⟨⟨⟨Z189,Z4002,Z189,Z189⟩,(R u71 Z1153 71),(R u121 Z2104 121),Z2907⟩,⟨⟨Z453,Z4089,Z453,Z453⟩,Z1465,(R u126 (R u110 Z2369 110) 126),Z3331⟩,⟨⟨(R u7 Z691 7),Z4162,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u65 Z1675 65),Z2570,Z3761⟩,⟨(R u27 Z913 27),Z1843,(R Z2751 u125 125),Z3928⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4021,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1207,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z504,Z4106,Z504,Z504⟩,(R u126 Z1514 126),Z2409,Z3384⟩,⟨Z752,Z1722,Z2626,Z3826⟩,⟨Z990,Z1895,Z2792,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3970 u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1056 u69 69),(R u71 Z1988 71),Z2840⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4043 u53 53),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1321 u92 92) u122 122),Z2263,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z577 u92 92),Z4128,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1564,Z2435,Z3644⟩,⟨(R u65 Z835 65),Z1775,Z2683,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1110,Z2038,Z2862⟩,⟨⟨(R u65 Z412 65),Z4062,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u28 Z1388 28),(R u110 Z2307 110),(R u126 Z3304 126)⟩,⟨⟨(R u6 Z644 6),Z4147,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1629,(R u121 Z2523 121),Z3715⟩,⟨Z884,(R (R Z1824 u44 44) u52 52),Z2699,Z3914⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4006 u53 53),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,Z2112,Z2911⟩,⟨⟨Z463,Z4093,Z463,Z463⟩,(R Z1476 u125 125),(R u110 Z2377 110),Z3339⟩,⟨(R u71 Z717 71),(R u65 Z1682 65),Z2583,Z3776⟩,⟨Z931,Z1848,Z2766,Z3932⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4025,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1249 121),Z2201,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z525 u91 91),Z4110,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1519,Z2414,Z3410⟩,⟨Z771,Z1736,Z2636,Z3830⟩,⟨(R Z1001 u92 92),Z1905,(R u126 Z2797 126),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),(R u71 Z1997 71),Z2845⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4049,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u28 (R u27 Z1376 27) 28),Z2267,(R u126 Z3291 126)⟩,⟨⟨Z586,Z4133,Z586,Z586⟩,Z1576,(R (R Z2460 u44 44) u64 64),Z3654⟩,⟨Z852,Z1783,Z2687,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3994,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1127 7),Z2059,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z428,Z4080,Z428,Z428⟩,(R u28 Z1392 28),(R Z2328 u125 125),Z3308⟩,⟨⟨(R u70 Z667 70),Z4152,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1636 u92 92),(R u121 Z2531 121),Z3721⟩,⟨Z894,Z1833,Z2733,Z3918⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4010,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z472,(R Z4097 u53 53),Z472,Z472⟩,(R Z1480 u125 125),Z2385,Z3353⟩,⟨(R u71 Z726 71),Z1693,(R Z2592 u122 122),Z3784⟩,⟨(R Z949 u91 91),(R (R Z1875 u5 5) u53 53),Z2783,Z3940⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4029,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1261 121),(R Z2219 u123 123),(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨(R u28 Z544 28),Z4115,(R u28 Z544 28),(R u28 Z544 28)⟩,(R u126 Z1525 126),Z2420,Z3545⟩,⟨Z789,Z1745,(R Z2644 u123 123),Z3859⟩,⟨Z1032,(R u70 Z1938 70),Z2812,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3980,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),(R u71 Z2003 71),Z2850⟩,⟨⟨(R u65 Z396 65),Z4053,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 (R u27 Z1380 27) 28),Z2271,Z3295⟩,⟨⟨Z616,Z4137,Z616,Z616⟩,Z1587,(R u110 Z2473 110),Z3663⟩,⟨Z866,Z1794,Z2691,Z3902⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,(R u71 Z1146 71),(R u121 Z2096 121),Z2898⟩,⟨⟨Z440,Z4084,Z440,Z440⟩,(R Z1449 u25 25),(R u110 Z2362 110),Z3318⟩,⟨⟨(R u70 Z676 70),Z4157,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1640,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3756⟩,⟨Z902,Z1837,Z2745,Z3924⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4016,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1194,(R u110 Z2156 110),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z487,Z4102,Z487,Z487⟩,Z1510,Z2390,Z3376⟩,⟨(R u71 Z732 71),Z1710,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3791⟩,⟨Z978,Z1886,(R u126 Z2787 126),Z3944⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4035,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1300,Z2251,(R u61 Z3225 61)⟩,⟨⟨Z560,Z4119,Z560,Z560⟩,(R u27 Z1535 27),Z2425,Z3564⟩,⟨(R (R Z814 u25 25) u49 49),Z1752,Z2675,Z3863⟩,⟨Z1039,(R u110 (R u70 Z1946 70) 110),Z2823,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),(R u7 Z1965 7),Z2835⟩,⟨⟨Z315,Z4040,Z315,Z315⟩,(R (R Z1318 u92 92) u122 122),Z2258,Z3247⟩,⟨⟨(R Z574 u92 92),Z4125,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u27 Z1553 27),Z2432,Z3613⟩,⟨(R u65 Z830 65),Z1769,Z2680,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3987,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),Z2025,Z2857⟩,⟨⟨(R u65 Z408 65),(R Z4058 u53 53),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u28 (R u27 Z1385 27) 28),(R u110 Z2303 110),(R u126 Z3301 126)⟩,⟨⟨(R Z627 u69 69),Z4143,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1622,(R u121 Z2516 121),Z3710⟩,⟨Z878,(R (R Z1820 u44 44) u52 52),Z2696,Z3911⟩⟩,⟨⟨⟨Z190,Z4003,Z190,Z190⟩,(R u71 Z1155 71),(R u121 Z2106 121),Z2908⟩,⟨⟨Z457,Z4090,Z457,Z457⟩,Z1466,(R u126 (R u110 Z2371 110) 126),Z3333⟩,⟨⟨(R u7 Z700 7),Z4164,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1676 65),Z2571,Z3762⟩,⟨(R u27 Z916 27),Z1845,(R Z2752 u125 125),(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4022,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1212,(R (R Z2192 u41 41) u44 44),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z507,Z4107,Z507,Z507⟩,(R u126 Z1516 126),Z2410,Z3385⟩,⟨Z755,Z1727,Z2627,Z3827⟩,⟨Z993,(R Z1900 u69 69),(R u126 Z2793 126),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3971,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R u71 Z1991 71),Z2841⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4044,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u28 (R u27 Z1327 27) 28),Z2264,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z578 u92 92),Z4129,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1569,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3645⟩,⟨(R u65 Z837 65),Z1777,Z2684,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),Z2043,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z417,Z4077,Z417,Z417⟩,(R u28 Z1389 28),(R u110 Z2309 110),(R u126 Z3305 126)⟩,⟨⟨(R u6 Z647 6),(R Z4148 u53 53),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1633,(R u121 Z2525 121),Z3716⟩,⟨Z886,(R (R Z1825 u44 44) u52 52),Z2729,Z3915⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4007,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1172,Z2117,(R u121 Z2942 121)⟩,⟨⟨Z466,Z4094,Z466,Z466⟩,(R Z1477 u125 125),Z2382,Z3341⟩,⟨(R u71 Z720 71),(R u65 Z1684 65),(R Z2588 u122 122),Z3778⟩,⟨Z937,Z1849,Z2780,Z3933⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4026,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1251 121),Z2211,(R (R u61 (R Z3129 u53 53) 61) u62 62)⟩,⟨⟨(R Z526 u91 91),Z4112,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u126 Z1520 126),Z2416,Z3472⟩,⟨Z777,Z1741,Z2639,Z3831⟩,⟨(R Z1002 u92 92),(R u6 Z1918 6),Z2802,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3977,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1086 70),(R u71 Z1999 71),Z2846⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4050,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u28 (R u27 Z1377 27) 28),Z2268,(R u126 Z3292 126)⟩,⟨⟨Z609,Z4134,Z609,Z609⟩,(R Z1581 u91 91),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3656⟩,⟨Z854,Z1784,Z2688,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3995,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1139 71),Z2061,Z2886⟩,⟨⟨Z431,Z4081,Z431,Z431⟩,(R u28 Z1393 28),(R u110 Z2356 110),Z3309⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z4153 u53 53),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1637,(R u121 Z2532 121),Z3722⟩,⟨Z895,Z1834,Z2738,Z3920⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4013,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1184,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3052⟩,⟨⟨Z473,Z4098,Z473,Z473⟩,(R Z1505 u62 62),Z2387,Z3372⟩,⟨(R u71 Z727 71),Z1698,(R Z2593 u122 122),Z3786⟩,⟨(R Z950 u91 91),Z1879,(R u126 Z2784 126),Z3941⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4031,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1263 u91 91),(R Z2220 u123 123),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z554,Z4116,Z554,Z554⟩,(R u126 Z1526 126),Z2421,Z3546⟩,⟨Z790,Z1746,(R Z2645 u123 123),Z3860⟩,⟨Z1034,(R u110 (R u70 Z1940 70) 110),Z2813,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3981,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),(R u71 Z2004 71),Z2853⟩,⟨⟨(R u65 Z399 65),Z4054,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 (R u27 Z1381 27) 28),Z2272,Z3296⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,Z1595,(R u110 Z2474 110),Z3689⟩,⟨Z872,Z1795,Z2692,Z3904⟩⟩,⟨⟨⟨Z162,Z3999,Z162,Z162⟩,(R u71 Z1148 71),(R u121 Z2098 121),Z2899⟩,⟨⟨Z448,(R Z4085 u53 53),Z448,Z448⟩,Z1455,(R u126 (R u110 Z2363 110) 126),Z3319⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4158 u53 53),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u1 Z1644 1),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3758⟩,⟨Z905,Z1839,(R Z2747 u125 125),Z3925⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4018,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1200,(R u110 Z2161 110),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u27 Z490 27),Z4103,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u126 Z1511 126),Z2392,Z3378⟩,⟨Z735,Z1715,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3792⟩,⟨Z981,Z1889,(R u126 Z2788 126),Z3945⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4036,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1301,Z2252,(R u61 Z3227 61)⟩,⟨⟨Z562,Z4120,Z562,Z562⟩,(R u27 Z1541 27),Z2427,Z3570⟩,⟨(R u65 Z821 65),Z1754,Z2676,Z3864⟩,⟨Z1041,(R u110 (R u70 Z1949 70) 110),Z2824,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),(R u7 Z1977 7),Z2836⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4041,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1319 u92 92) u122 122),Z2259,Z3257⟩,⟨⟨Z575,Z4126,Z575,Z575⟩,Z1562,Z2433,Z3620⟩,⟨(R u65 Z832 65),Z1773,Z2681,Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3988,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),Z2028,Z2858⟩,⟨⟨(R u65 Z409 65),Z4059,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u28 Z1386 28),(R u110 Z2304 110),(R u126 Z3302 126)⟩,⟨⟨(R Z628 u69 69),Z4144,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1623,(R u121 Z2519 121),Z3712⟩,⟨Z880,(R Z1821 u44 44),Z2697,Z3912⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4004,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1156 71),(R u121 Z2107 121),Z2909⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,Z1468,(R u126 (R u110 Z2372 110) 126),Z3335⟩,⟨⟨(R u7 Z703 7),Z4166,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1679 65),Z2579,Z3763⟩,⟨Z925,Z1846,Z2753,(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4023,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1213,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z513,(R Z4108 u53 53),Z513,Z513⟩,(R u126 Z1517 126),Z2411,Z3386⟩,⟨Z758,Z1730,Z2630,Z3828⟩,⟨(R Z998 u92 92),(R Z1901 u69 69),(R u126 Z2794 126),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),(R u71 Z1993 71),Z2843⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4045,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 (R u27 Z1328 27) 28),Z2265,(R Z3261 u125 125)⟩,⟨⟨(R Z579 u92 92),Z4131,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1570,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3652⟩,⟨Z840,Z1778,Z2685,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3992,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),Z2049,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z421,Z4078,Z421,Z421⟩,(R u28 Z1390 28),(R u110 Z2311 110),(R u126 Z3306 126)⟩,⟨⟨(R u70 Z661 70),Z4149,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1634 u92 92),(R u121 Z2528 121),Z3718⟩,⟨Z889,Z1828,Z2730,Z3916⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4008,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1176,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z468,Z4095,Z468,Z468⟩,(R Z1478 u125 125),Z2383,Z3351⟩,⟨(R u71 Z721 71),(R u65 Z1685 65),(R Z2589 u122 122),Z3780⟩,⟨(R Z945 u91 91),Z1850,(R u126 Z2781 126),Z3934⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4027 u53 53),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1252 121),Z2214,(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨Z527,Z4113,Z527,Z527⟩,(R u126 Z1522 126),Z2418,Z3486⟩,⟨Z784,Z1742,(R Z2641 u123 123),Z3854⟩,⟨(R Z1003 u92 92),(R u6 Z1924 6),Z2806,Z3956⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,(R u70 Z1089 70),(R u71 Z2000 71),Z2847⟩,⟨⟨Z368,Z4051,Z368,Z368⟩,(R u28 (R u27 Z1378 27) 28),Z2269,(R u126 Z3293 126)⟩,⟨⟨Z610,(R Z4135 u53 53),Z610,Z610⟩,(R Z1585 u91 91),(R u110 Z2462 110),Z3658⟩,⟨Z860,Z1786,Z2689,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3996,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1142 71),Z2063,Z2890⟩,⟨⟨Z434,Z4082,Z434,Z434⟩,(R u28 Z1394 28),(R u126 (R u110 Z2358 110) 126),Z3315⟩,⟨⟨(R u70 Z670 70),Z4154,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1638 u92 92),Z2537,Z3724⟩,⟨Z896,Z1835,Z2739,Z3921⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4014,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1190,(R u110 Z2150 110),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z474,Z4099,Z474,Z474⟩,Z1508,Z2388,Z3373⟩,⟨(R u71 Z729 71),Z1701,Z2594,Z3787⟩,⟨Z951,Z1881,Z2785,Z3942⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4032,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1269,(R Z2221 u123 123),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z555,Z4117,Z555,Z555⟩,Z1528,Z2422,Z3547⟩,⟨Z791,Z1748,(R Z2646 u123 123),Z3861⟩,⟨Z1035,(R u70 Z1941 70),Z2814,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3982,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),Z2005,Z2854⟩,⟨⟨(R u65 Z402 65),Z4055,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u28 (R u27 Z1382 27) 28),Z2275,Z3297⟩,⟨⟨Z619,Z4140,Z619,Z619⟩,Z1601,(R u110 Z2477 110),Z3696⟩,⟨Z873,Z1797,Z2693,Z3906⟩⟩,⟨⟨⟨Z187,Z4000,Z187,Z187⟩,(R u71 Z1150 71),(R u121 Z2100 121),Z2902⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,Z1456,(R u126 (R u110 Z2365 110) 126),Z3320⟩,⟨⟨(R u110 (R u70 Z679 70) 110),(R Z4159 u53 53),(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u65 Z1670 65),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3759⟩,⟨(R u27 Z907 27),Z1841,(R Z2748 u125 125),Z3926⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4019,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1202,(R Z2167 u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u27 Z493 27),Z4104,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1512,Z2394,Z3380⟩,⟨Z739,Z1720,(R (R Z2619 u52 52) u59 59),Z3823⟩,⟨Z984,Z1890,(R u126 Z2790 126),Z3946⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4037,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1303,Z2253,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z564,Z4122,Z564,Z564⟩,Z1543,Z2429,Z3572⟩,⟨(R u65 Z824 65),Z1760,Z2677,Z3866⟩,⟨Z1043,(R u70 Z1950 70),(R Z2832 u53 53),Z3964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173072 ok2173072)
