import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2464014 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12482723857) (lf 548869) (lf 548869)) (lf 16040583343) (lf 6510223439) (lf 2072701)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 105015911211163) (lf 53332555816989) (lf 3522845)) (node (lf 1318945) (lf 6644359235) (lf 8302034753247350751392) (lf 3473749)) (node (lf 128104984289447) (lf 58829979623499) (lf 7315742797) (lf 3219847))) (node (node (node (lf 303109) (lf 983057) (lf 303109) (lf 303109)) (lf 3959840803) (lf 1744981) (lf 210015244632126)) (node (node (lf 2214764553) (lf 128657893703776) (lf 2214764553) (lf 2214764553)) (lf 4094074925) (lf 123709890978005) (lf 3260715)) (node (lf 11476967587) (lf 55531042086981) (lf 59930162520133) (lf 3408225)) (node (lf 102815948431523) (lf 981897982156300482) (lf 130307900350637) (lf 1187845))) (node (node (node (lf 630813) (lf 11275321384) (lf 630813) (lf 630813)) (lf 103366442524820) (lf 118761551593620) (lf 3350935)) (node (node (lf 837756402579759250) (lf 16912449656) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135011022429913260) (lf 8265136760400524181660) (lf 3309887)) (node (lf 125905424130211) (lf 8412670172895966150788) (lf 129757741613220) (lf 3457383)) (node (lf 7315267629) (lf 14832738507) (lf 7449927727) (lf 15033475168))) (node (node (node (lf 1433735) (lf 125356808634426) (lf 1433735) (lf 1433735)) (lf 991289) (lf 12765570287955625000986) (lf 3326221)) (node (lf 10537361557) (lf 4228325425) (lf 122610177917086) (lf 3375433)) (node (lf 1324114368627269666) (lf 44535120453701) (lf 13355938164705535475786) (lf 3457393)) (node (lf 4228259887) (lf 6375989319) (lf 202317522370640) (lf 12080701492)))) (node (node (node (node (lf 1335429) (lf 14227767313) (lf 1335429) (lf 1335429)) (lf 3288719401) (lf 101553310987325458780586000) (lf 208915598639164)) (node (node (lf 46732801187861) (lf 14228062292) (lf 46732801187861) (lf 46732801187861)) (lf 103366643761306) (lf 68725718605901) (lf 3309861)) (node (lf 794657) (lf 13624713411) (lf 9445746396616225063072) (lf 3424599)) (node (lf 6789194545579406164104) (lf 12175256455500821782594) (lf 59930565189677) (lf 3441021))) (node (node (node (lf 1351813) (lf 1032209) (lf 1351813) (lf 1351813)) (lf 33538661834789) (lf 51132995510293) (lf 1720444884026638398)) (node (node (lf 155035032059931) (lf 15301656676) (lf 155035032059931) (lf 155035032059931)) (lf 8389107741) (lf 121510733455565) (lf 3277107)) (node (lf 29139809902627) (lf 117111478853827) (lf 1603340847750594628) (lf 3514795)) (node (lf 129204361715875) (lf 5436448843) (lf 139104127590573) (lf 11275378728))) (node (node (node (lf 1679505) (lf 119858847760436) (lf 1679505) (lf 1679505)) (lf 1515687) (lf 680007) (lf 3514795)) (node (lf 2214830107) (lf 1564735) (lf 69825498701915) (lf 3440961)) (node (lf 99517413531813) (lf 4899528771) (lf 1612349146651181094) (lf 3391851)) (node (lf 11611234469) (lf 14832738501) (lf 61030076833871) (lf 1089638))) (node (node (node (lf 1695919) (lf 138550948364346) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 122610379350171) (lf 3260687)) (node (lf 12684894365) (lf 1441185969646010416) (lf 53332689952801) (lf 3162443)) (node (lf 11745419427) (lf 1477224663142154248) (lf 13355938164155175485482) (lf 3391859)) (node (lf 7449468971) (lf 14027448523) (lf 202317522141232) (lf 14630838362)))) (node (node (node (node (lf 1597575) (lf 15033171985) (lf 1597575) (lf 1597575)) (lf 401453) (lf 941365585509941392) (lf 141304224522429)) (node (node (lf 117110136348821) (lf 125358956118106) (lf 117110136348821) (lf 117110136348821)) (lf 4094124077) (lf 53332555767837) (lf 3227943)) (node (lf 2885984291) (lf 46734143692867) (lf 6778806307) (lf 3391835)) (node (lf 32438747504683) (lf 129206509478091) (lf 7315693613) (lf 3359103))) (node (node (node (lf 1630343) (lf 116559507521576) (lf 1630343) (lf 1630343)) (lf 11363464596172608782356) (lf 12544200348022960848916) (lf 3162371)) (node (node (lf 120407194837147) (lf 15301853284) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665325) (lf 139103053766813) (lf 3506485)) (node (lf 55528357437477) (lf 125908377182403) (lf 1603340847750348836) (lf 3375461)) (node (lf 1053937981860438178) (lf 5436448837) (lf 1135037413930401964) (lf 12483338298))) (node (node (node (lf 1679533) (lf 128654940913716) (lf 1679533) (lf 1679533)) (lf 3825639465) (lf 15034163412) (lf 3211529)) (node (lf 2214830101) (lf 69823216705583) (lf 6376087631) (lf 3490115)) (node (lf 6641602578041397330052) (lf 6912811079) (lf 15638233288) (lf 3195245)) (node (lf 15906250925) (lf 1695823) (lf 69826438291503) (lf 1089656))) (node (node (node (lf 270353) (lf 123158724870216) (lf 270353) (lf 270353)) (lf 34638576115755) (lf 122060556427418) (lf 3424537)) (node (lf 8117414157133615939732) (lf 1441184869865881632) (lf 1585320401323032608) (lf 3457359)) (node (lf 22542605918217) (lf 128107668906181) (lf 130857723322570) (lf 3375481)) (node (lf 91277957943850287122169894) (lf 16040714443) (lf 679987) (lf 15704580202)))) (node (node (node (node (lf 873787397950718084) (lf 835601) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318457376912) (lf 5704933443) (lf 1153060608667254972)) (node (node (lf 172041) (lf 138553095848026) (lf 172041) (lf 172041)) (lf 33539064504349) (lf 68725718556701) (lf 3457321)) (node (lf 3422871587) (lf 55531042021443) (lf 7181459523) (lf 3211615)) (node (lf 10994520702001000833058) (lf 120410416439491) (lf 68726792429613) (lf 3473791))) (node (node (node (lf 900799099506311300) (lf 11275124776) (lf 900799099506311300) (lf 900799099506311300)) (lf 103916265447589) (lf 119311307415701) (lf 3227907)) (node (node (lf 102815008776339) (lf 1032294) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 139103322218701) (lf 3440955)) (node (lf 88255274378863047984037892) (lf 125908377247941) (lf 130307497435301) (lf 3506533)) (node (lf 4094009387) (lf 7315497029) (lf 7449960527) (lf 14228168788))) (node (node (node (lf 1302673) (lf 109963645616186) (lf 1302673) (lf 1302673)) (lf 66524279119913) (lf 52233044189259) (lf 3195149)) (node (lf 6241361941) (lf 105015844126878) (lf 12913288357932669026382) (lf 3342661)) (node (lf 56627600613411) (lf 113812943986883) (lf 1925227) (lf 3342703)) (node (lf 8707709976289488486564) (lf 7449747535) (lf 16040706222) (lf 1089662))) (node (node (node (lf 1450129) (lf 13422755912) (lf 1450129) (lf 1450129)) (lf 11584834534455803985946) (lf 1810525) (lf 3195163)) (node (lf 12819095707) (lf 5570601027) (lf 141302345490641) (lf 3342673)) (node (lf 10920724715757726105608) (lf 8560262138234951729288) (lf 130857655943338) (lf 3473785)) (node (lf 12819226795) (lf 8781650092566125297862) (lf 25233924152) (lf 11274616849))))) (node (node (node (node (node (lf 548899) (lf 12483436602) (lf 548899) (lf 548899)) (lf 8781505959783715651750) (lf 5436448841) (lf 68726792364093)) (node (node (lf 3557007381) (lf 125358553464916) (lf 3557007381) (lf 3557007381)) (lf 104466222637226) (lf 51133398294605) (lf 3178789)) (node (lf 270365) (lf 6644392003) (lf 9445746397716005191840) (lf 3490133)) (node (lf 128104984289445) (lf 50033081278531) (lf 7315742765) (lf 3375485))) (node (node (node (lf 565253) (lf 1187960) (lf 565253) (lf 565253)) (lf 1378133375302656034) (lf 51132995625029) (lf 210015244501054)) (node (node (lf 1261038684136964104) (lf 15033368672) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 4094074909) (lf 123709890977997) (lf 3309867)) (node (lf 11476983971) (lf 97926090784102505085681668) (lf 59930162520101) (lf 3440993)) (node (lf 129204227498147) (lf 1053955576194228418) (lf 139104127639757) (lf 1089553))) (node (node (node (lf 630829) (lf 102266661453876) (lf 630829) (lf 630829)) (lf 101167217803412) (lf 120960574849172) (lf 3416479)) (node (node (lf 981871590655615122) (lf 1032312) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022429913244) (lf 9298167940976408625308) (lf 3350935)) (node (lf 99517413499043) (lf 8412670172896167501956) (lf 1062977070777794724) (lf 3506535)) (node (lf 4094009381) (lf 15906480331) (lf 8523735119) (lf 15301640197))) (node (node (node (lf 1695879) (lf 12483084346) (lf 1695879) (lf 1695879)) (lf 8120639529) (lf 12765561280206010400794) (lf 3162383)) (node (lf 12684861595) (lf 4228325409) (lf 1843297) (lf 3424585)) (node (lf 96218610196643) (lf 44535120437257) (lf 13355938164705535475754) (lf 3482023)) (node (lf 7449485359) (lf 7449731143) (lf 202317522370608) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 14228267092) (lf 1597573) (lf 1597573)) (lf 401455) (lf 123709085573325) (lf 1711436585126035516)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (lf 104466155389082) (lf 68725718605853) (lf 3326245)) (node (lf 88521290514576) (lf 111063963566275) (lf 6913040483) (lf 3473751)) (node (lf 8560118005452542083208) (lf 12175328513094859710530) (lf 68726792478765) (lf 3473789))) (node (node (node (lf 1613957) (lf 1187966) (lf 1613957) (lf 1613957)) (lf 33538661834773) (lf 1531274456545771588) (lf 2105596)) (node (node (lf 155037179543579) (lf 128658162139236) (lf 155037179543579) (lf 155037179543579)) (lf 68723570810925) (lf 139103053766869) (lf 3375413)) (node (lf 55528088969251) (lf 125907571876035) (lf 1603340847750594596) (lf 3539297)) (node (lf 129205167055019) (lf 5167996997) (lf 1135037413930598604) (lf 12080021509))) (node (node (node (lf 1417349) (lf 123157382692916) (lf 1417349) (lf 1417349)) (lf 1564839) (lf 778311) (lf 3547567)) (node (lf 1946378261) (lf 4228341807) (lf 6510338127) (lf 3522881)) (node (lf 125905692598437) (lf 56629748359235) (lf 1612345298024710182) (lf 3441003)) (node (lf 12684992683) (lf 15906480325) (lf 61030076833839) (lf 15704342533))) (node (node (node (lf 927837191354318982) (lf 12483280954) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638710399027) (lf 121510733373595) (lf 3293455)) (node (lf 12684861589) (lf 1441185969646010400) (lf 1585320401457348688) (lf 3195211)) (node (lf 783718705347707014) (lf 1477224663142137864) (lf 131407546245323) (lf 3424627)) (node (lf 4228243495) (lf 14027448519) (lf 202317387923504) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 15033573472) (lf 1335443) (lf 1335443)) (lf 401449) (lf 1008921229322190992) (lf 140754468831452)) (node (node (lf 810733704834072708) (lf 14630568026) (lf 810733704834072708) (lf 810733704834072708)) (lf 4094124061) (lf 68725987057741) (lf 3309863)) (node (lf 3422855203) (lf 55530236715075) (lf 7181492323) (lf 3195229)) (node (lf 58827831877675) (lf 120410282221763) (lf 8389501005) (lf 3383707))) (node (node (node (lf 4899282953) (lf 119858042454056) (lf 4899282953) (lf 4899282953)) (lf 11363446580124630417428) (lf 1531274456545656852) (lf 3187075)) (node (node (lf 102814874558611) (lf 15704342630) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665309) (lf 123709890928845) (lf 3522869)) (node (lf 55528894308389) (lf 117111747322053) (lf 130307766132933) (lf 3391845)) (node (lf 1417261) (lf 6241787981) (lf 1957999) (lf 13422362629))) (node (node (node (lf 918828892453732484) (lf 12080578612) (lf 918828892453732484) (lf 918828892453732484)) (lf 466997) (lf 14564360392) (lf 3227913)) (node (lf 4093911069) (lf 1432213954964701230) (lf 8523604059) (lf 3178821)) (node (lf 8412490009117514285188) (lf 6912794691) (lf 15638233256) (lf 3309933)) (node (lf 12684992677) (lf 5436465227) (lf 110621361574202983892762670) (lf 16912449541))) (node (node (node (lf 401425) (lf 125357748158536) (lf 401425) (lf 401425)) (lf 34638576115739) (lf 999920078253801626) (lf 3490073)) (node (lf 10805829787) (lf 1597507) (lf 141302345490653) (lf 3178833)) (node (lf 31339370061863) (lf 128106595131529) (lf 130857723322538) (lf 3408249)) (node (lf 11879702695) (lf 14966972615) (lf 203416228479026) (lf 1106040)))) (node (node (node (node (lf 1089541) (lf 1187942) (lf 1089541) (lf 1089541)) (lf 97318323159184) (lf 745555) (lf 139104060407996)) (node (node (lf 466965) (lf 14630764634) (lf 466965) (lf 466965)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3162411)) (node (lf 3422904355) (lf 46734412161093) (lf 7181459491) (lf 3318163)) (node (lf 10994736874783114616866) (lf 129206509461699) (lf 110016824868412175078228012) (lf 3506559))) (node (node (node (lf 237573) (lf 128654135607336) (lf 237573) (lf 237573)) (lf 103916265447573) (lf 121510330671253) (lf 3260675)) (node (node (lf 120407194820755) (lf 15704457322) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 139103322218653) (lf 3522875)) (node (lf 88255274414894044227608580) (lf 7822338331541218279556) (lf 129757943210180) (lf 3359079)) (node (lf 7315234859) (lf 7315628109) (lf 7449960495) (lf 14630469637))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 8120639541) (lf 52233044189211) (lf 3244301)) (node (lf 6241624093) (lf 4228358201) (lf 123710025195727) (lf 3162439)) (node (lf 56628003282983) (lf 109964519030918) (lf 61030211084363) (lf 3375473)) (node (lf 1433647) (lf 5302214727) (lf 7449976913) (lf 1105937))) (node (node (node (lf 1712273) (lf 138551887888456) (lf 1712273) (lf 1712273)) (lf 11584825526706189451290) (lf 53332555817045) (lf 3244315)) (node (lf 14966579355) (lf 6644342851) (lf 141302345441489) (lf 3375445)) (node (lf 10920724719606218145800) (lf 8560262142083443753096) (lf 1941613) (lf 3506553)) (node (lf 16040452267) (lf 1712209) (lf 25233924152) (lf 11275477032))))) (node (node (node (node (node (lf 141841429446660) (lf 13422362641) (lf 141841429446660) (lf 141841429446660)) (lf 1450033) (lf 6510223437) (lf 208915598770268)) (node (node (lf 5704491029) (lf 14227914836) (lf 5704491029) (lf 5704491029)) (lf 104466222637210) (lf 68725718605909) (lf 3195173)) (node (lf 6509830173) (lf 97322144410151951708749891) (lf 9445746397716005126304) (lf 3539285)) (node (lf 128105521160357) (lf 58829979639883) (lf 68726792478821) (lf 3391869))) (node (node (node (lf 1122437) (lf 16912449553) (lf 1122437) (lf 1122437)) (lf 1482805) (lf 51132995624981) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 8389107765) (lf 139103322218715) (lf 3326251)) (node (lf 93469629776035) (lf 97926681079912863791333380) (lf 55531981545509) (lf 3473761)) (node (lf 129205167038635) (lf 1053962173398212802) (lf 139104127639725) (lf 1187973))) (node (node (node (lf 9887797121271134814212) (lf 109963242962996) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103366241058964) (lf 990910679573102740) (lf 3449251)) (node (node (lf 981886983952621714) (lf 16912466044) (lf 981886983952621714) (lf 981886983952621714)) (lf 1135011022429847708) (lf 1826911) (lf 3375425)) (node (lf 125905692565667) (lf 1630279) (lf 61029808365639) (lf 3539303)) (node (lf 7315234853) (lf 14027432133) (lf 8523735087) (lf 15301910628))) (node (node (node (lf 1433759) (lf 128655343566906) (lf 1433759) (lf 1433759)) (lf 12416622761) (lf 12765570287405265141786) (lf 3211535)) (node (lf 14832345243) (lf 4228259873) (lf 53332690051153) (lf 3457353)) (node (lf 11342766243) (lf 1477224663142154308) (lf 13355938164705535279146) (lf 3506545)) (node (lf 3154468903) (lf 7449862223) (lf 1657385143260282928) (lf 13422878792)))) (node (node (node (node (lf 1204359) (lf 14630469649) (lf 1204359) (lf 1204359)) (lf 3288703017) (lf 123709085573321) (lf 141304224653533)) (node (node (lf 117108525670547) (lf 14228111444) (lf 117108525670547) (lf 117108525670547)) (lf 1548349) (lf 53332555767885) (lf 3162407)) (node (lf 1335331) (lf 1613893) (lf 7181475939) (lf 3490135)) (node (lf 8560118009301034107016) (lf 12175328519692063703115) (lf 8389501029) (lf 3506557))) (node (node (node (lf 1122439) (lf 98967321215016) (lf 1122439) (lf 1122439)) (lf 29140480991253) (lf 1531274456545771540) (lf 17249042656)) (node (node (lf 155037179789339) (lf 15301804132) (lf 155037179789339) (lf 155037179789339)) (lf 68723570810909) (lf 121510733455517) (lf 3391797)) (node (lf 55528894275619) (lf 117111747289283) (lf 1603336999258325028) (lf 3195235)) (node (lf 129205167022243) (lf 6241755211) (lf 1135037413930598572) (lf 12080685108))) (node (node (node (lf 1417373) (lf 125356405981236) (lf 1417373) (lf 1417373)) (lf 12752191654) (lf 188022797254726) (lf 3383707)) (node (lf 4093878299) (lf 8523341883) (lf 8523620447) (lf 3547567)) (node (lf 125906229469349) (lf 5302198343) (lf 1612349146650951718) (lf 3457387)) (node (lf 15906218155) (lf 15906611405) (lf 69826438324303) (lf 15704563818))) (node (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 34638710399003) (lf 122610245001371) (lf 3326223)) (node (lf 14832345237) (lf 1441185969645944864) (lf 1585320401457348640) (lf 3244363)) (node (lf 1384489) (lf 128106595147973) (lf 131407546245291) (lf 3473779)) (node (lf 7449468967) (lf 14966989007) (lf 811091) (lf 15301927012)))) (node (node (node (node (lf 1597587) (lf 15301640209) (lf 1597587) (lf 1597587)) (lf 97318524526761) (lf 696403) (lf 140754468831420)) (node (node (lf 954848892909928580) (lf 128657491050586) (lf 954848892909928580) (lf 954848892909928580)) (lf 8389107771) (lf 68725987057693) (lf 3408169)) (node (lf 6644080675) (lf 46734412128323) (lf 6913024067) (lf 3277149)) (node (lf 58827831894059) (lf 129206375243971) (lf 8389500973) (lf 3408255))) (node (node (node (lf 9740205152083120300036) (lf 123156577386536) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11363464594523139899412) (lf 121510599237829) (lf 3195139)) (node (node (lf 120407060603027) (lf 983142) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 139103322218709) (lf 3359035)) (node (lf 55528894341157) (lf 125907840344261) (lf 130307766132901) (lf 3424613)) (node (lf 3288703019) (lf 7315529805) (lf 7449960551) (lf 13422862408))) (node (node (node (lf 647215) (lf 138550545711156) (lf 647215) (lf 647215)) (lf 8120639541) (lf 15034163400) (lf 3326217)) (node (lf 6241394717) (lf 12819325103) (lf 69825364451407) (lf 3195205)) (node (lf 8412526040113556504708) (lf 6912860231) (lf 128108407095464) (lf 3342701)) (node (lf 15906218149) (lf 5436465223) (lf 16040935630) (lf 16912523388))) (node (node (node (lf 663569) (lf 13422608456) (lf 663569) (lf 663569)) (lf 11584834534455804051498) (lf 120960977551514) (lf 3522841)) (node (lf 12819112095) (lf 4765294659) (lf 141302345490649) (lf 3211601)) (node (lf 26940786647049) (lf 7969930299079227113608) (lf 1071986469458493610) (lf 3424633)) (node (lf 12819243183) (lf 16040714439) (lf 3080313) (lf 16912539772)))) (node (node (node (node (lf 73733) (lf 15704342545) (lf 73733) (lf 73733)) (lf 3959857203) (lf 680003) (lf 69826438225983)) (node (node (lf 270345) (lf 125359358771296) (lf 270345) (lf 270345)) (lf 68723570860077) (lf 105181121531399715726917660) (lf 3195179)) (node (lf 6644129827) (lf 55530505183301) (lf 106993846205060452603936802) (lf 3342687)) (node (lf 102816082665643) (lf 129207314800843) (lf 139104127639781) (lf 3539327))) (node (node (node (lf 368645) (lf 11275272232) (lf 368645) (lf 368645)) (lf 103915996881045) (lf 120960776315076) (lf 3293443)) (node (node (lf 120409073901723) (lf 138554169589866) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 139103053717709) (lf 3277117)) (node (lf 95119098552483) (lf 8412634141899923931268) (lf 129757943210148) (lf 3408231)) (node (lf 3288703013) (lf 14027432139) (lf 8523735143) (lf 14630821978))) (node (node (node (lf 1695889) (lf 119859250413626) (lf 1695889) (lf 1695889)) (lf 466985) (lf 51133398278171) (lf 3260685)) (node (lf 85837127663781805736280084) (lf 4228358193) (lf 123710025195679) (lf 3227975)) (node (lf 56628003266595) (lf 113263121064070) (lf 59930565173291) (lf 3408241)) (node (lf 3288719403) (lf 6375989323) (lf 7449976881) (lf 1187975))) (node (node (node (lf 10403094675) (lf 13422805064) (lf 10403094675) (lf 10403094675)) (lf 105016045559963) (lf 53332555817037) (lf 3277083)) (node (lf 14966841503) (lf 5033746499) (lf 141302345441441) (lf 3391829)) (node (lf 10920724719606218129416) (lf 1663051) (lf 7315742821) (lf 3539321)) (node (lf 12819226791) (lf 5436465229) (lf 25233924152) (lf 12080021521))))) (node (node (node (node (node (lf 1204357) (lf 13422960712) (lf 1204357) (lf 1204357)) (lf 3288719401) (lf 6510223433) (lf 208915598770236)) (node (node (lf 5704687637) (lf 128657088397396) (lf 5704687637) (lf 5704687637)) (lf 855787295844155546) (lf 51133398294557) (lf 3227941)) (node (lf 6509830173) (lf 13356277955) (lf 9445746397715736690848) (lf 3359063)) (node (lf 128104447385737) (lf 58829979607107) (lf 59930565189709) (lf 3416479))) (node (node (node (lf 1220741) (lf 16912621692) (lf 1220741) (lf 1220741)) (lf 31339638579237) (lf 46734814781461) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 15033417824) (lf 50031738724379) (lf 50031738724379)) (lf 8389107757) (lf 123709890977949) (lf 3440943)) (node (lf 1351717) (lf 112713432342723) (lf 59930162274341) (lf 3490145)) (node (lf 102816082649251) (lf 1679437) (lf 139104127590605) (lf 11274616837))) (node (node (node (lf 1417361) (lf 116560312827956) (lf 1417361) (lf 1417361)) (lf 1564857) (lf 6376022087) (lf 3482023)) (node (lf 1286173) (lf 1135011022027194524) (lf 6510338139) (lf 3408193)) (node (lf 125906229436579) (lf 43435608825923) (lf 1612349146651181126) (lf 3359083)) (node (lf 7315365933) (lf 15906513101) (lf 69826438324327) (lf 835589))) (node (node (node (lf 1695903) (lf 12483231802) (lf 1695903) (lf 1695903)) (lf 12416614568) (lf 122610379350219) (lf 3244303)) (node (lf 10805813397) (lf 4094107681) (lf 53332690051105) (lf 3490121)) (node (lf 11745435815) (lf 1477220814650114056) (lf 13355929156955920744490) (lf 3359091)) (node (lf 4228243499) (lf 100949364644900102929465414) (lf 1657385143260282928) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 14630920282) (lf 1335431) (lf 1335431)) (lf 3288703017) (lf 123709085556937) (lf 141304224653501)) (node (node (lf 117110136283283) (lf 123159932829786) (lf 117110136283283) (lf 117110136283283)) (lf 4094124085) (lf 68725987057749) (lf 3211559)) (node (lf 2617548835) (lf 42336097181763) (lf 6778806339) (lf 3359067)) (node (lf 1400875) (lf 120410416455883) (lf 7315693645) (lf 3539325))) (node (node (node (lf 1368199) (lf 102265856147496) (lf 1368199) (lf 1368199)) (lf 11363464596172608782372) (lf 1531270608053633044) (lf 2105568)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 95509714816837451367415836) (lf 139103053766861) (lf 3424565)) (node (lf 29140078370853) (lf 125907840311491) (lf 13134568224772871192612) (lf 3309923)) (node (lf 837765199746654370) (lf 7315497035) (lf 1067481769849749676) (lf 12482723845))) (node (node (node (lf 1679517) (lf 12080431156) (lf 1679517) (lf 1679517)) (lf 1515577) (lf 123709622493385) (lf 3178761)) (node (lf 6241361947) (lf 8523341871) (lf 69825498701903) (lf 3391811)) (node (lf 125906229502117) (lf 56630151028807) (lf 128108474212521) (lf 3539307)) (node (lf 12685025453) (lf 8707854109071898132676) (lf 69826438291535) (lf 983045))) (node (node (node (lf 139273) (lf 119860189937736) (lf 139273) (lf 139273)) (lf 33539064487979) (lf 122060556427466) (lf 3408153)) (node (lf 14832607389) (lf 1441185969377509408) (lf 1585320401457250336) (lf 3342667)) (node (lf 26940786663461) (lf 128107132035269) (lf 130307900137643) (lf 3252619)) (node (lf 7449600047) (lf 14966972619) (lf 811059) (lf 1106022)))) (node (node (node (node (lf 1597603) (lf 15302008932) (lf 1597603) (lf 1597603)) (lf 97318457409680) (lf 6107603027) (lf 140754468700348)) (node (node (lf 270357) (lf 14630715482) (lf 270357) (lf 270357)) (lf 33539064504365) (lf 68725718556749) (lf 3424553)) (node (lf 2886000675) (lf 55530505150531) (lf 6913024035) (lf 3342685)) (node (lf 58827831861283) (lf 129207314784459) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 756683911430455428) (lf 125355600674856) (lf 756683911430455428) (lf 756683911430455428)) (lf 11363464596172608667668) (lf 121510599237781) (lf 3219847)) (node (node (lf 120409073885339) (lf 16912449638) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 123709890928797) (lf 3391803)) (node (lf 88253503491431971867082756) (lf 125908377215173) (lf 128108474179749) (lf 3457381)) (node (lf 3020251173) (lf 6241755205) (lf 8523735147) (lf 14227767301))) (node (node (node (lf 148439304618000) (lf 12080627764) (lf 148439304618000) (lf 148439304618000)) (lf 3825639465) (lf 1794139) (lf 3178765)) (node (lf 4093878293) (lf 12819325087) (lf 8523604047) (lf 3227973)) (node (lf 1368103) (lf 12027736546106405347394) (lf 15638003880) (lf 3285391)) (node (lf 15906349229) (lf 6376005711) (lf 16040935598) (lf 1032197))) (node (node (node (lf 1319057) (lf 128656283091016) (lf 1319057) (lf 1319057)) (lf 11584834534455804051482) (lf 122060489179290) (lf 3162395)) (node (lf 14966595743) (lf 5033730115) (lf 123710025179297) (lf 3244369)) (node (lf 10920724719606218145828) (lf 8560226109437932765320) (lf 129758144315562) (lf 3449251)) (node (lf 11745452199) (lf 16040845519) (lf 25233924152) (lf 1106046)))) (node (node (node (node (lf 172037) (lf 15704662122) (lf 172037) (lf 172037)) (lf 3557187619) (lf 6107586627) (lf 210015244632158)) (node (node (lf 466977) (lf 15033221216) (lf 466977) (lf 466977)) (lf 68723570860061) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 11208532131) (lf 55531042054213) (lf 1876069) (lf 3375457)) (node (lf 129204361732267) (lf 129207314768067) (lf 130307900350669) (lf 1105925))) (node (node (node (lf 368669) (lf 138549740404776) (lf 368669) (lf 368669)) (lf 103366442524836) (lf 120960776315028) (lf 3326211)) (node (node (lf 120409073868947) (lf 15704506474) (lf 120409073868947) (lf 120409073868947)) (lf 851282596235411612) (lf 139103053717661) (lf 3277119)) (node (lf 99517145063587) (lf 8412670170696942895236) (lf 127558718357668) (lf 3424615)) (node (lf 4094042157) (lf 13758980293) (lf 7449927759) (lf 15033171973))) (node (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 8120639529) (lf 12765570287955625001034) (lf 3293453)) (node (lf 10805813403) (lf 4228358177) (lf 123160269275294) (lf 3342663)) (node (lf 1324083581899038754) (lf 1646665) (lf 61030076801099) (lf 3441009)) (node (lf 3288719399) (lf 7449731147) (lf 7315529777) (lf 11275395112))) (node (node (node (lf 10335977619) (lf 119860995244116) (lf 10335977619) (lf 10335977619)) (lf 103916399583387) (lf 68725987057755) (lf 3490077)) (node (lf 999903581619609754) (lf 5570617411) (lf 9445746397716005191888) (lf 3424597)) (node (lf 128104447402149) (lf 50032947060803) (lf 8389501035) (lf 3187075)) (node (lf 16040452263) (lf 5436465225) (lf 25233924152) (lf 12080783412))))))
set_option maxRecDepth 524288 in
private def p2464014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200a52dc351080e1134383864d0e3e13aa52cc6fd0c861c842764a5784c204242fc84ed135726ac3ba4a558c861c84529c10909d92946522896992d21bf2527c2130bc5293620a842a949716dc30f4a498592188a319c6330cc6015a466c5f3119a17ea399c5f90ee6190c399852a948f1434295496d859a25b2522c4150859290e49382369483279c295473794160c7c39b46cb8f3a0bac325c64b0d9528fe2e38546947b16dc3104a3b8b6e284a51cc16f0bc528de20385e093eb101c2f5464593ea191251ac5c70a9128ce13185fe946311e42214a2f84260bc2516c4c508dd28ae23c830d088528a62bd861a944f161430345878a1a161c1908528944b020412146458c8a206a478c50d0c6f15f429446358c6e0c6431a46a591e2015a320c6a5071219043774645903e14342be85b50c89288e4e583648c8b1ccc29488230bea1dc4326873b0a92043c3d085f50ee21dd432686450e761d7c2a485470bc2178c17a83d51432077c03688d2944315a42b183af07112386470873a943f020c118497b810e25ea50ec15f14371a3c50cc6370c69285e12a8a15843a0a3c1174a13899a187a32bc657008928464688774941f1054506c0870859282e18f852894130b241414a078e6e14a2502c3510899280e4fa86fc93ff27fc3bd4a018f1a27fe4b0842c93fb0a9430449fb8afe27e630289f78f0a27d632189f38ee617d20cbc193032e118422f80a7070e0e044744625859a1892374c77f0dd10b0e18483bf06810b06161804d058127c648683a093df0f2419d49ed87920d0247bc03301451ab625888f68d2b1a5435649eb8bf627844c049e984aa17ea4f3c90b0be927963cb89e3932e17d2372c7630dc927864ae877293bf074c02949dd8c9a1c1c22649db8c0a27664a8878292d719343c889b28d2b1e1c34a493392661132384c7770e11252e3c987069273248c39846bf8d7e1f1a324c7cf04c2192235fc9c10f8519ce33487570d7d19263e387d70f9e008400f801d12721eac2fc87710ee61dec32686430c921e443568673046e028c16f896e92731f5c3e787c70f42007c00e801b0bf21dcc3bd86430c921bf4339898101461edc08487bf12961f0c49c89d90fa612d44b549d98bf2276408087750c8a1d7c3b986430f0a1dc432687910c1211e42de89590c3e0b9426285e907f6141249cc7cf0f8e252c3e187d713b61f4c49c87a712b209940a682cd047e0ad43d749db8c0218aa4ecc2df13a5275e28989d586a2151a4e9c5f50ee219343c8896e9273098449c49d1842605f24d1c3d7134519b602b86410cd9273e14d8276939b101c27749cb8e761e4c37049c98dfa1e1c39049c78be210ba4e2c5cf0c3d1a5e3bb86969387254439849c1804600844a349bf866e14ea467c8cf0d5d26f62de89bb8a16151a4dcc50b0a9526de4c087b6936b142c2de85489367133431149b192a21c7a4d7c9a10cdd26b60fe806a9357191439148fb91f61e424d4c3450a8d269e4d086c6934b133c27789a387b2187a4d0c7870d59267e3c38732933b1ca4339499b866610f24ccc5f7132f19143ba46778efe19da4cac7750eee1b224c9c057015619944c8c7810cf1263e2c6891c931b261c355498b889a0f8c30f49898b86187a4c3c64d0f22188a4c2c2b50509260e11e85409303008c00f897a92ff144c3bc89070a9125f619c805292f710542174699852a1822323c6470d3125ae30b861305760af44b54979865a10f24bbc5a900a525d630489738ee625c63c387849253008c00f892892df16f4310496d8992188a4a2c9450d3125ae2d3805292d3190c3b985f892cf0e7c23b4965894211c2359c64b0d65258e2fd87730f0e1ab411949618c921c0a39bc42f0e6e1d8c380495f8e521ac24aec7870df9256e4a886e092b316f44abc5ff12ab18844a9c77112a31e4c3c8494b8a16252a4a7c547129b248c3b8494b80460084296890b0bf525263ba87770ebd251e285852c928b1d8c3bc493f927e1e42348c76f0d21250e010801f043a08ca4a0c2750d6b193435a493980420074109817d0d32191c49c493f8c9a24f63b885fa9277170c31049398ef217ea373c6490dcd24de2ce8614926b0d5422683e50a8d24ce38487770f2d24c633386dd8ede1b72497c41b09a224b61aa844c925711e422f4929882e10ba493c5fb1213242435646a18cfa1d5c3504925843a0a6c11749238f261cea490c3c900a5247e18f852c923b142c295491b8b261654022490d8782243248cc1dd0331245e17b83ab07120c94374877f0da52456286857d0ac5244e3c187478f261d1a488c3c3039a014a487c5b5113d24361e1861292171ccc484c7870ee5241e3b1874091ab23540024905824e1502481c0bf08e1240618c852891ff191c39b48fd825a239a31ac635000923ee32686fa91f3021c11848e7800a04d447348f7895e014a47ac2b911b523ce2b9857903ae0f0c02948f18cca23be02286370cb123b62da854891d718cc318800491d30014473c0450c621dfc32b48e5800a1bcc3bf863091c7015c20488dd91ba198a470c64d11bf1dc42fa48dd8efe1bca46dc5a50b46014a46cc58d11af0a94303435986b20e6418548d580ae18d43c0866491a7199402b48d18c0a233e3228788919b1d9c3c9877091970c242b848c984c217e2463c02700fa0384060805900a5) (ReplayFast.packedGroup 6 0x1f24396471b8f8a1ca2389c7a90e351c463d887128e1f1ef4388470d8f4a1c3a361c7a30e1901ae00d86c2805b00940164039804a00e201ac06f00690046008806a801f003c035400d801a01aa00cc7e700311dae3fa80188ed31fac00c47678fe600623b1c7f700311d5e3f880188ea31f9400c472f8fc20062396c7ef00311ca63f680188e371f7c00c47138fc60062388c7e900311c3e3ee80188e1b1f6c00c406180c2006202fc05f003100be01780188d871e7c00c406380c60062022c6c30089001636180048d171b0c34546558d86195202bc71b00ad18f638d863c8cbb1d5c32e463f8eae18fa31dc7570c7518e63b786388d0f1dbc34346538ede194a28ec7810a391bc63c087508dd71e0438946d18f021baa34ec7810d391a163c086848d371dfc34d468d8efe1a322f9c7770be51b3e3c38768860b1e1c18246cd8f0e1c4235bc7870d6d1a063c986808d771e4c38740dd8d9a0372354c6cd0d7519d636686748cd31ca433446618e521982353c7290e190f9e3b183e68be71dac2f946818ece17ca33fc76d0be51476396851c8cd71cbc28e43e78de20f9a182c6cf060919a6368830484471aa411141f18d4e07c206ec68101b9198633f80dc80af19ac02b465d8cd2015a022c6610089196e32d80448c7f197402240058c7e001231ec63d000918ee31d80048c7318e400249398a1624e24f7c25b14b927b60108b209233142c56349178b6a275a09bc021026d04ee010813a8273008409c432580460c92209c023122d0c8e0118322881301d42044035803a00d2208c02b13dd0d6e01589ec806300c41ad435d80620d7219fc02b067d086e03d8412843301ec2084093804e024a04ac027012901e603c8218821701e410d403780ee042a016c02d006d00e60168038836b06d448c433b80560cea10bc079042d05ae017816a868300ac1a0433d80560cf21a1c02b06850556014815482a700a40a9415180520542561c3bf15850b0e01582c29643142c28a85170c63001409c86310efe1a0a58fc10904a60baa58ec0ef098601441634b1b873a15da3c8c7910c411d363b1874c8f0b1e142fc4b19898a140258bc56f08e91abe3bb86ae962b106c49947498f0e1d22589c3350a851e163c28772962303ec1424b0f834a0a0a586c0d90c112c2e0e681b096131254583c2ad0c112c1604182ad04612c0e06c82308cbf011438d865e9603134c57fc41b08992bf62f6852895f715fc3034af988fe21fa57bc30d06c92bd628588828ce719cc02b46d78ede1b5a36ac7810da92bce2be888695e3284c577c7910bc52bb623f86048f0b1e1c3c2860695d707241414ae98b8e187a46ec8dd00ad2b9e0d6828295cb131430f4a6d868a0fec1ba473b94da1cea571c41b10fd2b862f1860715bf25c43ae48f3866a14ea331c28b0506038c47945ad80ae198c32745ab8b5601442d646db8efe1b6a56ec04f009a16ba56dc46f03ae038c486805295b311e425584ed098e212256bc7890e46125430480d309d91d062f787410c412b5641a88a710be2b4e10982cd05d12b4625f84bd00a52b3e25c84bb00a5132e26584ef159b0f542264acb809e014415f4ac9880e16d42bf85e0958f17dc4a6854a8ed31da42f949ad805e26b2562c50b0a1a22ca331c77f0cc52b0e18483a29273151c49c85289583009c0158442957f08741174abd824e247204bc09709d92aee2bd860494ab29543c24ab9842617aa468c4790d311cd629488d10e692ade2858a7a956b021c3c6896114891bfe3bb86fe956710ac46886fe95631ddc39a46718eee19c23a0c7410f312abe2c689bd14e21812371c7890eee1b8a556c14d0a812aae2da8546955316cc2b94a978f0e2a5a553c10909e12a962de8a649547254c30f4aa182120baa54fc10905dd2a7652f861e93f316344fc4a9b8b66188254cc9f70d312a5e3c28604952b16dc5378a4a8eeb1ddc3ba8a329527084c2f44a918f3217a43b0c7630ec12a3e1a88a8d880e0d92545c5f513c210aa544c36302f9257e2648a648e071c0c4af8230950b0b34310455f8abe208a4a7c3511375246e2be8a468e0f16f41a886fd9266187a33cc21d0461157e407855f09a620aa322c81f0afa191452346678cce015a332c3510cb3253c2fa455f950a203c20d806d0f4211e441582610bf61dcc3ba87710f0e1ddc3c986fd0f0a1c443b487970e0e117c230861f0c4611340f783e305fa015c33287810cf21964375855f101612d441386050c12033448d455f948a10ac06583ab01520e2c139855f0be52a164078a8510452a1e1a8870b889a1c2c3a0c7630e82151a542c81308f217d4541c7750eee1c8c2638a5295032a0c3bb872315012a0e3ba85f49503132452949b1936213b2393c7290e4d29fe2bf86049227244c2b14a7d93ee182253dc58d0a5129e6093852a94ef0a343044a75853618224bac9750bf529ce2de861e942317dc2c68a1094e3248c3c14a6f8bc21e463c88a6d8f261d6a535c9d90c1129a64cc878894cf16d4289854685bf0b7c2764a6593ca187a530c57b0a5124c64988056935729844d585f494c7021c1194a61880e13aa52fc7970e7f1ddc39f4a5d810e27fe4ff85fa8c9b16f440d4643898a11e402e80591056137c27084a508d2209c41182610bf61dc43b9864d0c861e443c286230c120b24166828d050a)) (q (ReplayFast.packedGroup 6 0x234c32b8b730c720c5620c831508552eb618685409757268c2754ba984ee2df413a4ba7863e14c2350c0ab0d42066a5d2c5b71155269e0438b1f134e08c25d1c1a30ae52e86248808914892e7e20a85f2973b087414c8b79811208c25b0c26d16f22d825cdc011001a00ba5ccc231019609da5cbc03302f52e562b183af0ad12e4e4c8869d03362e46055827a971f16842a04b8d80660daa5bcc269168e1f644158841111a230c25582590c2e184c56d828d03ae2e1c458859d16f20afa5c5c58f080a17825c4c50f0a22170c46a4b878266249c55f4b85826614c25c1cb2513312e062de88b696ff011438b849e96fb07a44c94adb8c2e184c56d847096f7236c30a4b7981c603ac23a844316ef0fbc5614b758b7a227a5b9c491091a23ba5b8c259052f087414b4b6f846617b4213852c96db10644754a958afa101c54a4b6b90321a925b4c51916cb107c3674b638c661b4a59ec5c715472a8c2fb4b3b96b620f214bc297164f04bc11749f184261dda36dc59d0db62b4430946db8b5218540e981cb0a8215cc2bb833107e227c2139c01f004208ca136ca5d04e6147c13686db1116226445288550fa6231423d821d164210543cb879b0dfe1c2459d85f28db7147c52e86db1186229c3eb8841111a226c59e88568eeb1dd43cb46db94ba1b6a4eec9dd0ee1257e39384ea8db71b6c425885310922c9c4af88510b662d8a36dcb650db6228c2fa877112a2187c2d98b6316cf292c4504b65912e17d43b889510c3e16cc5b18a4b11291b6e10e851f08361b6c30f8b690b662d545b18b6516ce22ea36dc41b0f2e1e6c37f8709132e17cc393844d0bea1924444847b0db52da610e861f0b662d8c20d88b516ca2d9e23d89ee96c716742b886130c2a24345b14b6590fe2214443841b16a92d8e07784c096c32d1c4624b5f8c961e725aec513150d2d6e109825105d12d5628985c70cd71b3c3ca861e84db09cc52e866b1132229442a88c1107e231420d821d04b217e43b9877113421b34367895104d919ae3358b4f90ae212c5a78852964f16dc4af466b8a3e297410e8b2711861f5c420889b04b2106c2fc87730ee22684367894b089a0c0450b8127025218f45aa88bf0cd616741a8854116b30cdc43e4b5790fa084c4fa4b558a2622e2593ca5d164e20f4590879716a7265c4f44b2794ba2c843cb8997164e2634451426d84b2250c31182d10c3e17b42fd87710ef6252c393844d16820c041f1826c96a31b3c4f94b4b84b22c8a139ca5d04e6227442688b116422c9e3ce864b15b30b341478b1e8f0308242f4426d8cce09b4094863884e709a45938a5d04e62264452885511821f4c41f88c5083626340998b4a84e729743c08857105a212c3d587fd10a6212420d8ad90bea257c3b987710d9a1b3c4a589510442113431183e305a209cc333846505fa18e25a4c2d10d49263612c85f68f032d2452e898d118621043c0890913d126364c6883d169f2c942fb82cd169b25ac3b84b4b8ee61dc43bd89a10d9a252c4a88727089a09b43114b4994ba229c4c6883495b31ff43ff87ab0f5a106c2f7850f0a220b344d987970f2a1e643cd87090d6e1b343b08727089a2d2423c8ad915a2117c275810703660ea44744b498ffa1eac30b8613051a15ec13a8a4f0c720f8c0f48666968f0b341478b4593661e743258b1e9687084c174426d96820b4430f83e30c6609b4240847d0cae0a5c5a1426d88c209b45a1c257157d2d0603a807109dd2cfe0ad815911a9203e4078011001a003c3874b3d84b2087420a847b0bf21dcc3b8877b12ba1b3c4a58b3b8e4e113436dc6db09d52ce6340877113d12cde19280050db11b6e18083d508560d841d886da966b08743674b29965202a2597c50b0a222cba36dc3250da61b6c475851706ad2cce3678794966325745074b2f87b60d5c00286de965b1234190842a965718e43764b27965629745934b2b94ba230c45888a70fae20a4420886b111a226c42b8133083617d423d8259043a1dcc545895d13421b343678321063210b411784610a22032c14b88e8964f2c9c41e88ad10ce214c4c6c2cd131a1e02593cb2710be216c400885d08f6105c2fa895f0ee61dc43bd895d0d9a2544393842d08c2117c31184eb09da034405483d303de2ca64c888d2964f2c8c592c25f04aa20b2591c5f90ee22544590c2cd0c451e06147878094bb2974563c4cd09a6223a52ec8a7098e226a51ac1ad0cc5243e20284010d49233e131803302f91fde453847f11351fd619c85408fe707ec0ff81248fe301a41f785790efe06ba1f9c3f307de0c2a3f7c51314691f9e3f388bf0b0a22c23f6c8bf11721fae2da85608fd303ec06047e7917e1f8c45847e5958a161429447e38a1a14a23f0c3f70bb21f7e03284de8fbb00a401382428fb7018c02f84de8fab243c45047bd8afe163445547a9907a219c429878711591db63b687a90c091ec622080ed08791ea6303829b109611fc42447a594ea18142c6884c8f0f0a6c2c68787119e181a3cfc02f04991e4e02780c08edf04843b74787826624923b6c76d0c091e0610e8251026608ba3bfc571039a15e23bbc10904ba0bc23b7c1c902a11db642f847f10b91dae098891c80331ee400c47698faa1daa3b3c7c10ed11d8e3e887668eaf1f643b147518f9a1d5a397c7b50ea11cb63d6872e8e53) (ReplayFast.packedGroup 6 0x146628c8638970f08745bfc28f180d2d6656a884111860964462828f170e22c42fb877313422d64147821d1082230c12c8231010209a42628a5d09562dfc5f54b5995aa229c4208b591185306e1a48c0e9833041c06c84ec96b309641478b87116220a43eb821d13d2295c0848bab0ee61de43b8877b0efa2684372894b0e4e192c1188a1f09de0bac04083b305962d645e98b5b083e132c4694c178a1622e25bfcbf908852d6623c842110521f5c5bf83b70766110c5c68b58968f12ac21f4ad5968e2b525e6c485092e12645e6455d823a157260ac6af0461304e10e829b180d2f4632f86a3053608745e8434785a2087412b8b5b160a24945be849b0cb604a41ff8639068e0e0a56ac8351022087413482cd051e094456a81e98d921b1c36286af0d6e254414b8abf04ea24ec310812903d22f9e46985b717cd301e12b88f897a324945e88c0698230cdc2204c0f883a1132606c20f0b2a178a605c01f004208d2604c5c503361a8c40c865e921f01d44874c0784f604a40cd49a784a6269a602c4150899300e18083568e3f1aec38f4b5b84ae287c14b88ee87d70a3c5ad421b87d6086a5f9cbf308dd25ce4b98a74980315043b7857697ef101427543e789022fda1c1c8ef0cae234c47585c307060f9a5ffc8bb0a1a22b25fec98d11812fee20185810bc12fe619b845497ef029c2304bf580660d9a5f9c0fb08e92fc627783b309d92fbe1db84ea97db038403e809297d712ac560843d087e11c4237808101c201f40608309077e08c40338059051a0e8c46d861a8533087414c4ba9843a2ea2581c59d0c350a6614c8b0297d30eec4774be78d3a066a5f2c59d0a81287e10e8299143d269e10e89a697b71de4483854c979709ec0c78572975709645e54b99853a181c0dd82748f0317143c04b7d85a2234a5b0c29d15f3165430349278b321daa3bac2cd124d025e04b882d10a61dd404b8af910ad2c2604680f095f30b345b08622924f0a54550426d8ffe0034008800f0e59027e2fc877312e21a6204bc26d124e025c04f488f86fe117a04fc7f714ea1e3439388a714ba294a04bc92704da025c4478835106611fc2648a750f1a1c9c04f84ec911f095c04b476d891e2be204bc927043a09b414d876d106a20cc23f84c914ea1e243c686af0e4e025c118476d924e09b43b682cd111e228c584878312a229743114b098536087453a85f70ee61dc435b895104ee116c31149af89aa170c551476d924e09b41668b99135e1eec406876d0d561acc4a8878f17b6188a3b6c9af101a1eec5cc821d053609a45be86230f2a25c435b876d14ea09dc1dd8bd0935f11fc2648a751327276431149418b7a2212493c9411082095c5d589411082229c1368927118525ae0f581e102f5249e5348a75161211e42498927053622345c388b1043a20a43eb82310102110c18683370bf221f43b987790dca2f4c019836706020bfc36749419756115c136896b106a0b3412b88110f7e087414d86950f121e0c35786b512a208c413b86211276032c2e289928d2b087414d8a750c0e0eec4a0849b019e036413b82310d5e1ae2097c21d053629d430383bb025e126c06a80d9160a26bc051449b893618fc38a412f825e0a5c0e0869502f92f8e06c8be1924e08c24b5c457043a09b414d82cd12d61fe43d384cd0c461e544b886b714ea2c24303827704ea124c0dd8bcc97bf003c389496b84ae25aa5eec00f0ec525ae22b896b1732087414d8a750926133431187970f2a1e6c35786b70e4e09cc13b8b4117a12e6610e829b16121e243c186af0d6a2e625bec4cf043a0a6c5ed87830d6a254413b827516fa18825edc4cf043a0a6c53a86070926250447788d30b8a18843cb87950d5e1adc5e88276928308744a0455d8aba066a5ecc09d02f92f5e19b8542900b10fc444436b86d620125eac33708792f4e55f8297025223a25e8c297179b18fc33e80aa9797249c5b84bab84da2f2c4538bab10812f2e13682cd179a20d422b8bd104ae20443df821d053617145e5862097a320d440887bf08ae095c10e829b179e24ec5e5c7970f2a1abc4b886b7173a0a5c53a8277092e2f2c33b8656979f087414d865d0c6619f45e78a750c0e125c24c865712830a5c0dd89410d552f3e10e87890f061abc35a8bcb04ed2f362478a7512d725ac3c14bcb973a02aa33fc9070cfd262e26b898a9267135c49989c497932d4c3c44bc7833609ea5d5c257091e29d43c486af043a0a6c47c4b4d899e2eaa136c26d10ae2d344294bc58cae0c644754bc38b7a213a5e0c5b710a12efe04280a2977b185c30a85a90d592d86266884a969b212c1668b4d0be918d64698b73083218d42154315810a195c18a8a1896970f8c2264adb8a22143c50c426d84da2d8445388a50f82204c41a8bbd110212ac56d88a3098a2d2a5dec8a7106a204410e8457051e094447c8251051e0b3410e86ab13421ad44a886c704ee09d4310862305d607a41f280c913252eee5b98a0d0833106450c4a73899a29ca5b0cb61168e210412b821d1776269e14789a69777210441487d7043a1054043828f0596042411886ab0d6226844a589610e4e1b1c52284cb0eee12442468633041a195a381c70314892ee62db88ba976f02942384bb583c607b40bb4baf8bf21dcc4ae8bae97670bec3674bb1814a09da5d7c6330cce))) (q (q (ReplayFast.packedGroup 6 0x36c32f868911ae04da3d3c8ef0df91e1e2de858d03d607844da873b8e76178a37ec3e111a51b8e21f844101de25f2354c51311d91a5629a8537079d135626a89c48a3b009c015844486d70c3421e406f80ea01bc1b5445b89aa187a1b4c4d713890d1e20b846083d312d42508898823b025c0f4812f059a20f408e8bc90f4e1fe453a8b61092e12644778b530f2e30ec49d88d2861f021c5f04297921208c208ec11d1079058608881b70335026e04d8234823b1e9c3fc84e3023a188c0b0877313d1047614d821d0f2e1e5435789710d6e29d43038b6104ea09dc2c9858d019e197c24d868908ba17cc08e813904b608ba12bc5c3069a1bf2104c1150271058614d821d12e21adc53a860716c2116c13b8593019e126a097c1e9012e058414b84d304ae082409788210f9e0d1c3c487830d5e25443c38925187624ec4448129061e234a1a3c2090d2a04be26982570536087409787890d5e2494094834709ae1b8a097c8210f9e04bc26b851c825f20843e784e31112113c43c8033025d0a5e12b8369041220843e7829b043a1ea426a845b0f121e0c35786b512a2249414b8275187618840948be688b7135414d821d14ea2d8422d8489091609dc47786a911a61e7461d47a9841220843e7829b043a225c3d487890f061abc3c382311112020462347a984121a5641087cf0536087427186950f0e1aac603478792a230ec49d8bce86d3095c1b446b38b1a17821b4c20910421f3c1b486b30f1e29d45b08787112e13541bf478788f220843e784c50f0e135c1c14787900a2fb4238436984120a6c269821d0462020444b8c47068f301c44442098536087412c85f70ee61de43b8897113421adc3b0895114ea181c5b08c0b045e30ec14c85930afe04a410482750c4216f460442098532087414d8c0b0c3a30f432b8bd10d36116c5e3416183d20a6c10e809709c60d1c0b086230f2e1e5434b86af132e25c435b8a750c0e2d8413a82770b2615fc12b820882c3095c3c387a9124a04a40b0844f10f200cc37185c307fe0d3430f895b06d11b8e168882116fa0c3e33388210f9e0a6c227887916b618e42c98403061e181c3718b8c8f0f0a6c10e82590bee2eac3d487730ee2302c4b8895114ea181c30f8c3b0532164c2de85c316d50826067821d0536302c49285f70252208447786570dea1a6c0cd805504122a440f28b9708110d1e04b81e904ae0d1a28eca7516c20e0e24c849716910dfe244848b16910d1e14d821d0f5209cc14b834702c2188c3cb8795132e25c435b85f714ea09dc4108bcd111105860b0841b07060dfc3cb8795132e25c42fb8a75090a22221c1c821101217dc242897286ff187c2e1892502520a5c10e82730f0e2df41c185f711122e742428b49143229d41bf87830d76117a1c1c61f0b862df42de8a4b05a2087414d82730ee61de44b886cf14ea181c28e8301053212242ed838282c30b4414b821d04e60a6c0b087970f2a265c4b886b70bee29d430388211112126424b857f17a10586168861f149625142de8160901b10544ee4161924a04a414b8821111e17dc0b08773101a1a3a4a2c61f0b86292c168892502520a5c5be880d0ee617dc6098888901b087414d89710d6e29d414c8b928f530a6c10e86ab0d661ad44a8878f0efa188c30f8a4b14ea181c5b085f70b66170c45d857b0b261f3c4108b49019e2f2a1a3c29b043a138c1188081188e0d1c311879512e2314a1a3c21d053608c4040829704e61084134880d0f2e1e543cc899712e217dc53a88210f52225c23c8489088a0cdc1a38878911f01bc03988210bee25140bd480d8c3e170c52582d1124a04a414b821d053609cc582880d083631543c48783132e1aec2fb88210cce2d2431c8489111d315610e829b04620204629ca7508f210fa406c2d1112e20342fb8b7d0ee61adc5c94c5184160ba247cc25311f1313e1f48218989b14543674c4b83ae0afa624c36d060e0cf2623c4a1087d309e39f8709184d246e099891a988b187c52585bd116507a60f4883d164a0b3449f86210b7a20e2621c6f3081131064788b3b9386292a0f4c1e9167530fe3b085e0987b01d403985e898770b4461cc5c50c4125de2d38976986f0c7c4784bfd81ce14225f5c31b06c92dfe2ce802900561502321cc3700ee01ec321850883d3025c12881e917d62ff20f4c1e916fd30de03b807b0a0d30d628986ce9867102402286f89863119422f80a7185f120c4744c2d8642163c5c24b3b84a20874616882110f20b34147821300662cec36486c70d8a1a5c35786b712a205f40bd829704ea24ec310812903da2f9a616c5f717d71df432582cd17d52dfe12882cd17d62d7c31141e9843a095c1668b7f0bee208459d828f03d12dfe26287730ee226844a886210b7a134c5bf4beb851e2d0a5bfc257043a09a44498beb16fe22125f5c44f17d530ae22784a117a92cee1478b3a98532c942fb4c2786a230962a385ed08992a462e282091521308e5b08b4f0cae308624985930c092d3e24a829f0c1128e64da858d1472247204bc097169d2a465488620983f097454f4c1d8b22178a5acc51702b21522550c309077e0cf24c6cbed088518b61668aa0812f025c4c686010c5926365ac898c975b10141dc85e095ab049c5d6498d95aa26325c3c4170855263642088c3111a26343b989a1170d) (ReplayFast.packedGroup 6 0x99a0bdc47913f905e60058009000e00ac0138029048a110c1468479096a18243b441718fba05ec0b888ff02f105ee3ee864702f31de42ff87d082e31eb43e2841b0016002400387130a161f743d1801b02f204c409587630bea1dcc3bc87710ef61df44ae890712962674325893502e224642a4835302f629142438c2e82f71e8c00d8be7040e07bc0bd80a105dd05c63d687c5025604c43d1801b02b605c446986331936021418a848311dd05e63e887ad0f8a002c00480070e26251c18c83210a16106c3ee87a3003617d43b987790ee22574483894b126a19a42a4820d02f22ed452288d3090e23ba334c7ad0f8a17d43b8894b0836002c00480070e26142c3bc8907126a1e8c00d8b3e82f302640bc415995821ee43d687c508ae002c00480070e26142c3ee87630bea1de432389070ab605642a485c10cd204ac629420d841a04c40bb41598ab6002c00480070e26056c0ac86698f46006c5f3455b882a1eb43e2800b0012001c389850b0bea1de44838771129624d43b9899f0ef61f743d1801b1232151c0ad8b3f11a60c6433486d10a520ebc2ad838c99371eb43e28415085e0c6428587a30036028c0818b3f02f205ec0988207193532e61a8831f17e92b062508ac083170a8c0c543798aa60de20c5c7ad0f8a1e8c00d83b90632062c32b41f7855a020c11b416b82d607fc0fb4c578b8e18821bbc3130a1e14b20c5c01b043e23aa025c00b0012001c3b1804b03161c4c3ee85ff0ef21d8448387ad0f8a00ac012800b0012001c3ec87290b7a26f41a88a93068a1cbc1fd837680971eb42a987dd0016002400387630bfe1de448387291976002c00380090e521de448387ad0f8a012c012802918ae32e40c44c7f891e31fa55ac48f156a27f263fcc7f0be22832660c4d30c4528c62638a3114ad32fe4fe8768997b123c52647dd8012001c005824f0fba094c3964cbb8f5a1f141268cb982ae26d43ec4cb78a2e18e2656c46f19470fdc2b84c5783ea085a3d6c7ad0fa12dfe2da8213054a2b823e6c9710d8d1eb63e4802b005232b40058009000e328c38987ad0bee1de43b0877312e2084c3e685e30b6a1d445bf8c568f9b002c004800719461c4c10987ad004e00a414682450e5a0a942fb87690ef22dfc3b087cc8f5b093c12c87ac996b178c658c9e30ebd1f363e685b50bc5328e0048007001632c43968255194532c60138029195f09941214ca38016001c0048729004e00a42fc87730ef21dc43a4890719460a34122872d054a0a84151828f0ed22dfc3e685130b6a1524005800700121ca43e6851312a21e8c00d8547196232bc08b8b950ad2195c1ed8632995f05b46578cb38d1e057a658c1eb0c421f62657c7a300361a744778b531729328e0158029194632b62bd8540994f07ac6534cab8f46006c4744ca98232043c1174ca783be0ba2652c1e51439328e2fc8779120e1d843b987491342002c00380090e5205b43d18025003600a43c2876916fe1f342da85131756178c2b085630a9208141058211022e055c0af81890d220ea4132869f0cb61cb450f8b529943177c1784c9f856a091264ec0f5006d326e3d1801b0a9615241f188d311de0c844a3852902560eec20c842a993312143044c978426325620385e8964f0a845934c93854208bc648c1bd05d13186151823101b23182647c1ab05153236343813899170f842a341f783ee15ca644c2a505d1321e0d8828896f30a8c5bc4c858bf626541754c83863218e2640ca190df931fe1528087091e08c4357878913f931f64d1840898f7165c5c28af9876e1812155c2ab15f131e620186a498ef00ac0138c758956110a35ec63f0d7931ce24b860498e30bdc1c447ad8fba1eb2637c25b061d31b620b842c98d70bbc06982e898d30ec41d98a4c98cf319417580d501a22912632c0db01ae2912631c77b0e4e1de43b085e905ca13c212bc4d704ad318620384f098bf04d4150822e98bb002c004800708f2123c560801898b714942174c59820a13c262bc6070ed13156099873283e7143c28888ea8317012c0128029031606340f9821698a7084c0bb4c138b7a2b82605c49711d1296e20a8a5a84370de410d837a978b0c845e24c0987de11d2523c135148d301e2d0859f00a52f9e1a9835511a92f4615d82bd00a5248630a861305760af449049df8c2a184c29e80ef13bd2f3e15b82b915a2014c1e58612979b074c07182c6979707341444bc7850a072c1454bab8bc22e4e4a485f696b703cc2804b5383ca045c0cc4b05850a0a240fc8b0a955f053429e4a91949e267c3ae4a398552040c17849dd8c0e181415482a7076630ca4bec52b12e717bc11740f789fe142407b803692b70eac1914945829a16842cf823f048603ac02948ed8a22087c2f9488f85561fe62cc86068f53144410f86ce8f0f163428585bd0f5218843c387f90a8e24e4557873d0e7e008c1db899f12e21d7c48e8607187a178406d81c30cae268c31947f98b7a1ea431087870c3e142c2c687f90ebe1d74558899712e2247429489c10c0a181c1db80db03861e9c2fa88208ff316f43d4861f07c20d4431087870a16163461e85e10c661bcc3fc852911fe1e2c30283b309ca10223fcc3e10762133420447a98b7a142c2c687970f2a1e64558873f12e21d8448e8529138226d451c86050c0e30f40e1810f076e)) (q (ReplayFast.packedGroup 6 0x1dc2af85050c2e0a344158ced0af61314321893d1712202c22788070bf61dcc4cf89a112fa252c60d895100da1e840968a191996187c2e288d29713208c2fd882b00f601dc2af8505098a185c1468ced0af61dcc4cf8cf31712282a679c77b133a1dcc4d0895d082a01b43d08087141e10bc11b804b063204c40998a1901aa194401a80a29713254403687a10c3e17145c44ced8abe184a664c55f0c351eb603b855f00f61404024844f19921eb2675c55f19ce13144158ceb101611c405288c90ee61dc435b895119da1674581828d19e616cc30e8573031e09fc13c880299e720ac02d805d150a200c13f8cf18bb215ca676c46f08e2016c023805d0092207c56183a30b6e110c00b86211992231c0d882c90c1e0a0a675c82b19da207c2db8ceb0af6183c464881f0ee61dc43a489510c422a1416488030506063c2b18513103533ae40f85b70abe016c02c805d0c360a342fa87730ee225744d08951150a200c15a826d04aa33aa676c82b19da200c166864d19df27943104ced8abe2c0c146859d00b6016402e82b504da09542fb877312ba26846754ce799ce20aa675c087061e2b5411b4ce993d209b22afc4a50abd339e2fa877112a23396326861e94530ad45144ca1863e33824e3cca109dd0c3e12d830f010e271a671c1c105d11c4e186871299c317d4485852c91c3238448b4cdf8b0a14aa586c9a112e20ab4586823699bb115421e47358b1a1cd266dc48f156715fc5594cd599aa2b2266cc8ff0f16236266bc0bf08e933563af873f122d334e564848f0eba25c453f4cd192a2284a49cc35112712a1e20a8a86999f096c55f4ccd88362ccc6604ccb92a22622111c63b0445332602380490c3611c446382b517d9331e02b8cc58d26057a661c2b5050532fe2be856099771e7432582e8995706b42bb4c5d848608fc0758c5c993708fc640c2b10566014a63bc243047e14f429f80eb079631760eb805298a719b43ac4c2f899a187c22683e306ad30960d58283040215ca0f0c1e11871307e30286090b260a7c32b4c0f850a0a2c07781cb00a53026491894b1849301e10985fd17a325242f14bcf879a03bc0294bbd883e18e25ddc2b70c292ca6232845f019e2ca25dac67d01512e6e3e882bd0c2d2dee221853904892b46534860909cf139c6424acf8c4224ec0f188d29583008c01085309557148c4b94a6d8bee242c4784a57981211c24e4c089146a2724522418b880a12340c54a35820e12442764a318b6a2142511c3710821282610886a492430bd46074007800e24824f0c007179d277e0038bd092ef001c4bb4945800e301a48cc00716f52446003894491fb001c4ef46e3800e1b8a47ac0071779239e0038b9a8db7001c36d48db800e28d2030c00700c1017e003805e8f3f001c3cf4063800e018a017c007005d1f760038ad08fb7001c5674663800e198a356c0070d591f66003891080a7001c02947d1800e236a3e4c00711e91f160438109009605640518bbb0f83194401a428781de039414347b98126110a3dac3cb06791eb619e84428f4730fc3bc471393ce23c2386c51306a2288c555467389a6187a334c50d16a1182e1df83a08ab70954118451d800e1f6a228c0e3018110764f2862286f307240d7431587ae234a133c24f049908361098c1e840f1d8c13087570bee081c2de8728840f1d5c3b88951000e1c345428711056a081c2ce85a511b608343138cc1098a1c3c05b82890ade1ab4239420d800e0ad401782c9130a0384126824504ca054a103c00700c22c2c5048620831713342754175854a182a098c321063223f2095c1eb1901006e29581310256006c2f5817501460354474401b91d2035405181750c72178c37b801a82f304c409588e882e3096c04389a1009610544ae842f06320c84187823318ca239a025c12d043e08ca013c9e1085d00965348604800f001c3e4401b87b21022005c599054e181a004c4d31495001e3d687c50fba0024003800b00960094132872d0ec617d43b989a1004e1ee404381590efa192c3b8894b0ef2241c4ae899f0a161e8c00d8415126a10bc190831902e204b465582a318ce040c1788a1903c2234a0b8c7ad0f8a056448e8237031608ca0acc2a1026a08da015c3510053106c263844c804f001c005800900521c3c01381708053009c3e0800b0012001c02580250ec617d43b9897104ca1cb463b876918ba27f2013c7ad0f8a002c0048007009600943b185f50ee2252c3bc89070ee626844b882650e5a05b428587dd0f46006c013851d089e1ed41a889190a8e07b4014870f18ee1da41528ca902be1a3c3498a19083a24d402b40298836281426987d8804f002c004800708f212d465f40258016002400387130f5a1f14015802502b21f040138421082a1d8c2fa87790ee21dec372894b0e4e11440848cb90e5e00a42268a6d09dd00a6005800700121eb43e28713004e1d8c2fa87790dca32e4397842102b211443e0802b004a131c2ad834506f1009e003800b001200640ac87c10ec617d43b9877b0efa25c4393864b02f21c3c63b87690016002400387630e26012c3ee87a3004e00a4133810918ba13c41228a570d320f5c14684cd0eee0bac103867305a505e60058009000e05c63b187c10056009c51841598096002c004800702b21c3c0b880190ec617d43b9897102f2) (ReplayFast.packedGroup 6 0x3545f44c8584c204246424b0f856e2c3a6bac26518b935ce30a8613097a277a54ec1410a7d231e2e38a9d0fdd116e09f823e86ff1dcc3b8897112a230ec463837f0b86116a1bfcb6106fe18cc60f48c78ee2254461d877312e22d8449d863311a6231c60f4d718352003a466c513119935be2898b389adb05942ab4d6b92ee186a6b4c28901f2030a6b3c61b1acb0ae46b1c2b700a5358630b8613057225da6afc3810d491fd64bb87f499c7071c6714c91838632426aec1a105052f3e4a98a848037006c5e74c0f8036303a62ec01b18b9326e00d8c9a98ef006c63b40078036001a4f0c01b13c1277e00d89de92ef006c4bb49458036251248cc01b1231244600d891091fb006c47e46e380361b8a47ac01b11e91b6e00d86da91b7006c46d400f8036003a006c01b0019004600d80108fbb006c3ee47db80361f6a331c01b0cc51ab600d86ac8fb3006c3ec402d803600b201cc01b0071014e00d80528fa3006c3e847c980361f226adc415119912a600d84ad0952014a59cc21d1671337e2868cde9ab3006c4ef86151aaf07541224bdd803600445ee4aaf80360534557853f079631726aac93f1981320600d8c809aa71bcc37b863302ba18e26a8c01b0fa215ca6a7c01b05720adc13e80530d5a0e5c2394bdf803600445ef4b1181fa2c426a6c43f0886113c19e44b3803612cc25b80529a9712a423a4d498036003400882069a8f15dc2b881fb035d30761088c1c9a8b006c007800d00221c426a1c1f9035d350600d84af0962277c48c4b9b80362e6c30947b180360cdc5ea853b0a7e1ec41e681d500a529ce483879914e534fe00b839b036134f600d839700a6129c05884709a77039c01b4d39863e0d9269bc0b7051134d61538d3384220ba2698cb530d36195a231c0a908c534be28688cc9a5b03b403f4d2b81e600da694ca8513b20162693c7890dfe2932692c5c71425348e09b88eb0d05348608d819a9a3f016468ec9d91641346e18f89389a3316344304a8d863e2a3268bc50b0a512af64278abd113d28c6518884e9a2b0b0c23b846f01ca0f242614a59821229645064cbf81d60b1a62ac01b001e00440068768948f07fc473c01b11cd04be0b6812e8fcb15643f245898b12291a2ebc01b01c2014a2eac5d500d2175a618c417186105e6010817882630084098411d844a04725b5c25918a92cbe3e38b6a964f143465f425184a22c9a181c303165d1fc61fb87f0947f144c51f431580ea0c524adc2f712b515760dd855c86f304841bc4d138036003c00680110e5126b600d89ac91cf003c4734d11891e25d2687c1510a8119d633a87049a1b049c18685429a1718e4684c51506a6151a683c62f0c251b86266835106ca30243704d058c5e1852681c4071755340628b88ea99ff00cc12e817c99fb123c20a89ee99f7004c0494cf9899e262267bc015018133d647783149057133c4e24823851a206e132823e90270a6c303401b9046206c00d8813105633ce2fa877112a229ca676c12102a51af615a861a855f1af415749a993520dd2675c1ad0ae52bf64ae899f15f9339e4cf89a112f92bf657e842a99cb1444087852a98a7314c2e94cd18a1a15f45204cc98ba218840f58b228ff310042e18baa853b0a743fc4c7f802a024a62dc9a1046d2e260e081c705e113c61dd83b509e12d2e2fa8cd10ee12c8e2858548957b094c63f4a9b851a049c11f4a098b22195a3c8c5b70f22293a4e8c0d505d5262e20d84d31409231e245848911dd209e00980c0903f0b243104817882a2a2a3d0c2a90c8b1264304407b8416282203bc5950422178a036c53b0a8206142ab401b803620aa02dc2c91535006e00d882700b601ec03b806d0f42208c2fa87730ee225c44a8826110163394262850508f21814304881b0b260aa44778644901f171430f480b854e16543c248038b2a181c0df85e28fff0f945a547ad929625444c5464d93ba1782322c06d06d2234c321c2cf0ba218822afc03304ba27420b8c32500bb02a417b846280b7006c3154059852a181a024c0950489011e1eb83e50bc1006e03b855f00f6190c4118ce7098a1404415805b00b2011c02e804909a6203c67588170bea1dcc4cf86450036202c238844f08de0e7c19e87ad088615ec307856f17da231c6618247047e2af440d401b8c86208c02e805b00b2339c41584d3101e33ac00d8cc900ee157c03d84c50a02205c2fa877112a219345428803056a09b412a828d0842114c1af8cf28037190c4118ce700b2016c02e882b09a6203c67588170ffe006c321882300ee157c03d8ce7098a1404415805900b60174269880f19d6205c2bd860f103e09841af85f50ee6267c03687a10a56049c11f81708fff142c40d47fb98b6298a00dc6431046339c415805900b60174269880f19d6205c2bd85f50ee6267c00d891d1035006e321882300ee157c03d8ce7098a1404271882b00b2016c02e84d3101e33ac40b857b0c1e207c130835f082a17d43b9899f0ef626743bc876112ba01b43d081270ffe10bc21683210632149400d87fb04ca05c61368171045233ca3ffc081010e1ffa40fc42108a51ffe12287fe900f0e7c2374643904609843218823105633b403d80770abe1414262859d103e24fc525464380f601dc2af85050c2e208c41584c50c861ffc15a8b231005190e411881700f6)))) (q (q (q (ReplayFast.packedGroup 6 0x105416f4dfd877e0c2419d4dfb918a22dc46088551bf3096c4ac4df78b7a218a6fac867118604744294df38ee61dc44b889510c4221ac6eec8bf1afe215a0facde70c6e14dc16482d900d22b0c6ee84c503ea184c30d8475051a038c0528dc10182005426f824709ea090c5a38acb1bc60cec311854f0f2e1e544cb86b718522cce4338853043a09da0facde705b201a4561813d03ea07e431b853716660cc419c80611bea091c23a8243016a37ca6fac08f011a37ce16081d900a52cce6ee84c51bce0b640348ac30c6e14dc164824708ea37041218b329be321a4462811d10a937be45f887d11720d4420a85130b6a1c2a6f6c7730ee225c44a886070c4637a2599cde3083a2cca669c8791146334c45a408b811601fa6eecde71bba0b626f5c8c3117621e445a8c5706a2297c51f4de98afe22fa6f3c067158637126f2c21d051e09da599c88910ce22ec45a8853043a10542898b3318ad378e446886b117e22e442b88c3043a09542898d5a9287025c43547e592861eba31bc637027a361c05f87e708de09f430d84c505920c343f247e795860c2403146378c6e37343f38d870c2637045a38371154211bc27a89c39ba20b62485c9c31b86242a6f0cc270f2d1f9648586230f2e2ac44cb87e49bbf115421f47e78c6e373409e82c905b23774262830d1b321c042a887e706e20ca421f808f00c137760348ac308dd1e4e008800d0f260d02228c4510c3518de161846f098a0b2418687011bb6188c3cb8ab1132e17d445686371175376e46189e71bb322c447888be9b8301f46e0403781be00da66dc8891182105466d4dd7915e18dc45e4dd58f7a181a6e8c06909bd370e4f28dca86870dbc1e28342935b013c02882c486db0db4183833e827b26b409e8dcd1b8d1f9e3de87e70c461e5c3ca8ab112e214a43038cd9854a21323f3c8b110ae33643f349ad827a373400781f9135a370c29b81249b9b03f46e64dcf8f7a37444574dc39b9201946e180170026361c0608dc1009e36fc19e4dc3827a370c6e7853703fa003c05e80fd08e62b0c0d68cf083fb07f46e9c1a70249373e6e1813d0586373c07e8dc69ba315f445e4dcf88e602f46e3c2d5001d370e09e8dc70a6e370c5618dc9001e03f46e4800f1b9b03e42384dcb8c4618842de8da89b9308040fc85729b87370c6e580fd1b91372e23980b11b93003c4d681f90249371e00b83410586013c6e149c39386230a6e1cdc31b8b03f407c84729b87004c06084749b8303840604dbf86e210fa4e7c21d139d1c36203870c9b7b213c4288917108936ee41c886307d6213a6dccd3b0489009e01385f49b6f144c2a44db5910e144c4424da39b46025c6d9c41510b504f609e806900ce0b626cfcd9f110536c645588a910e60d4451f47e58bea22ec45687e51181270e45d88ad116a230462b89c30fc9242e46188c50bea242c3f34daf8bea22d26d6c8b7113e22d44428cfd109d2b16562887a9b57231426688a49b53133444f4da79172227c41c88b314762d7c1064ac5918a22f445288b714e6245a380cac51156144c454424b8f0e213209ec13d0a6e1c041f7824b08e91c0609e85370e01368e6d188c5118222f44528da58bea254c51d4da399b617d43b9877112ba25446d0862113661f526d0c8a7197a223266dc8bb1112336c451470188e2092e14081818496049209eca57050209f4380838f016e014c2a9813d03b206040924d97899a228a380c70114ae09f430d80b705020c34655846f098a154419980531b2e36626cec7730ee2267c6cdc951188a1f9a6cbc7bd098a0b246cd81271b2e1f9c298841d1159366e0ec82051b2e1f9c31187970f32265c3b085f51772178a6cbc73111fe25443bc85f5117628f44614701861a0b0c3804abd899a2272380ccab08de11d426d828104fa186c2628d990aa613146cb82c902ca049c09f8701157a36745628ce11b3505960b281249b3f123c44e4d9d915a22c416d889c9b371e1c4614d99918a22f462088ae9b2f220c4468c41110d1c0637d870112a223fc31187e69b2b213c429885111c221126c9c2b900a52c2e0c784570d8601ac0318061161606c43a881b300a2072c2db83a30c3611bc62a84c50afe187c3ca89710e921594303860501b60eb424d4ce9816e03ac14448d1809e004400680e501da03bc674877312e2364c4688c0f0e2133a62fc824f048233a26c9c0ef01da11e4123824113fa09b26c8c7870e3534de6408d369b1f22dc24288929b1b2c8c4a6c94d0bed362e1528d108b97056c2e585489aef003c6bb4d898b1a29026c3ca57158611d26c2c44301022f82534c4ab11ea184c2ce897701c603ac52b84751586110a46cc25514d223626c1c25f04262d0a5c9c6c105a52d0e5c989f4814f029c4744a9184be2d0a48dc91b0afa2a426c0c677015135fe14d8afa9afb059c1264d7b89ea13cc21e4d798212229a6bbc00d00221d5a69ec3f701fa08040074bbf82062efa644c6870cb52b861098ae097d703a401b4be985e60e2a5aec05313630ce421e42e789ba34f2171cc6917d50b7e2e38b5c85b7133424782e30c120b6c2fd87710ef6254439382df13650b6e26682db05ce26c44d942e3891e13343c487830f1a265c4a887270bf626cc17184ec959f11c423780b7072e014a364c2a50d921e243cb8c8905d6235c4fe81c1159e) (ReplayFast.packedGroup 6 0x1e603c8dc50a6e03d41408e0700312ace44488bb15662302703c32b08f20b247048d951bd627dc4fe8dfa990f0b546434dc581ea01e41408dc516370ca42a84281861215dc6e488cb050211dc07e8b1a9b8b006423c830d1b4f385c6d3888311e2221a6d3ce171c32205c47888ba990b373c70b85291c31050e0d2857680f303d400c8479059201e425084ab0952050c19b8b1d16fe370c6d34143803201e41e4843b01ea0c340a14a7b916229ec4624143895612841648143190a370c70588ac990b229c46188c5190a215a6d3c8bf118627ec4624d4f98ae36a20a1c4a91902385409381c902860a2405f871b0ec61ca42858ce096ff22ec43c88b5118229fc16cca71122d01e600c80f507920c341ad84110a6e153c03c84a700a60b6458ecdc9034a288e2b98577073a176216cc4a508f2381c16c47f1810e10ca16cc2c905b2141e07c88c085b32c942fb877112a2205c56f407986b60f2418682d900f1068e15b813d8c5e23d203cc1a31b9237fc16b8079027a130c58e80b701da11dc144807f073a06b43b188d118a90b661e484311bda130a0d1c2c90c5e091c64d81a30d5a0adc47a41a399b62c9461487731bf6369c4ae89591b4104f63568d4f034a076207cc8bb107a22d4429857f16fd03d600c81a31b9203d400b82d90fe203f400840f5803203d425080f881eb006451181a3027a372429b8479061a10441b7854f1bfe141c25280f51b46205c6fa40f581ea37126ffc4670ae20fdc2ec4a23886a288a07cc1a3027a0064283843b01f212a26e2c2470485141e29b83c9061a10442a784791bce10c431785069593219c53a88528a0f350426142d9802a0e7c6e241a3827a068c198832b0a0e03f400c8537061a0b6400a84790592388c23c84311591270e2538052834700640d184a11386141a0d1c507003204f429b8479061a10442a781a3094a379c6f6c62f000d068e26282c9034637fc4c9c5f51be9068e26284790592091c11f8243051a02040d18993082a222a4c9c28d14ee37b43c189510c4617d446145078032141c00a8992956710545594adf910e2b7c4464e239bd627dc6e68c9d14ea388653f88509c3b1e243c1899712a217d431088c2959337ac04a8ac8993b205c4454adf98ae2212564c243048a093c2fb87730ee225c44a88a77117a22dc62b88c4886303b42184507827a006428384ab094210ec19b853708f20b242ab8caf193a22ec46088a310f222d46bf8adf1591242e45e887b122e22da283c13d0a6e0064164841114460dbc2a78507094a242a6f3cdf5012e373642d8db31515242e31780071bc6372c3cb879d132e192c6148867107a0fac42945078792242c07684c301eb18ac28380f51a7525a6092806092170f24164830d1216129c4b44da390b6223408e8846993b37ec2fa87731be625c4518860514ea37dc6f449698c563274283490b8986368c218c0ef048907d64b48a4c8347068c4458a8b1181068e30487890f1e1bfc325843111122a44418413d803204f448580fd08ce07d40d188cb16370fdc00841a3827a0064485846703ea03f458d84a9034610ec250846900fe147258dc35b002e1fc4008490b827a00644858de7087612a419480f99c3a019c03280f90bb22e8a0d1c1a31636003a07cc0f900fe017a642c2a519091cd6285873492170f2448549c381fa270a485caa11b9a0cf209ec019027a1284255830d0592242a4c9c3091b8908064c989f31b9e08024c9c8ad0e6a230209ec01905860d6c00a813d132611dc07e82d985b203f42528dd09c33220c40b88ac9c2f1ce447f89610ef217d45268888932700641868e17098a366426284790592373c30289931bb5385e00c8de785860d6c6e6c0151b8b04f423b4201933e25c43028dd6827b039407c80c080330b2409e80191c3208046e48dc5066237346f38e0f1c2d379e6e48903159e018c0d28cf09b8b00641008dc91c3204f41648dc501fa383c710832b1bcd38866e280fd0032372409e82c91bfa15c41fb80111c3d38566408244840308046e68e191b8a38547078019027a0b2471083291c2f1d5c03184c51c2d38865508475050215da6e2cdcd1c32006409e880712062b3c0d285730eae018403182c90b6633bc5ee42019c32006409e82c90586371466b846f040215c41fb80111bcd080610088cb00c1387e0068de69c3b372416c4e1b8c66164c32b49878592261a31bcdfd0c6e0cea70cce151b9a0b6270bc41d17b936fe2378471154237046df4e159b920062709c8671186214c590821d182b30543cb429790d6215c2fb821d052d384645688c31c1723043c388b48c6f01446a341f5840215c200cc1f50032186c13e8d86803304f431b81f5059200641988d871c0a02fc6f3c757098a10743b14a5f94be315a39dc2130b6a15fc39d4019827a18dc00c81f4930f1d8c20e8756803338146f382c905aa382c00c854f0656261c707c00d07de335a4c3c7630eae1ca459289588033131418680190022136c6f585f50ee61dc44ae89871c1b36844624e0b8a6e38142628e0900320cd470340199bfa335c00c4e09865e381e1238c9a80331d5c00c87510e5e0b7c3944e0592061f9c2374d7f90ce22ec4608d7f10a5380e45f887d11c222e2700c5f51bd537fe3b9877112e225443118ddd90d637744624cd3911222ec66988c085bf)) (q (ReplayFast.packedGroup 6 0x36e651f87ef0b8e144c62b856903d6045c1a887b317cd346606a82f085bf34646d785f5117621e416f88889a331dcc3b8895d12a2187c65685c7116e221465e889e995b22f44508cbd110d0a0614088bc89ff188c27f8e168a07239c12644ff8b8e37120b3c57f0bc503a60408244817734ec2814031867e006405d8cad01d213fc018833902cd313e43287ef10c5059e6c580f51c1217d43b889511332187c2628d19189e11ba018cdfd06760f140278d8b01ea00c42ea8e0914ca13141fc846f08ea13147038aa302ce099a5edc865023a214227fc55701d332b405d833f0a6e0c341b8836f066e153c3158bdb09fe14242628e0d01ea187c3cb8997132603a46dc4e0d90d6230c46288411bd20a5412f87849c13219c1668dea9bff21a442f848f10b5374616688669b8b0b344314cad817632b26dfc7790dca2e326c8cd971185362e70188c299e710544464cf19c6a16dc4cc4cad80ce2b0c5f94bdb99e6336a4ccca851426217a47dc8c3117221f42fa835117b50b161ce8cac8177266447d82c5067e14dc186855707ee206c19c84550175328e1ce8ca28dc30b3431bc4cd10bd02ee21f80811c760e7405d8471098a18dc43c88a3116a230c20385bd0dc118de2fa877112a218dc4348b21118918de31b86791b860b3462ac255108519e612a88568c6f17d43b989a10ee218dc33c8dc3059a37da33cc86b10ae0a5433c40bb817637024ccc62b11f60b1419f85370aae0fdc19c89ad1746086440d8cf10872346427b8d8b001e31540068d4504da35dc166806b0d861d8c12a89990d91362e0fd846d01e2014c0cf821503b1346631584710a0a037c6954cf1887e34ec28448fb858a0cfc29b830d06e20dbc19b854f19e223ec04b8da31be237d4592885f1b16210a47dc23f049e33cc4618d9711f533c6315850909fe137426d8db91b4637c46fa8817092e2c9420a84c50bea1dcc3b8895d134225444a58981089a009c3c980811a3221ac14a8cf09a33131455185b30ae238dc236807f16421c42678c82910d622e442b884106a62f4a31bcaa3117221f41a88c0887ef37f419d86370ae215dc0fd804f00260fdc03385d8974726b426e80bb08e126b61ce84db08dd25a62b98a4712d21762162c2c1135a0cfc29b8ba31a320cec2ab8caf1c7603ac047839d058a072c7258cf09a330c3419b854f19e6219c46088a3116a230c44482cd0b7a123c70e8a7699e717d43b9895d1c1a17d43b8895119e6372c12f82cd105d23ee67988671182228c4448b2111f632f2679c5ff0ee225446e582cd10d2217c16d885a97470b044d6862b067e14dc5d1833b0aae32bc21c8e3b01d60e7410c80f697470dc41b7850901d303a407b4a2f945e20e25adc27b04ee079c0cd427384e61eaa53dcdb71179271e04380268fc3322409b4793804e0364545451d842620da19fc33f1c1214745f98aa106e20dbc309862f09ba2d6c238451d867e38243c9851d0fc2186c3098dbf051a13d426284db188e020471d80eb072e2a8402989df06e6073c0e981cb0aa635442d98a470312093c7098aa3052d1f863c9833f1c120d04161804f00a211d46e880c08f4b04244e34793867e382400c8e2b0a3a136c56184750aea0d043c9804f00a2154c30d82bf04ca35f22bace3309ea184a28ec33f1c12341a1fbc0c11ae20fdc239433f8a3a371419f84dd1c4e11c41b8836f16b50cfe19f851d003215d426284db0aa20dc460b8dc5061a07ec1618c171c2210fc3d285b303fe364413385f68f4b07ec1cb8e370ae6067c71e41fb8ae207ec2bb45758a3a37142378dbf0585147619f830d0aa20dc43d285750fc2019c03285d9174614747088cf3098a37fc21f808f14f52e8e19984c5061a2e8c6ff80531c2233cc21f809114f717d43b98771133e25c44a88a7b1642210c68c88d68fc30cfc3d287e109be0e742b84d918ee61dc44cf89510c3e29ea60bc00d1b2129ee4588c1714f5364662a8d13001e36446bb4e4b833e3924030457586b60d04161804f00a211d45f987e900261f842ba471b93ce1c6a724c16302492ade0b382028e37003462a8d13001e2adc38d4dd18026351a3d2c33f0aa6154468a833306e2374423c843b0952392470887a519e722dc4528cf3118939260a48cae817701942ec80ba9c731a440af4dd188de0e7421f8dbf1c72367e03285d88f4b17d43b989710f4a27e44304735915a230439a88b49a23373c6cf433f861a374419f8d1106e21542695c62b1a561412723c241030a091219fc30d06820cfc1a182c3009e0dc42378d9d1baf18ac07b4d9d898a366466d8d9d0be9374623c82018e0208026cfccdb040217d43b9899f1bae14a46cf4d119a22361c718843e8aeb15d46e881ae9c8b21ac46288571c870a6c13d4e379ae215ca05dc0b1017638dc0294e41964a2a8a71fc4cd154538f602981af011a018271dc46f1c6211d271cc4711b7e175c03e8e379746017a71ac8a11c2e26ca719cd87168e38c607d8dc08aab15541328caf1c5f05fc1264e2d86e20dbc27f4e2b88de34441614e29859a2182713caa1067a0f242374e25859a21a2711c5c71509385e16688649c1704cc42a4e0989560d6a703c00d01813716250835a9a2311bc6df806715850a064438d11114103d62de85b7116501e626d83f8803303d400c8dc500f2068e35684a50345) (ReplayFast.packedGroup 6 0x1fa61b883311635142664e88c089ff024c2338ca31b71114612a8aa286e3024c23483c90032303c01840df81be1f8c42840df8fc62e1441d409381260c2406f846e865f178c2f081e1037e33d20cece171b8a1fbc48387791852374206fc093061200540ce80df08ea2fcc22841a792a2252c193887d117233cc50240df81260c2423a819d002a1fa406f81a7061a0cbc315855106e20dbc19485091b390cbe19584c51b1638244f2832789fe187a16fca87111106760ce809306120cbc23a80b705be0c9c2a842c5917622b42be82c492d3186c1968d62865f024c1848475016e2c2c0ce42df865e2c2a162c8bb115a2cec3f1419d81260c240d384c5061a067470889e30f2e31146ed419d81260c240d385d508ea02dc5f98019061a0cac198832f0aae0b7c0298011042a067455b4281882a28120ecc19d15d607620d3cbf3058a07ec008418394e62752049c183012600c400c82c504ce069c1df802f834e11b41ad84c50516069402980eb00fe1d8c3948757005e16f455142679b7211b414241a788ea09fc2bb4183812600c400c846f08e22b3c1ce81a50506069405e890303a625a2049c2810aa200c413380790032024c5bb847517e602dc0d3861b003200c403c828104ce15440498b7717e611d405b81a70baa154c13f8d0709b6003c0b181831a4d069e262830d1b322a3c6ea828d050606840d38053001e0ccc26d8d10951f1e243c18ab11b35024e2378471058602dc2a883710026024c21f42df898a0b7a140c03104ce14dc03c80190502341c30d82b7151e136c26e8d26850314dc18682810a9e25fc54784c516ee11d45f980b700a60ce46b68dc105bf136c16f8d8a951f11bc23883bf016e014a4bfcd6d151d0a0629b8557066e0cd414084c516ee11d405b805303420a0c1468dcd01ea390428342818aae0c3423880b700a60684547828302ae0a343158dcd1c5a03d46d68cdb050225fc2fa4267806238145bb8cd70ec6006401787510e52131459e8756805f00bc1334b0b9616014a577ca4b0b6e2bba585c2b70c352a3e0d08124922715fc4898afa93972a3c4e5890a95d705fc10149eb9c1620fa0c1c1830405146628c86668ecf27ac3db472f8e92158a38dc2a515f50d6e0d6828a80f300c400c807906b60f2421d84a90aab32045758e1486b701e41ad8371006210e438d80190aa91c6e29b83391c290d6e1ad8079087e023c04880310d7a0064186872f0aa20ccc38d8c811aba014a397c537066e0ce464d8c8100a6093c14181a503421d8c39787690ece1ca43a884070b6a15fc5d5435b803200c403c86bd087e0d6c04780910aa20ccc64080530506068468e435b89c6023c0488421067232040298283050a06940d080bd16161d5a03cc031003201e41e4835b190214dc1428245086202fc04a407980f20dc42294ac58b6a293a3f3c10b02d2080a140c8bb1076097c140407980f22b1401886bd00321f9c66b830d0e3632ac688c7011a211c6e3b1806100c6017c38d4dd399921a921b6cbe7147d01e601880190fce375c56286bd06da0d0c66b85531a3a32ac09f85d500f2374a6ebc0bd09ba11ca6e9cdc102c6305a538ca7115f5373646288b9108222fc6f485b515c137066e9800e9a4f003c0d3816902492b1601886bd0a6e00643f38cd7061a349c19d804f078a01241468dd71b76334c56285f50ee625744b88afb195936ee65580631b7315c40fd85d89a4f14dc19a8c811c2a0a1405b80948fcf0efc1618c810a6e0a0c1428e15017e175c0d281a10fcd3476030806300be305a5d1c78710c129de6f7888c867f019c6e04031867e00c453b84ab0822153c25284ab08f20c346f384a51bd92e0e32583ea968f347434c4a77806211e453b88b5118616f446089d990ce1a644ec8a8494ef00c423c833f0a6e0c345a384110aae128453b4b198b7a2a1253bc5f50ee61de44b886e5151e29dc40d8b18968f11e41868337193a2a6654c8dcc951f22dc4528a8f10f52c6630483f7852a0a94421419f9a4e1a62080cb830f1100c60cf833f0062184c30d81011c3a00c430983f70c5d15d62fa877112a2252c71a8b190aea36ca58cce230aea216443184cd140915d61668d4f16410fde0cf833f0062184c30d8101051a0c342ab83f7067215d44ef846f06fa36ec07a85f50ee61de43b887490dca241c4a8806f0c42385c6dc8dc487ef14dc6fe833b159638ec657419f867e00c4309861b02020a341868b1902da0fdc19c89df0c5e067c4338879116a230c42985bd043a0b3454287970f2a1abc39f86b713aa2ccc13a80a508e213d45a38081046a06dc4f6419f8c26186c3178ba3058a277c0b6828d1b76067c6a2c80110b2218c4218d450b7a27a41a881db0ef21dc4604890709ae27542a68cc580ae145c662419f8c26186c3178ba30bea0b143b889511642131423880e31c0e014c0cf8d510b662a126ddc86b117221f442b867906a208742fb8be10ef20d9e372809981320d9a58cc6130c36155c080c28d061a0dc41b783370a9e0cd44ef862f1bea2c946d185f70efa192c08081290b7a37146dd4129964a17dc3b889510ee62574542897b1085040659285f70efa192c3b8894b0ee6268441487d710d622e44208cf310ae0fac55f8213059604a41788be702022c642264e23913e388c42f4e1d9c12230a709c2cd10b1))) (q (q (ReplayFast.packedGroup 6 0xa3423784c5188a1e5c3ca873f12e2181c485414581ea188208fc7490ac10406017857b0202153c6c5811f0b620f0c1e6846f098a31143cb87950e7e25c448588d71b79047e0e681d70506362c16480f506e104062bd8269023e03d408085b1009e0f0c1e683c70a0e2c9455184c508e634ac59285f715461dcc4b88dab1756237c46b84e510950406134811f020207340eb8282823f230c46288410cf20b6c2fb410b895211c2017c019005e042c2a08239023e1ab458182b900a60e5c66b8dba823f074c58e870d1605042e08f810b027b153c6c5411f81ea00bc00c8541028a22d445d85130216153c0a0814b10f21ab43098d070c360ae402982030ec6240c6bd84c505bd042e01780190a8217542ab810b1a0e1ab40e9813c821705ec3b784a50c360ae415b810b00a60544207811f079e0e3c0cf817f85ae371a0a2c02f0032150407a8145029605fc0c286ad0c36093413e8471098a2992101c537072613e434a4145805e00642a0817b01ea17542ab876f0406051408f86ad1a0e186c15c8b250216014c2fb840f0ee20f3c4a8838f103e067a101c54102f605440e981ff8c3623d4252862e833f0a2c10180bd001d05ee35e814f0d5900be00c819f03fe099c0bd82390eae0cec651802f1b9203f46bb426784ce328c0178dc901fa08020ffccab035a07fc1cb839d0ae6051402985d9016e37241ad426784720cec3b1417b833e00640bd8541029a053c0a3816b0472099c2628ca31b720e5c233846d1902309458882851c1e261a133c23906760a1c5678dbb00c6017c03081d909520e5c46884c282f7067c0bd8ca31b720e7c01782c91b9203f40078e1e805f328c6dc839f08ce0e5c017826682f705ec2fa428784720cec6dd8769072e0e740d68343024905ee0cf80190ee225442a08239067605ec3b48dbb116e06b40a283970b7a2b3c029862105920a1a0bdc019033e15043b9897104720cec6dd817b072e0e740d68343828a15cc56780530bb23724143433b817e0d0c4818477163a0e5c696805282f7006411c872d00c601842ec8573034a05ec5674239873e0c2c2b883f51b7107fe65581ad024a0e742b981ff0bb1067e0cf88c504d2230c11c8857003215040a688410bea0b6e45f88b90b6a144c6f487d710521dcc3bc89710e921d844838a7f15f61fb42b18c0d0a92036c1d68d30847322fc4f9821592e21c6a0cfc21501ea09a400c84570a8205340cf84c5188a1e5c3ca87990e7e265c3a487610bea22d441e88c11176024c5ac857f0a262bbc2b085630bc206d41e983a905fa19020cfc215003215040a3814f0472230445d857f11820b6c3b1853705b61d8c23c819f08d618141858789068a1cfc049423981ea0cec11c43418952110a16dc0bf033e240a11cc14d0aae051c1a182c3029e0b6c238846f016e02f4029839300c206c414182390a050b6e23c84a903b217d43b9877112e225446228dab0c0a15fc44382db11410cee1648cee842b0cec2a780f50682085416483718c421e5c4cb8e008683131462287970e7e265c2fa88b510f2245c45d42158676153c00c821506e215040a0834112061d8c29bc47108de02dc1c98052868312a40ec8cd2842b0cec00c8371042a05041a083430a6e11c423b83c1181d14de05b8053036201841c9846f061611e41a285f50ee61de44b8890711be22dc284ca6711790dc619d8019029615021acc37d08dd0d0e05f8903178e0a1423b84a903b203bc1e084c286830a2c14180b701810cee19d81018202141a19dc2150ede0a0c5e6828a86571a7437e42c789521ee2161c35900c5085600c854082030b240804201801a2f720ecc4a31385069e250843c8347171c3854101964a30a43b8899712a204020cfc477078232040a1cc87050904063108bc10202315c40c87c70d9222da080c81d0f961b2445e40c183a60b1a049c8b5147e22ea018c87d192a229a00cc20100620b0c04983c90682069c08084770962005423c830d003203040338db91b4d006610080310586024c1e48341034e040423b86ad0686312400c82b7028602f42a985d507f2004410a81d882030804018809308f20c34080850915321cd2080c0930792080401881a71a2a129c02982c308f20c340a18701190901e61528852806301e40188015012604042588309034e11dc0608067094a0cac1008479061a36e43178371000e36442ba8de2820301e4100809308f20c342848a991112067c43340f993b2230a03cc0930346024c1e4801900f2014c05b80ef050901e600c809306760cac38680790a9e080423c830d0a1203e408088de8677080404983c9009a11e41868dfd0676050c00a8537156614246ca8bc911bf18241528e208a6f14dc04a8e148fd3144c2a54201812612ac23c8019061a1fa42a883290062080438684a88fd3024c25084ab095211e400c830d0a6e0cdc19880310e1a25fc5e380bf0ea22dfc4fd89ca8e1b050c2358bc689ff072c2bb446993ca31120d3c0930fd213fc23c830d034e369a1b8c3711146222445a8a5b10f10dc640b888710da22043868884834f0dc41958093140a1fa427f84c5003211a453b81a711be3822234c6ad08d22f1a502c7e909fe024c23c830d140a336c64e85f50ee625744b88a7f19592816186809308f21fa428484ff15662a6404983c9094e014c2348019178d) (ReplayFast.packedGroup 6 0xa140c782c90ac6315c08ec74d0f31040607a8285164a0b244ab408b898a11c2036c175023a230c045854f00da09941b68e0280db0474045854f118a040443588c311721f5c414817510ae066c10e85f50ee61dc44b886b716c2204c53a857b0b2611e403681230b6617042df8573031e05ec722412390fa22e41a888fb1812055c262824d05922edc4e7408b823a2314080886b118622e43eb88290aae210470682d9011616cc2e085bf0246093c2fb87730efa0a5410989710c96181c51c880b1c35048e0ba827d0a82048c2b9814f028e350c126408b908221ac45c87d71052115c045824f0bee1dcc3bc87710efa0a5410982670ec2241c4a5864b14720ba43bb85e90b262d644b882cb16c21a6432b88ef093618cc5b683151259022e0ba827d047215040a781471a8e022c3ab42d99082231443588c30fae20a442b8097043a096414d8be1185617dc6d18773011225c44d0860714ea164c2128c4d17a5066e4fb8ddc82d7126424b8656823b05d416c811d02d609941b6416b82d604742a78879116a16f40808867118205d4429834306a20d043cb87950e7e25c435b89d50a9a145c0ab819b059209321a1c24f150a11b43ca411d820205ac43388c1107a0d043ce864b023a093c14a8ad2823b05ac0808867023a214c16c817504fa08e42a0814f028e351c3b1808b872e022c029434182d6040443382df963222d216cc16b116a230408088bb05be153c43c82d9029a099411f828d14e2245a16cc879117622d416c8d7e85bf05ac460810110ce20f445d857f116a16f4133c29515c1066e43388c110421f3c6bf885315922d842ac8813139e099c1dd857b019e063c2b985770cbe0e7435185d903b6066a0b5c34302d605d416f826506820db60a689110a810b7e1a1816b0202155c2fa877112a20db416f88b706e316f4712862085bf1dc44a8877312e205d45e78371164215040a785b30ae20e5c02981470472131430e8dcb0b7a076416f872886e315ec02c436d8ee225443bc890701ea051416883710fa6209445b883f06da22f21b8c77112a2311416880f50ef21d841af8c3d070615fc1b888b287071dcc4b887790ec230f43b889510c0a178402383b309ca237463e43718ee625c45b082d10ee225442c9857f0f9613341b488a10c662d246158c1f0932221a1b6cb5906d90d0e08083430a9e11aa1a1c10110d205ac2ab882f06be28cc43185bd10021ebc0ba84570ee61de43b889710e921d8448389510c3e13141a18a1306d2217c1b8857b0c990dc611c8541029e051c6a381d90e220e5c16f80528687218c2de8801189e21940ad85130afe28fc53f85610dfa085417e83ad0da20e2213ec5350b3e317210ac04707c21d7c39f8a3e82d7040410a827d0a9e37c40b580971856368c08e87ab0ffa37c44c987730ee20d0c20a897105a21eb45b086330706307a0b5c54f02ea0dc2091c16b024605a4511437190c620bc42182590bee1dc44a8877312e220043d7836906e215ec46b437192e20aac2a081270ede2c342b98577073a17640ed88d311de164c46b427d8bea040410a855708d605b41a183710ee2254441288b710f616f41b4827c86871dc44a88621068608745e1437182ea040410a855708d61dc44a8877306e2187c5e1825b08d90dc6164877312e205b4262861d08ce0fd44098a7508da15ec23c824f0a8211bc238814102960e5c1b8879e87eb1ff442783f5108911b64d08971102624942bd890488d705b442c85f510c616f440087790ee2241c4a886210c3e0d444ea84d70a9a145c0f58cc688cf201c11c847915750fd626b827c86e302d402943438ee225443108bc317021dcc4b889970536204c2bd8286842b040410a854f04d60d062fa80f5179d042e08584a9131909ae42c886311c2219210ac0f50aae37c45ed8215023a025c4278c2b1b4637c44c984150ee637cc61a897104d62bea10acbdb105e210c12c85f7042a1dca045c0b501150cee048834085bf02d423842878d721e5c13a8621031e2aa213ec3510ef2241c4aa89d50a9a0b446624123824605aa133c29b043a09d20bdc0cf0d4905d62998018820300bc2bd85350202167c4a285a1016e09f40bd854f02ea099c14682df116a230c460828710790b7e614877312e20b7c30388c485bf1de43b0877312e2181c45b883f042616f42f14175816e11e407784ad03b20a141648175185236bc46188c1107a01e4143c213182505d63b9897102ea1dc44a8877312e218146d68dab0b7a189a0bdc27d018e15ec0bd82870f9e208445a88c3118221e442980790b7a235c609878b0f060844105876112a217841b48c78850f09f42bd8287118a0b6e33c8857054a1e12143c287116e21ec42a85bd13d20d443b88c09098a2b3a143c0b70af6099c146819f93ee181a0bdc0b701de0a14164817b116a230c46088790b7a067a0bdc1d902f6370c33c427d816e32042188267962e0a220cfc47903b21814451878b080e30fa0bdc5f70ee625c423c81d902f605d6462817510ad05ee2fb877312e2181445b887b114a16f46814101805e14d42bd810102f6153c0cf804f07860f341e38267117620f4461821315de13141018d9684cf09a423785f5098a1dc44a88c45118a0b6c42042039a5611ca0cfc5b11902326c0e68247050505ee2bd85571b1635d440d83c3079a)) (q (ReplayFast.packedGroup 6 0x2d41034717857a206a235c56f024907e6252804f08ce01342358533159e07e40d684db09ba3522320c4a50fa2006430d84a51736277c307827d881e09f2228c4af0c821ab216dcd411735022e0458ae882cb06b40b24049809200bc45888c50b1a384416d8049005e22c446288b90a1638442a982611b12049c2c688230f090dbe116852c8567112c4de4271808a1c5c24e40e98c421b3c0f58119198d01260178e11009203a445485bd04072af4532412989261812074c0e9116e227c6d485f50b1a1dcc3b8897112a2002c302861f19f2124c24a85c5165d03a62fa87870ee225442de8dab0c3d0126315802f1c22154402480e9098a04a41018271109a16f422842718a161e1c42a873513d104a622784a1188e10f4048836f01ed03a62508e2d034d0126271802f1c2215441af8049098a2a940944049805e384402480e9040722a445b88d9109d03a60178e1101d201240178e110eae17d43bc89070ee6267c4e0877112a210543c3882510aa16f44de87a90c42187c1a98a19059e1bf2024c4e3005e38442a8835f009204a645488b7110a27e424b858d110a1f1c40c85f50ee61de43b8841512ba25c43b087ad001627742f085c5025101260178e1101d201240178e110bea1dc44a8878706e101260178e11009203a645785bd110610542fa87730ef21dc43b089510f5a01dc31082cf04e10126285802f1c22154c2a885f50ee61d244b8895d0eae03a4024828d19020acc207820306fa0e5c6e780f51baa158445e4049920617d43b889510ed2373c0a28a410592049c14280b700911da648188071a3a04fc0d6804919d20912074c479094607645228c81029203a23abc78711151d365b183228e6b1dcc4cf8175034d1cb60fc82848e37267c4d08b6f0d9d1c3600980948dab279454246b98d3a1b4434acb5314411996147825505d1193626688708c8b02946f2464193be14da2e5cb211085099e13387968b6308b4217457581562d6a158c2b1029208fa29bc149103514d629983970aed14ce69b80528a0f2f244fe450393be185a27cc345012513a63c486c9027b0b3c09e44c38b9e0d542a343f585ae0b54100407399020fd2038c07100e60bba256c00d17bd11b668b8131123911ae1fa8b0f1b25119e4ef861a87eb0a1414180b706850f7626788d311de1254154860887070eec2944343834a014a1a0c77d0c961dcc4b882a913a21822195c971133e165c57c8d1685b30b3c310427d872e0f3a138c97112ba220c40a87c30252125c70c8239877218120ffc2ad0c89069e22781a682eb0c34530801882a30724676413d8f421a92094c8d311de047e24c8c650c1103ce1ee8c708117171c2fb8d8d0ee61de43b8890712a228fc62b83e1059e015c349815f088e0464367406d8daa0c8a01bc0f3006d00be04588c300da05d408f859d005e150443581270202215c4f48909142d047e045813d011622e445f85b511862104109811f025215ec65a4129811622e42da88410aae0d7c28988c3105201b40ff89df074e12bc309862f09c617d43bc8761120e2a4c2e58a6707aa238a08fc08b1082084c461855706be22e445f85130b6a1f5c414885713d21de43b089071526178c53386a9076a0f542bd802f10d6250c59c84e305fe354c204410184720542045c06d02ea040408f859d0a82022c45a88670b7a04a42a78141029621e46a386ad072e2c0c02980eb01c62a1422184710f2e222426282678e120a02094c83d10ce16740ff8a85059a08e43ce8b8310a5022e0ba806d023e16742a08127020204a40b6854f029a05040a58d470d5a0e5c581805301c627946a3839d011616cc5e1857304aa06bc2fb80650ee6268450b8d448117022c30f412982ea01b408f859d0a820404094855682a3053c3568b028253049c2ce81ff051a074c35686130c5e30ac11c8b250ede05446d185730aee043461485b3073a1dcc3bc87710bb204a44d08761120e25440ed8023187a2a14431884312e62f9c2a3423983a616740a389df072e351a0cdcd911889047e08f810110ce03d41668a850f321e743b0864b0336153c6f5419b80da20f410985e30af607fc146817b84ba0ba208fc06d02ea05ec08f814d10360af44bb8540823f27940bd80f5020201b41938145098a371470b8513033615ec4bb85a70a6a12c415e8c5d048a093c07084730bfe0df408f8772833704040a28e17064e155c0bd80f500da05d40ff89df095e184c317840f079e0df40cd41bb950a216a0cdcdc50bea144c3b987790e92241c2b08569147e1fbc0dd81e7022e111c367827110020cac0cc417b82f6153c0fe8797033507f64cb873f13d236f20cdc19b02f506765428842833704040a28e171b8a144c2a78e1301ea19920bdc10100da155c0bd857b01ea30a43bc87710ec225442f18a85042620ba0bdc35f01ea2c940ff8bdb1852390414687790ee21df43b0890712a2192c61e8145150a06746e281eb105e144c2a3821315260f842f182f1076a18cc2748c42820301b4017857b0b3a25dc29a80f5016e12c415c88f5020226145828289059207f40c7862f02f6003c26d847306fa048c45a88bb18ae04742b2417b89ba11c2080c06d005e25dc15c84b1016e1674080854f050a0b246f5812393ca022c622410180da00bc4bb82b9016e167407a857b020222d445d85130512) (q (ReplayFast.packedGroup 6 0x1240178551010615ec3e880e9089e311c0d38bed011a0dcc19489650ec6073c2628a850c4e219c164835a81d31f44063857b09c620843e7860108ae2224073c0870a16105450383210b7a039c39e875d136a178c0ef82110cae130c31940e784a6021c4ae89a1141e0564138408b851e0bfa041c049094a01b445a8187005e154c0b68551003209f430d828d1aca0bfa036c187005e115c036857b0106213c12d85f70ee61de43b8899f0e921d844a8808b0e0203d445985291756178c5938a4b0762268c0f08c710da20c52045c1870106213c12d85f70ee2254401785530aa20d7c024806d01d2022c0738da90c3d039e024808300da00bc2a9855106be061c074884f04b617dc3b88951011615ec44f87f90fa2031c4a588190b8a039c2f6850f126230ba073c84f04b6227c3fc85f70ef61c9c3b9899f0f8e1ccc29481351b52243c5f78b2e81171f44063884f04b617dc3b9899f103215ec0458885089e311c0d38bed01d6039c046830d065211d422885310e5215bc093818106b5022e12d85f70ee626844ae8087011617b42f787fa811717dc3b9899f0e6604c42944083805e154c2a8835f0092061c03680e90af605b422b812b01ea11a4219808b084217d43b987790ef60c3c091899f120e26740208d17137a096c082808305ea028c19180350caa1b62045c5f501ea142c3bc8771061e048c3b089510bc2022c24884e515d2221a219c02f0aa201240c3855306be01b4074812b01ea11a42bd84e313d2048e3b987790246267c3b089070076010448e8d170bc226f409683d508120bd447243fb889e311c0d38bed1b0d04ae01785530aa20d7c024818700da15ec0b687d1018e04ac2fa830f8b7a1dcc3bc8123133e1d8448389c1123a178c2f089b5026a077c48741238b7a1dcc3bc899f0ec2241c4e0891d1a2e30f42f089bd026a0ec4091412b8a162f0c3fe87ab0256212c2fa8a410ee61de44cf8761120e178c5c589b5037a33943f0412b8f561ff41af84e30256211c22781a706e60fec464412b8a1617d452087730ef2267c3b089071a2e178c2f089bd064206f4091c3d5186503a62bd816d08ae11e425586ad094a1694380808b109e27a43b9877b12ba26844ce8432811705b441180f50ffa212c42888470bea1dcc3bc8771133e1d2457e8761120e25442c38b270bc626f46228cf918e2078436886fc80db061c024802f0aa605b42a88457003203a438080f500da022c3e3884f1166096c2be85f714da2eac3998aa30ee60ec41eb812d0e922c9c63882f71655022e07a812b08d2022c2218bed0245022e317808b051a1862095c0f5034e11a430d828d011727a407a87730ef21dc44cf895d13421d844838951138230f44de89b504b632a4045830f06323114095814488d321443cf85f480db03a40178701030e01242a8835f0aa611e425584af094a11a407a816d11ba209432888811012221c42d825b0afa087453688cd12b22eac3fc82f916fa0ec403648258ffa17d43b987790ee2241c4a889bd104a26d246ecd651a0919464f487790ee2241c4a886511379208e07a85f50ef21dc43b0890712a230f44de825b0ca2022e04588868ca327bc2238c4481d300640c38049005e15441af855302da03a4427825b0bee1dcc3bd895d134226742198d071342257413e81a7110a25ec20a8d6710c6087459a852514c510ce12d87c7103211e425586ad094a22140d9889f010e27bc025843308322db419086510cae00d408280a281d300bc2a8855302da012400c882301d123460f58be6904b207c53240e981d209f468340e99a0e142c0d385f50ee61de43b88761120e254430d8d650b7a26d461e8a851b66130c0744823830e0124017855302da142c25285f50ef2241c3be864b0ee225443b08773095611e431787b90b7a26d44de8c3d1046207c2e548239662220456c885a903f0f8422380e88f7312bc6b2861488d336a4234479f8ee61dc43a48951164e292c1be8a2c8eef063c48a42ff8b7a142c42987cf10ce0b3410e8a850f2e1e5439f85f30d6e26d44de82ff04ea045c65247699aca13e6257861286eb185402441cf8f2e1e64558873f0ec20dd20c4c1d3039e0622228c84f1b8a218c12a828f043a17dc5f0877301021adc5d880f087f716f43b98779133e1d8448383758bc20fec28585bd02ea26a2143c255109d081e166828f043a0a1a0c3c207009200bc2a9876908a209940c3862f0c2e184c15a89df078613e41ba4187805e154c103876904ca012422888bb0afa22d42de850b030e0ad44338a850f2e1e5455887490a561584093837d06eb38ec1214187805e154c40d802f0092186c56e8617117615f42a885530292061c1ba805309ea0f0c2374769840e22d42de850b009200bc2a8855305b618bc2528641009e07e423388670af62a143cb8ab10a561c5e093871689f315ec45a850b024e14ac398895103350dd645a850b024e052429580530e62103c1e5892309f20dd21acc0b7162e14ca103c049005e154c103862f05b617d43b8895108a2185c15a8cf0840f0124252802f0aa617d43b987710e92254410380f50ed20ad431083271c2e13141ac8b268ed31c0430d857b14821cd6093881a840f00bc2a98551009217d43b889510ee6267c2528641009e119c2bd81f90e2e049c09f891d1b8a188c262880708e2) (ReplayFast.packedGroup 6 0x145c45688bb0aea167410386ff0d5e0cea2bac8c3059a087441087cf1182347c5a38b21077612643ca89710d6e2e6447445458d42230a26cc2950997087447c433b810e25ec686823480ef132c45a802f044a01dc25287030a16144c45688bb0f1e2c0c565833a80ef1c0c46088b510ce132c2718889082a20843e7845700ee022424c8a010f4101de28b85150a2610542ba859504222d843c4878b0f061c243b086b500ee11342a284d90bcf16f4694454587ca0f5c2f344d989b21c6438e89910cda02ac1658de480ef151403b457598160a3c10e89fd0f061ad431c867b0d3e15d2381c867051e087444484150d021c0a472c089092210b2471c591026a2472265c867044a132a470cb61183d237e12f8c068db729a436d47c584a61f1246ec10718c123461f28ba880eb01d44ee435986b2014a463c0bf00fd209626b8cca90470d54499481f8022305a3fdc0511ab11fe624889c8825f0894097415d8a2e05722aac0510aa91fae10e8e4281e70eac07947c180d234fa3cfc3ab18e1182e184860a8037075c00d479191de195c469815d11d51e3e2ce853c89971f3c41088891146132c429415d8b8205742a447758b82329c2a447698b7e234a3b1c2cf0ba2189a1bcc59d0a760de429e41018b3a040429e47578c1e2c4c4ef474f878616ba38bc21d0e2e2a12381c6ab11f11b1e0a6881a8d63051c63b44cb851e087420a8109010e094c4d388f90e060b2c35586b11342252c39386c709960bc4469821116e51d362038aa686f337f40fd83790aed1ca65af89b28e2f2e7c3cb4713914a227444f8787114d1b2e3ab88828d5b1a643c7864b0ee91a865908b350f2906461aa863b0c7219f432d80ab052209e40c88666812b01f407080948cff21342be88508ce3293c416466f91ea11444ef46558afa1e42328cadb0a51190633f89d48c6b16f446245ad8b7a22c227cc0671b3d0fa607a85b5117d0ef61f483bd043111b618f887c8897105418f894f12721cf42c8858f089511a65d1886a88972574215844b085d11462d384f8889703641384433811204c2202c7470eb50fee08488a0870705346574375857614da19dcb0308e2074c17fc0e300a50b1e17481dd0d410b161db8382852f052c5c7427d8a261faa101c9f700b107e647f877913d1073e23c8cdc834f22a44ea8872830f27dc4094175809a0cea045c9070ec2170459181df0bc501262e088d2805f01b404588a7005e22c445c850b118620a4024855106be154c0b6862f02ea22fc2be85b5030e215c33c89e914da1ccc5d587730ef204b409a8405080225743b089070bc6299c10582f50e9a1f5c4148634830f22fc2da88b10afa230c3eb8225012622342fa87730ef233444cf8761120e37642f186a9063208440878d2282eb22c445c850b10520b6c42b867913d21dcc4cf8175030e15ec3e8812b0e66345c06384b110d60a3c14b80810262110c446418785b6215c4f4877b133a1dcc4d0895d114e22c43eb882906be05b43e2888d0956184a045c02f00da154404588bf1162230c0c38713034d061e22b888d116222fc2be88b90a16230c3eb8cf31bb617d419083190ee61de43b88cd10e921b3c483894b0fda044c49a8b2b071103a64f1874a811701b401788b11172142c461882900921544045857b0fa2031c074885713d21dcc4cf8175034e11b444640e9809200bc2a8806d1186022c3e8857b116222e4285855304c21c5c399408b894a00640d3827d111a119c42b86790116021c073c86b051e0a5a049c4ab0c2e184c15a89df07960f0c041ce3b088501b60178553009201b445688a90b7a154410188a90b7a20540b680830e0222ac049884d04b617dc55187730ef21dc44838951147e207c3544093894a09842fb877112a2315c1648e29130a1af405b8ae918ae13141648e2919861f6423740839152020c426825b0bee1dc44a884a5115216f45428861011616945728ace8117129400c827d1acd020e32081f91c52274a036c02f0aa615441af804900da061c42980830126022c0738add117622d40b6862f01d2222430b8d9703ae0b1402982bf061a0f0c66b82c681d3228c08482530afa20843e780871b222ba457787970f2a084433881cf01462dcc3e040e7914622ec2be88b502da0bfa045c083030e01240178551094a0fec036818710a622240438049094a138c0178083117615f445a850b10421f3c300855302da115c20a80e7140e0c6404580e886e71b2c62b409380da00bc2a8855302da01240c388530106006404988a3117615f445a835f0c5e0bfc309430f892204c217fc10904a616f441084790956222404381cf0cde1c8439e875d0f2a028c4da85e3169a00d40ef85ac839f094c4cf895d13422bf448e8a0d026206062f88b788127069c4448087116a16f4129809310ce08741478c151509024e0d38889010e129445d857d116a16f428587cf082a281c18c80e90c36359420783cf06fa2c9c3a5873f0896024a074c415118e2bbc5aa81df043e2872045c41504a622ec45a85bd10421f3c262846f06fa2c9c3a5874f0dfe1cfc476864b18ce024c46889b4810701b445a8187009200bc2a9816d010603a4429862f0256022c433412b8fa212c4091c7c90c2d03a6041806d116a061c024802f0aa605b43178375051a1da417f408380da22d42de818710a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x352a58dc8a716ae210258cc04f15ba119a58bc0eb03a608f415f4b159ac21f742d48bba962716541538c12905b094c12e882c961722742be88a095df2bbc42646ed8dda2232584c3851abd2bf620d889a95f30b3442e4af380fe017a52fc86b043a215a10bca5f111901f615a8c9f051201f40708216923715f4527875f132e28cc48d885295df211461b884695d7145c36781190a95298e30b8a630c292aee15e8aba92bf257c5904ae5899a215a07ec0fd09bd2b8e16489848983130430d43c1840216745cd8937000e03bc1e04ae18c2a185c2d487da8c17182c1f8857285cf0b9c5f94ad982b2012c11b82a3178924ce499884107b22ae256aca19062e23ba569c57307e215da567c2d5191d01ae1098ab90af601aa376c47b1135065e28583190642008c39f8417136a16f44de85f30c3e04643ca87990d9a1d243b0845f187a0f6c31c869f0dda0e2c2be8aef122a065c0da416f91c616440b74ac98b7a19ca55dcadd0c292ade3a688a69207023402f4807900e240c02f4ab3835a0a2228ac51516c909ae135886681f303e44604aaf89662d72554c53d0a76053c19c8052896f024425b843e953307540a940638c0a2312030cac10f85017e02f806300c20032058c0b108e925be4448485112d23f61d98ab891cf113c5ea40f797fa03da40fc4d31629020e25480828ea3153c4df471194e225dc25d82b90c2d068e26981a28d871674309853b079223f22eec5dd05e112b61e5843c886310f421f83cb0bad085e15a8d691985080615a86150c2e24dc4bb85a901ca10c40a3814280d733fc56a8b8c802321cc2be8876801f2bcc441400d9a260804008800d001e1c446bb806b042e12b412f85ff0ef2241c3a88b591a120b3c361881f09ae235240fc7510402085c256825f154635da3a8c5bd1aed1c461008217095a097c4ac8d768e1f27142e783e10a9917462f7821f0c722cfc33385d10a9109b62ce8c00842f09b46bb41d183a2085a35cc41b09a62ca422682fd071509b654c877112a2004400788e7001a25bc16482cd049a1c44132826d1a2617642de861f09a61c3c35c881f0ea125be54c877112a225bc6894aa7856a1b1a54ec7d10c352a662fa82008e0f106c2698706951f12d421f4a87889e12d45ea4869809a06946a846b98592003400780110d86239c167824d049e344c100851313d21dcc3bc8aa30e921d8448384d7140e152468486b911a5207e1648663034a21a402983970ae225142d1881e90d335dc16488e7009e02dc43484c5049a093c551820094ef223424788c48b9302445bd44c187920914218843b098113fe1c285c90ac1006e00d80ef09fd29d600d80ef0a8213fe1e4830909fe014a066c107019a0bc24afc95f0f35060e2de8183099a17b438347f78fee2312539c41515c519d633a80a294132f1c65f8284931f163c504434f824e08da1a5c133131d06f61a5834f11a90416240810482df24742f18ce5037a05bc3f04a718c2a184c15b87da94d7006c6b94a65911a33cc2174a63879a1302530c8b50d5222ea52fc417113504c6098842e878325142a0814f028e351c1e0805294b70f4c2b0446d911a11b44584a5593e6222251fc6a3033105ee109817a8ea30044006800f0ea128b620485e091c3164c639407580ea2ae219dc95d13420cec215416b96c205ac4704a23839206c2503c2110b06178a502cc3d1302178c2f08c6900f510162be85bb032a293c20289149403020464f49fb863e009a4f9c879063e22b24f7c90f152501c6038807b11de0a44174480d901a17ea35ac34d0d6926a630b89a90c25278e436891711091d8e3b1888093bb02d458449d98036355a4e9c54f1539274623389df1aad273e0a78b8e9397253c44e49c98c66308a3e6cb610f9a34d24e1c97700a6186c0e9853c938309fc3ec861a93532b7462549a78ee625c46ea499393c2185a4c3c57d0f471e8c2fa497f820e0baa4abcaa10af12556535861e927318242c68cd88d971b2c1454933949e2102498c5b710ed24b65d288b0924b068414449238b6e15f4286811d8ac20474310490990e228ec43b49058b6e221a47fc3351ac923ee289856291f300dc28248f58356198a0aac1d502a921a66078470903b06944a28576902b1634458424b909e215c12588548f731f2c40e86a48f1b1f0c40a86a48e5b1cb41444763913a21c461b88a08e47297c51f471d8afa293a234c61b079e3592095c12b08d11c6645885ad14251c0e1ce84748203040444245338b3e14ca00cc541003214f2365cbc703611ad603d89f488a323d42288d64820b041427646a18f2e1d7c39184ef0c4e0b942f4469998b223ba2bac20b0bc511a63dc86128317142c20a870b06aa1c8c3af879703161d8c3198c1d0cad0cee219822e840f218c2348868832317a42c7840882031b2c44640778a9e2aba036c8a300ee214c43388b51112230c0368d910322142c289833b115a22ec08088c08323214c4618d91116a222420a82cd16421e543cb8709089a228c3cd8727146a1bfc22b8207118206442a2c62f0cdd06461a986b71112105441087cf115a2cb43678221032113ae5e18a128677145c28a850b052a123c30487890f1a1bfc3848727197a260414084eb18d22cda103c48f14aa1a6203bc077118601b4433821d1112105445a84c5051e151428585130a2a) (ReplayFast.packedGroup 6 0x146c10f8b50836315643588a0683531d242288b151136358441487d70c2a298c2bd85a901ca1564142872d05120b240d8818f05d204341058211161206a2169c5590a3e0b4c42b82b51576185430b83cd00a607544ec81cd00fa0a24049809485a714342be88290fae09542fe8a6d0e661dcc3bc877b0efa1d243b0864b05a609a441487d704aa29b428685fd0ee21a0417c877b0e4e1de43b087730e9226842be8733025a04d431e80050d461b6418b87a316f223741914317975a0eac3b442d3825a04d4286857d04d208b411482d30f462eb418b83ab0b7618f451f856685a714342be8269020e0bac17886610592082c052828b05a6063c36081a90ac60f7c02b430f84d2230c41487d708f2358445881230c26185c45f857b03ae359415a850d0e9e0e9c1e588570cf21ccc2fe8a6d026a04b43b98749061e22343d1848111362c7463a47a38a1a197c32d86a30c720bdc59387698ace16ec0cc41238246184a02ec63f0cb619f402e86388ecb1fdc30488c481a7034c06b80a2832f31040cb87968c171e3c2ce876f0a76182c2bb474d939a229a1d0c5730aee0fc41d0473b8fe617622f3c4850bcd020e04185e88e370a0c16b82d500191c0e51b88a68dcf325c3b2825d00660424203899d0dce1c9c0518b8d0e9a02045154345868a2c02371c5b711291ac61f488b88d432d8c4ad46358c6a22da34ccab710f9058e03481631b8119d62db8b268c1b2fb450445c98486053c371824085f70d2417d8098897f1f7415d87dd029e12fc12243318662150225fc7dd029e12fc4bb843b0a81130658a85c90fba12ac306814f098215022e4c6bd0b9225da2f6c0510b4e343a2f3c4d312a9173e67d84448b7f1cec48b45798b821da22b7c58d00b115964f188868a97021c43f45358106293a299c21f027114662a581ed0a8d13fe2458b0689ef17f44a98672895319f423140498b7e176c34c804888e7195c4c781350a6111ae4e285cf19150fde18f85ed19c2282c09a812d16da195c1dd87f087df07cc5b5431b9296101c2668825180a1a8435a85c506350fb626b898886e32c8c5358b9a86c3132423d841715921e5c37f819708550d6e3b089070bd20d8453340bb8432019c1f680ba849304b412487a886b312ac68341e387ca078a197c407146e17ac02381e383c618ca192c41715150c6e319898e85cf052c3ed4085810a27fa11cc5fb0ee625c424b823903e90b661958dd285871644150813512f90b062e282d8849317b42f8871a84072b6c2958529025a2b520ecc945155106a62b285670b7616e428c41a392420c920c3c675085905be5ce88d082d3010c0b740c38a26068a047c51309fd017e047805e816702cc02f40b98172017a05fc0bf00bd005600a80c2818b005406240138026030a0a3c843105e2a444ca89e88283105c241831b151501b62ce88b700da22640a0877112a22b2446241418bea230207ec61f164237da041c75b12a219ca03fcd8f110901b603f859d00da23144608dab00e72a9445b406d80fe020c2ce8073128a15ec03685f50ee625c43038605051a11e42e480591bfd02d653b88a680db22d403688c3114605d419b80b1830621e2046c8c50c6a33ba041c59d00fe01cc2bd8083011a23147128dfa811b023443588631086217c2de8c5513d22eac551877309ca2a5a046c18710ae212c42787ab0ffa17d455287730ee2133c4b8895118762722041c59d00e615ec0a3407f8b4207640a0859d00fe251403980830162017c05a808d12ca311c27b82c113b902c64a285a103b226b40588169001a03b407e416983b20b9a058c56f016235c203fc5a100e60504041802f03b225140ba80910a7201fc02f86b1048a038c124846b08e901fe04880b500fd05062ce80730af6051c2ce8073128a031c0b48863110a22dc45c8daf0ee61dc44b88951167205020b4c57b02d221ac10188c482d327dc0b485f50ee225441b841698b7a031c2bd860702d21ebc400885b0bea23843bc8771154a1d844a8832e82d315ec30285bd16c205a41d987a282d316f4063857b02fe05a46588c3c82ff1edc501898082d323bc2fa87790ee21d844a885e118760c5430f41479182230c43385e71169050661d88e116c22cba092c0b500bd03f60d4859d00e615ec0b48125028e37c46fa882d07ee1e12076c1411c91020e1cf8331010501ce1ac8945016e01cc26e84db159e0032039c07301da03f40bf88a310a62ad4444417f81da01cc1ac894502fe0b0c26280b70af60d6c33c87030c4611e44ed42c3816e15ec1ad870308f200920bfc945016e0b240bf828d050905fe076857b033d03f61ac8945016e168407e40ed80e616741ac8945016e168445288c101da222c07ec4a908ea295c2b780fd051503b642a84c5016e05fc1ad870304aa11e407681f513560c3443d807f05850d6e05b8acf001a2c4416b80ef051615bc058417f86b606b469e857907de05fa1acc945016e0d641ad8ab301de11cc1ce817e86b3251405b8967100e017c07688c680e7251405b85a106b215bc23b85a1128a02dc2cf8c810e5a2c44039800c86b314cc29a40739946167c4a28c8100e60d64076824704812ce620a87ac869f186c2a1828d069d2cc62f8842c884717b430284230a51099e269826719812cae59182b70f921f743094b238c2e12fc48c4b1d97da)) (q (ReplayFast.packedGroup 6 0xa6c10e806f0102156a037c1d9101225c414d88290c1211e421f8443061a096c2fd81f30ef22044372844f00dd07ce2fd877b0e4e13345a04019810208d4093801883b3268426c41cf8a4608220dbc337089e11020bac2f9176505c624589748257094c42b40b59082096446140a384c62102035c43b086a1722031c2f7071501262fa89490bd500c6461803100d621f402480a3116204ac19b80b513ee018a095c8b1118a230c45385f50ee61de44b8876115da226c01788d710ae181405a81750a7e07640a680e5917e22e45628840814700c40358049118a230c07289f90bea1dec4ce877112961de43b0877312e2231445380b5092612542478479061a20a43eb844304c20424040800b0146196c32986d7006a0c8c55c84e51241039646180938bea1dcc4cf81f2809301ac01888c50b1a22c42ca85930af621f44618049012617d43b9895d005e14ec1868da0812702d444688c510521f5c44d82170bea29f45458773052a0aa436686570cb619dc36b8170809323142c688b10b2a164c2bd88c3114e20a43eb83370ea226fc2a088b9108200bc09385f504be084c3fb87790ef625d43b086470e4e0aa40bb804902b627ba035c03111860d7c2fa877b0e4e024c45880e50af604ac42b806b00321fdc34c406b914e17d43bc86e50c8e1d84203814d00d62102095c8c30bea1dcc4d0897106be231412a82a50256049c11b89fd010211e46ef80b48257230c2fa877312e2231415280190ec9039646180310bea1dcc4b888c501ca235c42b40e5812622c446188a7006217d43bc876106be2c6c0a6877312e22314576889b005e27d4102803904ca0632049c8a7118600c42fa88c506be147c20387790ec216343818d8313ea082c108809308da0c340e789f8812716342fa87790dca1dcc4b8899f11e20d942948d170a620f8c28885d311ae04dc3458758806318bc46188a7006204ac072887d0456147c2fa8773133e024c446846d1bb206dc16d889a8127229c46180e510fa18bc018812b045617d43bd87270ef21d843b9899f0a3e024c1b8889b117e37642be831d10fa229c4fa821110521f5c08486990e9a12041978656845721ac41487d711620f0433788bf113608ac45c83e90486223425f844301221b9c4bb8aad1081090e28984170bea06dc32c8b510ef208841ad820b037908ae337889b061a06dc44684bf0672140a0f8c09112ed06de23d832481cb04ac018886b0c5e230c45387d706be03940db88b1078222fc0f8888d0dda085c45c85f50a260fa454587790ee21a0432c876104420bd45d68b3683e30cdc25f8443012225dc4c18618836f04ac31788c303e222341b889e70a3e376445f88c306be229c2fa81b70ee61de43a488bf0a1a15f441488b90fda022c35041f19186039444d88a70bea11ec54141bf8a2206a6110868081cb04ac018886b0c5e230c45388290fae115c2a282db012622c445f888d0bea1dcc4cf8dd901ca06a46798668836f10042dc898683530c642fa87790ec21dcc3a4895d0afa143452082211662001424886ef178a06dc50385670b721e7a072c3190ef21d842be850d1482049c41487d70102109c3348221048a090c50c828d049e0994072893311a504ae018886b0c5e230c42b867914be0a3c095888d13d21dcc4cf89a1142e08c40d480810db622c40df81f118ea0d64186857b03e7345c45c41f19186229c4f487710ee6267c366877b0e4e268450b828f0462297444d835f10521f5c60c894b083600a4340830303e6149422f847d08e506fe43e862f114e00c442b88c30cf2297c095888d10d627a43b989a1142e06a436d88b116462b2c2ac828f046202043bd87270ef21b943b0899f1052006c0df844308f21a620dfc407061a10d41b286130af6345c5a18a3704160f8c629401b887e110400d833c835322fc018862f10ae250c461867914be04ac446886b051e06a445885fd14da14345f08773061a1b3c0408c7515f906a60b6851f14d2226c45f828f0fae22e435889e91ade1dcc3bc841f13421d844838a071b6e32a4318412b90d60a3c63788c28247167449b86c317ca184c53a854f082103963be864b132e082c65382cb0b7606540f840318c5e06a445f812b1656085c44688a7061e230c01885f50ee62574216812304c20392091cb2b111a031c0448919056a215a072c12b1656085c458888d114e2a2c44d812304d220a43eb85fd0ee61df44cf895d13421b343258b2d04560a3453180e5037e0b0c124805c837f09a430088290fae215c1578985037e0b2454f422b842e22344ff80810bfa1df43258773133e2a2c41487d70456215c15a8c9f0c2a298c093857b01ca14ac4c28511059234cc5e2422b934225744cf82c3067606c62f8821f178a10aa018c1a9117e229c317830f04d2230c41487d71ac211442ce86db126e1b0c1e0889b111a085c1468d6510ae19e42fc83a7121a0f2454589ff0ee61de42b8826d17ca02244d086cd0ec216cc2a78127006208bc108821f00b906a6453862f061e09a446188290fae0b4c4588451162a080444d888d042e215c33c85f913fe1dcc3b8808912ba1b3421581a904560a845b486810a36017431d83ab095106a658a888d08a2085c10086790bf21dcc4ae842b0efa192c3bc87610d9a215c4ff8089113609a441487d7035235941d381b100ba) (ReplayFast.packedGroup 6 0x17dc3be864b0ef2241c3b989a1045e25cc10f877502be152209dc87f09321eec24b859504ee1a1c2c68897003a04ec0ec8139043e356a04eca73085d007612f876d0bfa084c3bc877d0ec2191c325801d0c7e195c04e82e91a6a180c1368a4f15721bd41ec81ed0811027612f82130bfa1df432586570ef21d8431f8647003a1db431d8c0d152609b404e86f5062a0f5c0f586330811027612f82130bfa1df432587790ec2195c31d8a4f0c060bc431f8647003a30341218a930ee2252c539844d07aa02744b582d28caf0aa468c463b84be17f43bc87610c7e084c323801d0c7518fe2c988fc803b0074010817c8c7707bc31d43e590fe0f941f1880c8c77097c2fe877112961de43b0877312e218ec55c859504860b4c1f283e314e611320f6c25f0bfa1de4323877312e2084c31d81ed0c6518ee2ed83d90c0e0b4c15382428c67098c5cb4407880e257a173cd6516060b9c3c744838702120c22f414b82962f5a26ac4d505a518c61088b128bf32bbc42840a989a6254435d87ad0ace11844c880a88bcb029c11145d38a2e2862065c0cb015117464c882f681ef31fc3da40bb81ee0f1405d45cb80f60ba20c9c7470d0215842b18221070e0e040c983aa8b93286431c86f50d3e10240da85e48b8f0c842418a4c8af31e5436687970dfe121c21680cb08c1159e40782f68abb102402286f88ab707742134545918222ec45a85130b6a244a184c3090a75150e34e82f68a7f02241d5453d9a72176c505453590e2272c44f4525916229b445f4523978619ca28dc2590266258a281c2cd199913de1538b890f0913a62e182f689cb01a43ef43e79c720b6a082c3e70e3e04120f1c1e30485030e1a880c289b306540c98426895b243c2f044a98dba0b6a1edc2990ea6166a1d4c5bd0ce61e5c3cc873f137a0f6c3b085bd011617841d481b888bb16f429a4459950a097465d43ad827e32ba1c4c05f087d085603882f683730b4c6214173962e15020b3c5cb10ad000600080e98a2616f410a861f0f2e1e5439f87490a8e0f6c13e400193ca292c074816705b61a4416886ef05ee16f413e88fb00021e243c5873f132e1d843f785f70bc6045c0b9815e8003181c30280db03720eb422c826d00020e220efc2d30de5059e28985bd03be1e6451e81e103ce11740b341df8b7a1d8448385e303be1fba24dc5bd0ef21dc43b0895103c2178a24ac091039d124e3eb87c70b8e1f2a248c1c30903036c17c447d80ca0b5c365447b8f7a1812239c8c31162363445c445d8e5e1d72228c2a312fd112e57a888486cb1eec1b2889088830b4c1214205896612b4029416182c208120ecc16103b106c60b081b080bb058402e43f782c20fda21ac16111a910ce0b08578884f0584584431b82c20c6a101c1610405078e0b081e285b3058416c416982c205a2212c161131d06f60b081bc883f058456c441182c21742200c16118a50fa60b086b887bf05845e2413182c204c21eec1610fc10cee0b0833a8793058435a416b82c205aa1d5c16111d10dfe0b08790831705840c5407b82c201ea1b2c16108950d6e0b0843284e30584138435982c21f121abc16109d104f60b0813c865f05841ee40a782c2029a194c1610d910c960b0837e86470584594417982c205e218ec1610df90c5e0b08c30861f05845f3430382c21e9a0b7c16102dd0c060b08bae85f3058424d42f782c2234a16dc1610ccd0b4e0b0863285a3058433642af82c2197202bc16100ad0a6e0b0863e8533058432f404582c2011213bc1610cb509b60b088ee8487058432b423590721e1c41b422b8dbe0d5a003c14d000e150a08ec5c70e460bf408e41ad95ca212a05cc1ad034a02e4057839500a5085e033871a841324e430241f382c20074352416182c220820e7c4bf08860ce44ef8244836f15f45d541758166014a0b0c2610bf61de40b0882880ef099403b41618ec230f42de8818816b0ca421e409b8b6613da037c0530966266a017cdbf146500664d0829b043a006404d8abe8033006435b897105362bec155860910260eec037848b0042197c351816108ba1a240f9858d1342087411282690d9e073c0b6812f1bea025c05a88b117a608c42fe830102ea02043bc81b70dca2fd443e401983e610844b8829b0c12204c1dd82ab00de26841128019042e0084017816d04b2025c14c84e3093500be00c821712e2204c2c6829b0c120aac57d86b7055d0066134822512e2204c2bd858d0536182423c81f308420eec155806f134208743e78897115a37d43a8802f0a7a00640938805046a036424d84e308a907ce4b8806f04da1f3c444816b0d3619dc0ff88c303e60a6c30488130d6e268410e8243046a109411586cf041209da136c1f312e2204c2c682ab05362bec30486b7042e09b4446812f055f090c06787eb02c20444646869e848700844b88813053618241dd82ab15f601bc35b863f0cbe19f4351824284db085c010897105362bec03786b703fe05ac33b869b048702ac0b0422b92e207fc055421785362684667420985a215745c841f392e20a6c304881307760aac03789a108ae3264245896f111a1edc32d812f199e25c414d86090916204c1dd806f0d6e08740f9820882c30a6c10e82770fd6079c0b0420983b21b3a102c7cf11a907ce22e8bbd02221faa0ecc1c51912073a037c8211342))) (q (q (ReplayFast.packedGroup 6 0x15720bcc0ab0c75028644b8261112e01f40d885f50efa192c3bc86470ee62574448801d18ce06dc23c81f5148a0c6410a883304260bbc050817902f908560bb8899015621241ba87da836f225c03e85f50efa192c00e877312ba319c3b8895102ee226405588490f761af444d885d127630ec10a41b1912e0984055884902ee226444d801d112e01f43dd85fb0ee61dc43be895d12a2192c49d8a3d18ce225403d82e9051a2c0c23c87db03ea068e18689ce815705dc44c801d112e01f43dd82550bf61dcc3b8877d12ba25443258c67034606c444880ab0972169c30d889b051a24ec2e541b18346225c12a807d003a17ec3b9895d0efa192c63389a1133e05dc27187bb058606c20d1c89700fa10541d380ab11220c844e340ab912e02ac42e81771132359412a85fb0ee2254400e889b147a2254581859d09761f6c1ad81a5103a0e6c38d4177803a06dc44b807d0bf61df43258d350ee225443b9897111360b0431f401d803a18ac03e8897036e17ec3b9895d084205dc42481a308f2152c52241b184e2283a0d1c1771092007444d8af9059e180403e8897036e17ec3b989a112ba267c20a84e30f7608f4146860f1aca0e9c16e889103460b0c1db827103610b7628f83a71092225c2fd8779120e1dcc44985bd1a120b740b68b5906760d7c4eb85570c16225219dc95d00fa1eec59b897a85bb212403e88970bf61dcc4d08421106607a443783350a9e152c1a741e98ee225443bc890703d108f644d807d112e06dc2fd87790ec21dcc4ae87710c3615ec0d18b0312ee1b8c0638b391409068e0bb884911360b3c03e8897036e17ec3b989a112ba267c20a87bb11220b0c27c836305ee319416e826d18d201220bbc89b15f20b3c03e8897036e17ec3b9895d05920ad40bb861b112615ec300807d112e17ec3bc87610ee6257420a84e30b7a13e45d582d3140a31a437980c7081225dc1b2417788f21f6c52280810aa900760db801d1132068c0bb87db056e0aec1d041779136068c0bb801d113201f444b85fb0ee626844ae899f082a138c3dd82cf15f2358415a8d65112221241d382c306c62aac1db823d075a06c652281b106750ede3c980890a4e107a1b1c89700fa17ec3b9895d082a10843dd84f919ce0d8c16d41a3803a22640d1861686c704b42a581f88347007444c88970bf61dcc3a481a282ef007444c88970bf61dcc3a4828d02ee068e3ed82c911362be41418b0f15c2063c44a86e3122a22420bbc28d003a185c44c401d80fa225c2fd877312e210843dd83b7051a0aa41538295054a0b7442e884902ee007424b8bd107ca04f444d417780fa225c2fd877312e2257416481f514fe291444a808115ce0a1414180b90c0a0c3444b85fb0ee2252c3bc86470ec21eec2bd858d0b26224413682770dae14ec2a085711c8e049c2d9883302ee17a40be81eb062a0d8c0d143b7912e17ec3b989710c1201f4210801d0c0d0eb6214815904e108f6545852d026a09c20fccc83085d01f60db807d113507b664083390a8208f4221407d912616f41fe87790ee2254430f89070c42224c2de807d16b20b3c3dd876115260c546848a1880fb225c2fb87790ee2241c4a88893058201f443781e98b7a0fb41a889d502eb153428b83e6805f0edc017414b84262e140998a89157101f6449887f09c6052c448850b00fa07a40fc84b5113607b444b8891112a15f444d80e90b6a217435e861b1092246c146825513d205d46c6849b040b087c1f341f988f622620f4c891112608142278893112201f40f484b3016a226c30d81ed10ba1af46b282b90666173a0f6c897059a12420f4c051009a07e444c81e9153a119c15b83a080fb224403e81ed0b4a08120f6c07d112207b4102c89903f31e1c44d41ed896615ec44b844f0b461f4444d85bd016a07e446f8832816b02d40f641f9912e081422283ad061a21240fc8d16840b175c075809115660e8203ec44f0b562b74102889703ae07340ea889b00fa2be4248c1b712b101f644b828300fa0b246fc88488297224c44b887f029615ec24885a90b42226444a800111351246248887e8297052c248c4b311cd052e19b8897029620cc12f8541089e225c093814f10922a1c60889e9113202043b982a518b5052e2a7814a88f7225c0db85fd0ee625c44cf851f0f76225423d8cdf144e0b14248463f836e225c3dd84150f420f621c4c0b5071118ee13288488a3308e4405813c87432124055885c86b70d0c1d04175912a225c448850d0afa29b45f08733061a0d6c6c2887e817306ac0d280b9001a0e443e0817487fb17f444b43eb81aa0be2163c97907110abe61d82d302d50776285846b05b106de13088968223153c3d8410f93da15242a3810f061d02ae13480ab15f2226a055c28f112e095428c877d0c960bac10e8773134208c406883eb05d2324c50b86b70f7609d46f2811103ba0b1c055867b0cfa1a1c14d82af02720ff42dc81b68a3327a444b44f98ee2252c3bc87610ffe011c5668baa87b317ec3b887ad04721102085c4c5021629721eac5770ae613e41f88a4683db10f421f83331206014a09dc1cf0872150204ec057172501fe28589b90a320f9a00ec897003a20cc43f8499092e1eec300857b0c0616542c6813b04da224403f868f0bee1dcc4ae843303da21240a68541061a0e0c040809c83db) (ReplayFast.packedGroup 6 0x11e41f284f309a619cc3cb87950e121b3422f837d068a0fe2233c867082a1f3c2bd861b1aca0cd4234837d071e134c33987950d9a117c23284871b02136a18bc8bb116a144c4618bb9003e114c20684150b06128446084a30f9e15ec26c8a850f2e1e5439f8b9f0d9a2cd4110885308ce0cd41e78d0906fa0e3c269831689b322ec45a851311862ee42c184a11182007c3e784cf88f20f9426980a688a71284460801f0af6114a265c3e508dd114e43c8067082a108445d88b50a2616d448b83510e86241c38586a70f321314461898b07ca186c2298beb150a1404433840b1ac912ee23c8c6d07c9079e0f384ca894b02fc238442b81b209c21f8cbeb0a09029e20b82cd0c521e5436683df014d07063c48797038106a60d488ea87430e7c1f8805286e70fdc28042ed87ca1af211ec4c508e1007e00f88c2841b117c38f84ec83cf0a3414786c710a5025e6b08615083e359200fc8bb003e025c44488b50a262e7c3cb84d88277079c11e4097894223042bd809710a618bc6b940978942230445d84a5115a094c45181090c5e2c5443382cd051e0dcc45a401f827620f446188a31176007c43382cd041a1b144a88c571169007e25288ad012e007c1d084a1118102b62678470812f22ec00f813b012e219c25288ad0afe10b4460401f827622ec44482ed10a6025c46188a3156a23042f8857b1a0e160c2c08479015a007a176c889118617bc25288ad117615ec250862f1182160c2c0842a8277128409d41c1827a315a09dc4a5115a15ec46081c1085a219c10e8853029a12fc40d813b1362277a0e0c8c10be215ec0e082ec83e711e452c84c9088a07ca176c8531112228c1768d9114b10bb623c8d068383222425288c11186228c08485ef115a22ec2bd814d1772137443382cd150a206c3ce828d13be192c17683a7038218bc25d44dd856a206a216c62f162910ae10084bb10cd007e46085f10af6087410f88671186228c3178d07147a18543cb87951aca1bfc366841f11ca10b400f842a89b7160c2c0824289b3364457444cf97da13062218bf9087d0cc61be846e85bb0cc405f41f3883e014a0c3c2890e5a0b7206ec06505ba085a056c2cf14b2037426484cf0ba202b206ec08704a604241678a59141a061c267870503e60a8c06e4151856a330c4c280950482091413281508977087442985f111461f3c30a89df0c2611e420f84c912da029c3ca44b188de38c400e433f96ee2b0c19f8470895f1b2c27284708957294c4514107820e1102253c21d0a05129628f84a2814f1b34053838708bd029e36686cf068e088405344a3917615f445644a18afe22ea24dc13705a61a0a248c53b0a82153c3b744838bea1dcc4ae8c6888f7178c1da85e8863706ac38d41698ebe0c6a01fc4cd02d100f601f803c88ef01444e840b999d602e2000c57f000111d6026881c88af115c270401388ae004a00ac4570029031622b80c4874b115c1d2401d88ea0072237c46f003911c6238801c817f02fc00e4125824a00721ccc39900391116258801c816f02dc00e40bd817a0072214c4ab00390e4e1c9801c883f12bc00e43fd89ba00721fbc4db00390fc6253801c87cb129400e439f894600721cec4a100390e5e1ce801c871f0e3c00e418b873e007202ec3970039007e00f805c82d316f40c5403d807a05a2046c08d1181080e5608202828f051c43342c38b6e246a01dc4170af1009e01d80268187106c061425584aa0b0a037c44f00dd068e25f81a287bf105c24143dd84c623da1d9c01f0a7d0eb6324843487430ad4260439b80460f7a1b2c02107b9076601081d882c701940b1417f82fe1f3a143c28711690d8e3b387ce86b711dc00e434f90aa0954460407380e6230219dc31f151502e62b980b90ae10cbe1c383810bc902ee31580ba85df12fc30b419388360bbc110863d03261a24398875b0a56281c09b42ef883617cc3a5856309b215820fac35103e90b760908a22847b150c0cc421587f200320fac81f1981073e00f8021046d06f66f0861e816b1f7405a41b78aee15cc1f8871a8363095462f41a58b7615d206bc13316d6146c11780d70849068e22181cf067214e4233400382be045c0018a20803b225c130801d127905f627b812985a604a456b8bf10485007644d8951003a187c2de8892803b007444d4129865e13c4094401d803a2b1a0bcc2cd127e139c59041779a1223aa013c2550bfa1df43258773134200fc1518b790112290c2f8821f004e27fc18f831101aa23ac1788683042604e20a4c5bd0bde087c16081bd0a8d02ae12a85fd0ee625744cf831f07ee271a050c1a50fb501f609381490a561f6c514401d815621240bb889902f2224444d80a1074e277c00e889700fa17d43b88951147a225458184790fb6068c40b4179815621240bb889901420e9c4ef889700fa163c19085f5102e1dcc3bc83b3133e1d8455c85310e6a20ca050c89704c202842bd889700fa06c42fa877d0c961dcc4ae899f112205dc0558849003a138c3dd8c6702fa20cc0bc81b70a56049c6488271144a29120dbc89700fa06c42fa8415014215ec27c877112a222443dd85110a1e226c160843482fb225c03e81b10bea1054050857b09f21df4325801d0ee6257463387790ec2267c44884e30f76293c55c817d0a22143c44d85c5086905f62958a0b1922)) (q (ReplayFast.packedGroup 6 0x12f421d84370a6e00b42a9821a81f7004c18840dd864e1b8466040c9936600c2009c02b06be033408284e3096a113c1c48013006e2a1c27385ff0ee61de43b8899f0ec2254414588bf11623764420886b0afa106c27c840515720b4c1d88c42806f12c419f843c802700ac25a844f0712024435e81a301ba00b400985af07960f1c2a9837a8027068449282170e3600dc009840d06e500ae01580fb06e212d4317402b81f612d425f87dd036610a423c8105019a17fc3bd86490e4e1dc44a58779120e1dcc366822506ea00ac26384ed08360fec697845f08c20e0419780c9053606fc5da43758faa14d2015c873005622a207dc0fb048b2c0c30d8a9d0122013c1b8862f048a0904132837515310c4e42f87d515090bbe20d88bf0bfe1de43b08771116214942be81bf09f20c4c0d2843481f7185c3178d8b01f6033408285ff0ee225440fa428b9982002470b41f581ea19ca07dc0cd020a186c0d185ff0ee225443b98749163215ec30b81f501f61ed42218d7b0962017c23883c3104e019c1d140fb851611bc00e80fb19ed0a2e1be870101ea05142b08e1683eb186c0d18b190c2e07d43da8d7b08de1f641458cc283eb186c0d18b190c2e005c58281f10e3627040e6846f09ea10c20f8c39907e9068e0f881a28127024c45841538c5e0bba066c105019a0dc40a9828d056a277c30881f5056a219c15e82bb051a230c1d4806f114507d61b888c303ea21e445a870700ba12c426741f590ce230c16681f51145054e066820d096a186c54e8b030b4a168c0488245048209940a98375802e3532106c62f06e103363e78105117600141ba8479096a10a43ee88a303660aec29b883d0212084c6c8841b09da083439087250e561b343b0864b08c20694066842686eb13941ba82bb057a01bc272837502e622b415a886710f2230c5dc8a850f2e1cfc270417393be0ad42d3833902e6110a1bac49506e9139e09f881a86eb2ffc45688c31772001445d837510ce0b34542865509cd0dd645688c3177222ec58c80dd107a1c7432a875d05921d243bb8cc281bb09941ba881b027e090422d814301ba0054274449591862ee400286c7150e20f443c8a4f0ebe1a5c2af8127092a35aa272c8a3020a0c4415a84e51185139e3cb883d156229e440d44e590ce0a345dc862d0d8a2544266862487530b340fac7290c59064e02e84b0820b0984127825d107a0dd408289df00a602441204105849e097441e83750fba041412084e7056a064a082c04f04ba20f41ba87dd020a07d4037831083eb097441e83750fba2a7445d88b5049e21e40c98617118618bc06184e8832707d4433410589ca0ad4433804f04ba20f427888ad116a142c1ba87dd0f9e08942bd83c30fa212c445d85b5118607d4166892306be106c269811d032604141d4418d807215440c644e5856a219c027825d107a0dd43ee81f500de341a0fac8c3059a230c43c84f1116a07d427244f184ba20f41c1814d0d8e02443fa89de89cf0904221833313bd139646188ad049e10a4272809104ba20f427384e910ce12c4166837d124622ec54e805d13bd13a60488429056a0ac4176861708b6014c1e1832d1af611ba273c42908aa337455084b1003a0ac421886bc89cb10a41278241087e110c4ef8aa1079611bc30984f50c5d13865dc894f1169137652f866889b70e9c26cc10300f50efe2678bed003a11c41df8d7a899f10fc22184f5077e11ba264c4c9154512e62d780530fba10fc075861a81c310a454e8b0301c2127e550844285ff127c14d871483af184c30b81d708de11c448682fe870b0e5c2374161870a058222dc45b00bd11d60c5857083f707ec00683fd08dd0e861cb8475074112a62e284e8894715c402e805287ff0ffc2e18a6f07d9119e28585bd0cd5114e2c9826c87430e841fcc39707eb0fdc2374347816e00721a2c41b0ce6203c61787ff09510c5e1ce88e6862318bc30b428b85920512076c25310a5029e2698aa4803f23041a78aa2800b15ec00f84a3094223040028889096a230c30d80a7116a2ee445d84b5150e21e44eb8351120e1c8c3cc82cd188a19cc43384c51aca0ae42378471071e0e4c05e89c1017e03b400640a78af6007c25184a11182001444488bb096a186c14688c3177220f410988b511861f3c543887913ae0d443a289070e46192c3cc82cf04ba0bc41f682d30206136a002c57b003e128c25088c11176160c18b88c3116a16d428985810f9e029c1fa8867099e001430d40a78af6007c25184a1118222ec20a83171186175445a85b50a26160405383e50c3600144338d6505da0adc429828b10f2245c1a8825706131cf4391864112ba0b3c10f897b06220582145c335081e0f3c1c9819589220a2c05e80bf001a274c3f34005916a16d4289841509c61f3c54287970f2a1e6439f8b9f0e922cd43b089170442214c43c89df066a103c1e787ef1a12130c1be80050c7a15a437c8693032a10240bbca9302bd029e2bd801f0946128446088bb0b06105418b88c3116a16d428987cf09a619cc5aa87970f2a1c2439f86cd050221e41a2861b0612219c0538221090e05dc26d43099aca1af419a840f079e0e9400b83090a9e17b21a2c7cf08f212e4053834710ce02946b28284862f230c5dc88bb08a6128c25088c1003e175418b840d082a15ec4338a7108ce) (ReplayFast.packedGroup 6 0x5ca00ac013002e230c25a801510f2014443382cd10a60a3c43c82df0f2e1e5435b8b33014a11c426288b50b7a309a02dc5bd116900564618879002a22d4383805a802b230c43c801500a31c1c45a4015896a0334028861b15ba005200bc05f002623243b987790efa2684372864b002e018442b87d7025621f452f886b08360a3c50b81a10d9e2f8408a82fb14320bdc10582cb0cc9018646480398ee22544070401791921dc44a88039002e018425a805f16060a340098857025621f452f88b913d236141a88be10ef20c341b34039802e018425a805f0db602bc1cb8013077e2c0c2ce803901fa131423880e31386014c2ab81cb02da0f542b981890b661764127862103b617ec70981e91b89018602f80131c06018410d814480bf005c25a801300b6017c2ce8b03056e359415c8339155e024c221405f80be01860fe879680bf07d46c5405b962a12d40668b030c360374027c0b712ed01366c5802381ea00764f28672802f016c01180130bea1dc44a88773134212d400e804d051a2b2c02784431a9a0bcc00b85b30ce6215c3eb812b10fa22c452f886b045e06c40968a1f0c7223ac212815704ed005e00b8aa112ae232c3bf81af0c1e01a4032821908ae0fc2027c01300b6013456580eb18fe0cf402f404d8046016c00e80130bea1dc44a887790ec21dcc4cf84b516462a7430d804f018e01342bd806101fe0204221843f1a9a13f400b80f1018a01940d789570b6619cc095887d03422eac2f1840300f503fe011805b003a004c2fa877112a20384073c8570256039a070c4d301f9017e02d84b50026038442b812b14be017c43540e180b6008c00e85f50ee2252c4a88cc11602384c1a88dc480bf0a3c6c2401d896a004c070801d057e1f440e586130326110c6bd805e803b03ac071844315420072070c4b5164602bc55080e1020902be258846f09ea10fa02dc0130046014413485590bea1dc44a589510ee61b3425a805b0c360a346b283a701fe02bc5f68acf012610f455083c5021a34ec006850107a2131440782450acd04360338db881272cac25a84fd09f613d404940af802609a40118051096a016c30d828d1aca0e9c07f82b9088625a405740ff8bea1dcc4cf86bf0efa192c3bc8907025622c445c81a10a161dd404e81a2815f2a8465585f50ee22544579827f12ae16cc33940938c3635945f68439159e11a41c8800d05ae03fa02dc0230026014459585f50ee2254425a857b0b4a1f443e485a3021a2fb405784431a9a0c3455083070126016c218856d035613ec27a821480b7255c02d8282821b15ec2fa877112a203ec3bc86470ec21dcc4cf8acf15660a140e881550592091c12d818d198221f40a588b081f7148c42b4051965612d4066810d1539008e00985f50ee2252c4a88773096a008c07d814306d60832011c01300460144015c5f50ee22544015828b0255014625a8013135213d40a980dc8047004c2fa877d0c961dc44a589510ee6267c25a805114e2186c27d80cd02860834011830d088609840f8420d933e376426986731602106c407892d12621ffc1a487a9075907c630d8d65074e0ae4146801317da10e463f8cfb08d20e9403483d10d960b240d140518af60184028414390ae0024428405195ba12d40098015051a03343078d6513260e9c1e3844317da33ec23e8d3b0a0a115c03483d10d960b2413081a2802b005402883cb08862fb467d8142802b014c0e682890e36085c5f68d4d002a07c20c9caa10aed05ce6b284b91796186a05acbed02e603ac15b8cfb016905ce54e8ab3009a02d207dc4b5087a2a3c5f680fa8297052c420415788062eaa07bcadd01ed054e2378bed093d04361a380b7154204166bd847081bb11c407d8d7a819b12d46b283bf121a27844c6801c80bf2fb4238403782762452016c8a7059a217a009c037005a004c15a80cd020a17ec3b8820d12a20a2c0184037805a004c4ef8037066612f415a828d019a0414221823b096201741c9805f021a17ec3bc877101ba241c4a882c90c92054c43588bf11720b2c126830f02ae1fa20a9c2cd0c6e0c9a06ec7710efa254432582eb07f635e46a78326806f00b400989df097a0e9c15a828d019a041422a82c7021a00dc2fd80dd0ab21dc44a589510ee61b340a981730ce609ac1f18b0081bb1dc44a58951021a054c06e817390d621f445382cb098e00a460d834d0759054e3b8877d12a2192c6608d7905d500de25e8037032610fa016c013057a0aec037801313be12f40b983a7056a0a340668105044a054c016802b0ab219242ff877d0c961de448387610ee61b344cf87710342252c13588b110d621f4165841b05a60b6c0df868305360bc41088213026e0ddc31c429b85a60b940818243084a178c20083510ed601fa135c2cf059a0bdc122c6d107d100b600982b5005a086e6c582cd04d5054e00989df074e0a3406681050bfe1dc43be89510c9619240a981a103470ba426c82ea834317fc3b8894b135e21f41a684d115fd054e0a9802d93be12f415a805d096200b201bc037087d054e0a28d8a805b12f422184cf079635ca015c5ff0c921dc44a8828b10fa0bbc4354013805612d4106801280570914009c1530fba00ac009802d0c5e1fea0a9c02b002600b418840fb803a2ddc238402d896a113c21f40138056004c0a980fb0fba)))) (q (q (q (ReplayFast.packedGroup 6 0x1de43b089070dca26842ac8601161e1f6c065882500ae1d4c45481a703d20d442f78a4f05c615ec2cd86bd04a22132065c6bf01670c7c20a88250f260b4c055c4251409024e009886d1106253c44240818bea1dc44a587730d9a25744cf85b30b7a170c30e84a905a626443688885012621843d788591b660202049c2c90ab2024c05588730b8e0fa2055c41711b60504055857106fa119445480cb13f502ae2ac87d10f920a1405280b317d21192040c31f0f26020204ac011002602ac677859d0b6615cc2b88dfd17ca07243ed81210bea1dc44a88623098a33042ce8475012a049423840ab815633ba064ca0500f61644062c55d0bd102d621280af881201ec2f540ab8b7a22a400880131282004c2e285c30b66138c30084a9015e098416985f50efa192c3b889510ee625744cf817f082a3304633842501562164038c07106421942055c6eb0d0a1df432587790ec21dcc4cf833b0156282c5d3849d0a2232442018ab9026d02be2fa877112a2330404940958fa2128a049c869010a0ff41fb800d03560b54331408587ca132c02e818b1aca014c25280b71565013e2ce83a107ca01840fd805d1ac90046008804f117622fc70b85f50ee225440a24081884a2b6c505404f809e362a030c3e50c35017e2438084809f004402788790b6e219c54287970e7e245c45a4051898a132a027c0110bea1dc44a8821b147900b60078883108e143413085fd0e661dcc3bc8771026a04b43a4876112a200da008c011118621e400988891176105412b85b7005a214c45a851313ae0d4418440119b16004c01680110e2217d43bc890700460f946de82610bea1de4483856502fe1dc44a880f50ef2241c3b087731342051416083ed0592013430d8d65074e013c43b88b3004e052402881e8809f0fb416082db05ee281c027826d10ea2de4684801680a309443dc404f8b6e017a026c9770c1e02dc142402d802200b44618879117622d4061835100522b8c391402d9b16004407a85f50ee2254415a814505920a143398029809e0bb2010c7db0976053c500401184d2138c0098601005a17d43b98779133e25744838021056a1c042b28d8b1b6200440938c9f010212ec35e8b19002900462958ca10021008601685f50ee6267c2fc8261009a1dc44a889a112ba018401080291252105c02885ef0b8e134c59c856703622de413640518bea1dc44a887790ec21dcc3a4899f00a22d440088ca1045a27ea010c5f50ee6267c2fc8261134200842f7850d04e621dc44380270155018601685f50ee6267c2fc8261009a1dc44a887790ec21f0c4558873110624b45fd8b3900bf0b040138a07088100862fa877112a21de43b087730e9226844cf80510022003c650831f004207146d3841507760edc13840518a5604d4096803710ee282c4434037949628f42db8047006d01362368524805b22b400288bb10f2230c5ff888914aa30dc5dc83ff082a369c39c899f0e6e03644b0875d140900a60048886802b1c3404a8b04802700b4461801510ce004c01488528097049c3c74017843e18e200ac017002a10b2016c01504c2005c018862f0db62c5401682cd00962794064404b927e0c4a016c85f10ca16dc2648aa3085213140eb402b8596314200dc2a30849005e00b80150061005e009801710a6006c4338029851e0b3400a8b451145005e009801504c2006c00b835f0bf61dcc3b889a112a2252c015804b198219cc3f28e29005a07bc30e86cd164200a420d87ff0f52019418783448057004c00a82610bf61dcc00d877112a21adc21480fd098a06b431b8471059a191200dc01500620054026802b002a3644456801310a609a400b800511762ffc02f87970f2a1b343a4801b083623b402882cf00c20e1c0b04061864617342b040518026214c02f87971176006c20d85f311da1e7432587950e922ac400287cf04d20d7c2108bb90ac615841c3863911d61a7c36981b512b614bc114822705d1006e3ce864b0f361c9c00a8d911146004c42987cf08421804129810900a20b2458f84510035017e00a819a805700ac009801504c2005c1af85fb0ee61dc44a88cc10ce6018402685fb0ee2252c4a887730d9a09a402f81ef0c3a252c4a886cd08362c043d682db0dba01946178ba5092601a63d4830e80cb0bf4191405f83de18744288d250b9a106c02f834480c3254433981ef12961efc44e884b08362c043d4830f113d017e1c383228057005400b8261005617ec3b889511492014200dc2a1003501460268429002601446b282b90666110c5f68cfb095d01462148310809b18bc595402b8852004c18882b71aca0ccc085401b89da2fc417f4017802a18bc018801308aa014423c8429097a01340158b230036020400b887910ce228c6c88406809b014421480150c5e00c4595804d10f222b445d88a31b222a52028c01508aa18bc009843f087a017c309402b8056014202fc0f70fa203ac59140519186214c4338bff094d012e2698166802f09842fd8771129625443b989a10836330426987ad1c2638a460d880f02ce012c1d64015896a00542278013151e005c02888671186214c10e828f059a214c0408bed04a608c43558951198208f431140518026005400b844f151e02040738061151e004c5f684b508e213144f280fc802f12d42278a8f150e10f419980b517da) (ReplayFast.packedGroup 6 0xb4c16d80990e7a1d7468480170d021bec3558b790155026617b86d105b6142c20a899f0f521b3c187801706320c1429483af07190146042801300d2222420a88ad0f9e09a40078225006e014426987970e7e22d44da8d0908ce0464111408580b601a604c8069010a032c3e1884d04c2035c45440dd87720eec52640d78bf61de44838d090ee2254420a8b3905820bdc16d80170ba62d42065c08500d202642fa87730ef21dc43b0890700220d7c271801302fe032a066c05d079d032e4a8841512ba2ce4160805705a60b6c34986f3015601043c984090632178454985210d9e02cc00b89b5109d02ce08c815e80a3014431040698132004c3db8883010a211c13085fd0ee61de43b8890712a2112c44280690a8d006e2fe87731342267c16980d707ce339400d8ca880d3187c160844700d102662de8085013202cc45440b585a2019411540b38b8a170c2de87c717860a1c20a85f500461dcc169842513420eda04cc0131109021600780370026279466080518592054201bc2b507ca0bb454e85a5016e02143968b1107ee0032007c00f0022138c009803700a2230c45f88b119e61372028c05111122ee45ff88530e2e219a028c0510131022e36a886080a30144443885110ca385c2fa8261051e10743b9877109a6268435b895102de2a12028c57d00a100de007801106be138c0098225006e230c3eb88bf111a22c4679886b0afa14342fa8cd10cd21dcc3bc8221133e1d243b08dd90b0e0c6447586830de6012420485b914b501260248ab9042204da01bc00f0022004c38080f5006e1f3c00288bb111222b445a8867059a2a1432a811d0f2e1e6439f8b9f01162984050c221143900de01b8099813222aa01bc0f5006e1b54432403786be138c2be803680a3014404cce2913ca28f2028c35f006f09842db85fd154629b45d587730ee20f5c1d884090e922544379867505161ba4079402d805a22ec45682c3107900b66148b25005a1dcc3bc8771133e26843b08951006e22ac428883b01be09545b58133185a0c642f78511076608ca01bc7490b6e19c42f182110a3a00561248036801f00442718013002a000c00788bf0afa22c2007c0150026138c0088003000a19fc130800f06be014400285fb0ee225443bc87610ee626844ae88ab125a160c2c08b3905821e3417b82d318ca2de404486850de608dc10f8409152604e2028c0050bf61dcc4ae898113421dc420a857d0b22163c1db895116720b043dc400384d20d7c38080510f9e22ec4618889177222b445a8853058603a420a80030f2e1e543cc8ab101321d842c386f71459000e45d8415177222d407487cf0ce60b0417b805705b61b4434980990e7a29841f3800311da1d2a04cc99f0d9e1f8c18c801680a301443eb88bf111a22c467988b910ae04ac2fa852509f21de4045809880a303d402840998cd2020618c801705b5014601684150bea1dcc3bc895d0ec2178c2f0820b18d20984059402d805a221a011c5f50ee6267c4d0825512ba10542e285c3049212a416d81f90112080a00ac0130046001445d88c311122ee445688b5002a1af4176847909a6065c339401595ba020456e80150e9e01ec093891d0e622544622867300a101ee15a8098802b0ad400a847680471c04112801300f61af417687db0366008c45f88b119e61ac445c85f50afa237c66886590cd21de408983550116126a03dc2b500262b74050801100260d7c07a8add0af61c0427180b505920b3c661818f039a014c1d3807b0bea10543bc87610bc2178c17080b389f206e203dc2b5110e220c03d8915103602cc3a540b581ea138c05a85f50ee61de43b8895d0ec225442f085e3127631a410581b8816b1c0415a888300f62b7c40d879701672ac403e40a1917e22c466881270133005464f4081856a1f6c00a89d880f7241446f8830804f1bcc05a40118026004401388c3010201ea04ac2b50d7a02840db4081916a16f443c859d111210543838351009e01841bc8867051a095c2ab82cd150a05b43a087970f2a1cfc35b8aeb0a9a09d40f283e680f7009c4568013111227cc4618879082a01ec16482cd10ce054442988b50b7a142c4a7873d133e257436785b1123d01ee0098027111221e420a88ad13e6230c3e784e30c0222d42de8267129e346c39e85910b1e2574526842b085d009e009808110fa17d43bc86e50ee6257445c835100f6009c1648011012a16741868be50a76155c0c28e2e804f0204009887d0bea1dcc4ae87790dca22e41a88027061a01ee04c8a64804f0204009888d10fa17d43b9895d0ef21b94008809511720d44171859d0efa192c4d087d717ca14ec0938557029a0a5c42b812b0fb6009c50b8b0310d60a34027807b05d102560098081111a21f42fa8779120e1b943b9899f116222e4285894f06a214f203dc1a100f5024e0f7888d0fae33cc3c9840105a6109468b402180421af2040c0110102025416782cd002617d43b987710d9a25444a5809306f2216443181e902da155a049c2cf059a013c339804f0ab216cc2e184a910d21b443ed8b031aca0e9c1f44081812a004416782cd0592004c2fa87730ef21dc44ae8761120e020404980cb10c21ebc059885881971dc44a58779120e004c06587b310e6105443a850b126a342416d8151108a098400b8d5a81971dc43b9899f12ba)) (q (ReplayFast.packedGroup 6 0x138c00288bb1772175445a802109a619cc5aa87950f321b343a4876107be09f447d808f070e046c2e440219176004c5dc88b5000a222428f80370f2e1e543cc86ff0e921d8413e8a4f107a2a9c429841506be208c209897a8013003c008835f09c6004c00487d7111a17ec3b987790ee21df44d087611296192c010886b004622e401c892f00d221041098049007a293c549847b018a338c20482cb03bd01a62a780770f1e215c0938a14809317042fd8771129624bc3be864b0ef2191c3b0877312ba084c01e82d30de601240218291015e0bc40e28bd88093090c01d80dd157100e62ce886b0bf61de43b08773134225743eb84e30c020f940308035051a277c52f885716f208bc093878f17ca153c1868841149a2dc413880dd18d22ae2011c009004221ac009888d0bf61dc44a58779120e1d8467987d700220d7c27188bf0d6222e428986a9119a24d46848a07044200e450c820b042632ca010c013001222342fd877112961de448387610ee626844ae8cf30fae003c28f801106be138c3008049004615642ce80211172009c42b892f0b66342402688410426293c549847b0812015637a86f70de2005c128859a809b16742a788f305cd008e4468cf3009217ec3b8894b0ef2241c3b087730fae0d7c27188bf0d6222e461a8d090d5224bc5038023007101262fd877112961de448387610fae0d7c271804f117e1ac445c85131a121aa449a8a070072008c466403b98d2157201cc5fb0efa192c3bc87610ee6257423d85e9018a102463386f303d60b4a011c1190fae082c1098a1b016500260118009007217ea004c023001e00242ce801107ca018401a828d13be00ec2fd87730ee2268435b895101fa0124026819c80972afc2a7804a809b17ec3b88951150a1ebc06b8862809316f430e8bc302de218a01dc01310b60b344ac88848047003c004859d0022013c04a809b004d00260048023127e0a2a011c0090026008c20a85fb0ee61de43b887490ec2241c4a88b3905820bdc34e86d101ea05145428e171b8a144c4668d090a92281c51081190331008e482893f03750026134800f00220d7c00480230022003c2ea85fb0ee2254401bc3e50e220514164804d0d7a018415b8d65081e0cd41e78393071e0652004c013110e24140048847110e24143db8db5110a17dc4ac8aa30ef20b3c26b890705b6151c6848017088e2332004c2b50d8e17f441887790ee2084c3b089510bc600242bd82ec806b103c19a80cc804f167443485730fb6124447f8b028047105c2fd84d3154a1dcc3b8880d0d9a254459c82c10169003e01188c304c2008c4618013116217d43b8894b0ef2241c679800f1172142c49a400f801e008c4588037004e21ac4618013111a17d43be864b0ef626743bc87610ee6257400888c30fae0d7c271803b18ce00f4165821305b6194c01a8bbe807703242c78a04804f21ac4618013111a17d43be864b0ee2252c3bc87610ee6267c67987d700220d7c27187ff1172170401d88410426009c01ec29305e2034406a8a50804f0b4c06f8043004d00ee435816d09c622e42e088c3111a17d43b8894b19e61ffc3be864b0ef626743bc87610ee625744cf87d70ab20d7c21982db05a6194c024803501260c845df8026806f008c461826104d2008c4618013116222342fa877d0c961dc44a58779120e1d843b9895d133e33cc3eb800f002200dc45c84730a1624d401e803b1082056c02a403b918622342fa87790ec21dcc4cf803d0ee2252c483850b19e624d4134877d0c9625743eb835f09c600ec42b80550416329c15180c480ab027463380de806f09a4461888d0bea1df4325877112961de43b0877312ba33cc3eb835f09c61ffc45c85c100aa215c01b85c705a60274633802680ab170428588c30bea1dc44a58cf30ffe230c44685f50ee625744cf87d71ab602041b78a6480770ad403e881a8047004427180130076008c4448867082a01a402a8051150a1e643b087970e7e2ac43ca88ad0f9e0d7c0b688b50a1626d4684803d09861b3c59a822111d618f434186f30d2604dc0af891d0416064202ac0230076219c0348a850f3a192c3cc87610026222420a88ad0f9e00441af84e3010a01c402a80e2810b219c542879d0c961e643b087950d9a0b3445687cf09c620f41098a4f0bd20ba4635857b0b220a3406280610c36135c1e9892a80e32a143cb873f0f2a222420a88ad0f9e05b445a850b136a342405086ce80d3008c02d405184ba20f2024cc67084a01c2011c03b0022008c045801313ca0d7c27181bb150a187c31087af09ae0b3c16985f50c9e1bcc3b987790ef625743b0899d015601042048a930bd200d41708bbe8047008c2d688a8804700ec00885f50ee22544009894102fe0d7c27180fd04c212a434284d70b8a0b4c30e85f50efa192c3bc87610ee625744cf8c67084a008c16986f3084a02bc19084830a6214a428880488077003c008801300d222244568415010a014442980e10f2e1e543cc879d0ec2192c07680990f5200ea04cc853002622242ac835f09c61f3c39f88b50a16130c07180988077134c3cb86af0dfe222401d808712f605641cd40e3859e082c63585e30b220312070c85300262224456800f04a615643e780cb1169031623d80c481bf0bdc169826d084a0c8468b40cb8a1619cc20a82c107da) (ReplayFast.packedGroup 6 0x2292028c0031189013e00188ae8037000c41f40139a12005c003400f8006006c457884d115217dc3b9801910c225c4155877d0c961dc44a889a10f86003c21088b10b5a000430f88ab098a38fc44e82090582235c23c85930096010c17c801308e2062c32b8037017e1474093816280870e74237401b8006006c46c824a807b166430381c30a5500862fb877112a21de4483877300420a7c0b8402192e20a740ee401b800622dc28588c510aa1f4c010816d0bfa1de43b8890712a2332423589b5040a006a010c04d008617f43b9899f004222e41a588408043010c02685fd0ee6267c4b889a10d7e008444788390b1a28440998c7b006e00f41214021933e1afc2858020809b000c125404b8bee1dc44a884d50486012615481708087000c45b850b118a27ac41f88550fa617f43b987790ee2267c4838951128e33242358635137626d417a8411003500fe2c98489004900f62fe8773133e2b041f7403989a61dcc3b8897112a213fc155860707da114c2b3403781b2036c11b403581b614ac16281c305f1003e001800f1c2100a617b84a913461aca007c00f1106000c44588d9108d003e007884d04c200a2016c51702ed00a645889e9000622bc3e187730ee2265c4b8895106520aac47083ed0279003e001824b11b2000c12582610bfa1dcc4cf86bf0ee2254431a88c5116e2a1400780ca804f17ec3bc87610ee625743b88415167200ec3c083d8804317d43bc89070ee22544235877312e2223c01085f105b2096c011c2ad17c625d2010c5f50ef2241c3b88951199211ac3b98971111e26843d4830f05b201fc099825903ed0076001834e802b11bc0c584a4801f1dcc4cf857d0b12003a009c38508e202f4006401183d618ca003c515196e1b3a001c007002600c431780030022228c444801d0b3a0f0449b861310a6005401182b7082e07ca00ac003000e18bc00e859d0c2624dc07783c10022004c6fa8015057d007600888b5115a142c00e80131112001c45187cf000618bc0188d91082a0d84385802906a60d5442987f9007e105437f8b2d1562238c39f850b06fd0076008800700b600c200ac1d302450046003862f0006004401085b300260f0413085fd0ee225443b989a112ba16743098479126e03bc1468031003a1324542802303761ebc42182bf002a06cc0e581d315a6048c2ec814703b6243c63140218b3a184c49b80ef0ae615c40e5890d00a500763df801c802b060447240118026001c018801504c200845a58013000e00c400a8261004217f43b88951128216f400888a8804317f43b9899f0d7e0076440889f16ea035c42540158006001c3178031173600a423c8a81000e18bc001802900622dd400e40118bea1dcc4ae89810ef61c9c2e285c3002200542c88026802b17d43bd87270ee625744c08011146a1dc44a5899f132e17142e182d305a2005436f8043082a30140b48021185d00460088ae480532e6c222841f13be2462013c58f0bb6041c27740219806240200aca35048612345fb4003802a1e6c39387990ec2001c018800311762ee400280131112228c6c88a350f9e281c0d284ac802b000c45d8007114628ec01840038006001c4f28cf1006100464cf89a104aa25741608cf904920bdc180841911c9003e3b889510ef21d843b987490029000e13480070c5e00c40088021082e000c6b0820108f2009a001c0110042105c003803104d218bc0078479000600a4013c2610bf6009c4ff8771011202a2014c2b50c29000e0078add079a000a010c0070c5e0084011cd61012e11144bb4021800e18bc0078445083e359430a800380a6359400880070062004c2bd81cd004209842fd87710506000c4a882c9174a2af4313402180a60754009807a801f0044003862f0062004c01086bd0c32098414685fb0ee2254401182610bf600c4013877312ba000c58584151742003a010c011000e00c4009857b004209842fd877112a2000c011c89d147622aa001c03104c2009c2fd877b133a1dc44a887790dca1d843b989a112ba267c134802d02da008c1af80030c920d62011cac10045009e51881ad1545008e20a876312122cb45d083c91519008600382b50621004600380310026221c6d28880801f021c0988a42801302f41fe8470800f003c00880130012009c01088c31112219c45a82cd0b7a18843cb86af004601442a78383029a1b1c075875712ee001a013c009001e0044013859d009a025441640278012093c0078021118622d40768005056a2a9c11f883d030e1174014402184c200260078011002600244618889082a008443382cd004e22d42de8a850f2e1e543cc879d0d5e1d843258035006e214c147821d025e2afc59a8c9313d900de2de855910ce0b343e7851f0c0201dc41e821308ba31ac23d8ce307b500d62ce886707ca018401a828d13be214c0258df4804f230c43382cd0026222420a87cf000a22ec5dc8a3d0f2e1e543cc879d0e921d8432588b50a2623ec5278b35173e20f4429826f0d8e0ba417589df1046136a011c85303ce37d2010c0130012222420a88c30f9e003c28f801106be138c30080210ab21674027804d012a134c45a883d10a6009c2de8ac9042611743cb879501061abc39f86cd076a342402a840907a20f4c2ec8465014a2b3a010c26900260024444841511861f3c007801106be))) (q (q (ReplayFast.packedGroup 6 0x3c3e3800910c5003e00380450f5e256401f8631059e012a004c3250bed001e00c800711721f5c43582950bee027c3b987790ee21df44b886e5120e192c02c8b610b26003c6848009111a33cc0b58d01035100262c9857b0062138c3eb88b908420c5c17c887d018e195c1a880330bbe2bda003c0070f8e218c6e28043001222142fd84150ee61dc43d680c88013138c3e68295084217dc04f87850682164c17c4007801217dc3b9877112ba25c44a889b7008e01146d98643000d011e4a081ba8013006403e85f70ee2254407e84c5001216f44cc4045859a2562021c8631b8a227c14a817915a22d1a01cc4f9007500ce0018aa90a8205342ab40218b7a200a00cc019003b016c028808112b1006600c886b116217f43b989710add006600c88a91c52256200cc01d0f8e218c6e28295003200cc4424019852a1f1c210801909c617f46aa89750f0a00e42cc859705f100762fb877112a2142c3bc890708d633243b9899f12e200f435f832b0d6e02ac01080b3003a161417b81dd0d3a0a7c4ba80cf008617c42248b5b04f6045c4dc404392961adc28586cf037e348418782790a8e18742264039859a0d0201bc003089e0e22019c5fd013e1dcc3b8877d0682125c4b889510c960a745908a8503c60ba200ec5fd0ee6267c2858971007a1dc401286071a2e0a7c24083190486108c0d44019852a227c0bc86ac802f089400140078f42202c1ec40038006214c1298003000e222400188c3116a16f442987cf00321e243c1873f12a2342416083ed05b6005c65b8b9e8033000c03888b5118618c42de88530f9e1e8447080bf04ee004c3cb873f1a12005c5cf85170755004e16083ed05ed001e00188c3116a16f4043805d00fa006400980070f29004e30f8673098a00261ce831708de11c41de88f8800f1084429807109c625c44d088d713fa15ec2508479000e13fc01b83a1017a049c0048d2705ba2b3a003c07110a625c446b859313fa18c42de87cf05f209dc20d8ac90f2e1cfc009400380ba000c028812b10ae22e43eb88d913d20a943b987790efa25d44b889a1120e192c15588d70b26003c003888d093234240608b590755001e09587d710ae0144152897513d21df4325877312e20aac46b8593001e1de448389a1000e195c01b82130416043a003c85713d21de4483812b0fae014415289750efa192c3b989710556235c2c9800f1a121084271827705f2005c20d8006801f177421980d504d9000e001800f00fe0074034805b0136035c030402380fe011413683030eaa0bdc533859b008d003e13080030bfa008c02e84e30ee61dc44cb89710556003c3e3888511c202ba007c77312e20aac3be864b0ee225443bc89070ec226844cb85bd0c3e0a944fe88d70c86073c1dd80790f4202fc1ab8315001d008e3d5884f1786211c2fe863112b20b3c3b987790ee225c43b0890712a223843d0813d04ee268c235870f0d2200b2007c46b152607644b9400380ba008c00e805b0136003c2fb895900061de404084c5120e134c1ce8317010a11bc238806d07f202f40c580b701723094252808b0e75008e02e8023009a213c01c825f164a02ec2fa88450ee2254401940398046213c0008851178601742fe895915461dc416482cd098a254442180fb073a010c1fc80bd08e2062c47a81ab016e12942b5873b011606da011c42100ba138c1308023054a17f43b987790ee21df44b889a1120e254432582ab13fa235c0e783bb00f228bc01c83ea80f30b042de804b01420be4109865680470984007851f08420174271816d0bfa1dcc3bc87710efa265c4b889a1120e254432582a513fa235c0e783bb06520b3c15580790142209417b8b2f0d0a008c2998b0c8143012c17c80230bde087c2a4846b07cd01e625485dd020609b202ec03100ba214c12988b50b7a228c038807910a6364450987950f361e744b887270c961e9446b405d84c200c42fd80b50ee2254402e80cd006209842fd877112a2028402e40d1842602b60088a390189028601882610bf61dc44a880b5001e028444f8ac9154a141c262847901590286130800f0bf61dc44a88dcb0592133407e8507014211e426040cd84c217ec3b889510ee625c44cb88d70556033441283630b260d5c44040b5816a00c2066ca1319fa250202ec4eb109500ce16081e8805f0e7c2cf805d074207ea00cc8c3116a16f4043885300e237d4433816d0176006443c873d0f2a0d444ea8c3b07da05d2008c5fd0ef626743bc86470ee625c406680330022034c30480d501b20f72008c77112a20fb4017826d0ee225443bc864709520bdc31081e1002103362ca820f0c0e070c467402f8b26100c0178024819733e417b8c2104d903264b88951055d030614c82770d12005c6ad8517076604e411940bf855623840ff826c817b00241fc800c8177113c08840b5811201ca059c971169e0772057cb3906ad007e4b887490c0a158423c83308007000c00f4073800601ca055c003040d029600180ba8143000c306409d8006151204dc0030c690236001808c8133000c07c40978006142204ac00314f5024e0018100811f000c389408b80060302044c0031b55021e0018e10810b000c48540818006389203fc0030fa501f6001862a80f7000c45e407180062302034c00310a90186001888a80b7000c45b40558006) (ReplayFast.packedGroup 6 0x192400c88890022138c45a88c30b7a0d7c00b84a10b2a01dc41e8213082a006c006848509a619cc2f380830f2a1e6415486cd0ec2117c1e980c48037000400382131186219c14a82cd08b100660008011116a230c00b80bb062e20f422e8001000e0cdc22784a1010201e403740118002228c45a88c30b7a005c03b883d04262bc40008007107a228c509879b0f3a1c9c32580110c0627c200bc001010d00560c188a2802300046c884aa800b000400388c3000a2ee4694400780e20006008805b002a018402880010a3e001c134826111921dcc3bc87710e921d8448389510c86026c039808d0592006403d8097012a144c50383e1063a1a743688b53172a15a401182fd002e288200cc051000e02245648026802b004402d8051014e006400882610002005418b894d0109005600880150033004404d80510002001c464877112a219cc30f80090111004613085fd0ef21d843b9897112ba00444c08019023e105400d8d8b1bd200c4358835f175613e427188030075006e2fe877312ba26043b8895112e2051459c8518803300442fe877312ba2604210877112961b344b8800704d2156400c88b9006233cc3d088e11016090c33b86e9003612144978b8700c6118a00dc001000e0036017801f05aa0b5c1d0800c803300442fe87730ee225c400c89510f422ce411c82c110162cba00cc5fd0ee625744c0877112a21de4483876112e21e8432188e1004216f44ac8aa5048609b409e868d062a11ac016870e802317f43bc87610ee61d244b880010022027c00c87d71172362c6f48031117e1ac401288fb0bc609f418b88030916156a00cc011013e17f43b889510002311407a84c50ce600641ce831708e211bc1de800a802317f43b8894b0ef2241c0008007002200c43eb88b9111a0024497880b009200fc121826d04ee0b4c219815d1a15004600080070ab217f43be864b0ef61c9c3b889510ee61b344b88997003a22143db8959003600441648881004f00bc00fc05d050a0a0c05b8342803b00042ac85fd0ee225443b986cd12e2265c003801d0f8e0044160880b001236a444f8ad70195007600085590bfa1dc43b986cd000e00740088008803b17f43bd86490ee22544321877d0c961c9c3bc87610ee625c44cb8001004216f4552801b07da00740688834803b05b403b81e90c990026017839d00ba002200cc5fd0ee2254400c801d1b51006633980190fa900762fe877112a21dec32480070efa192c3938779120e1dcc3a48971132e09a4321801b16ce22843ea8369098a144c3f78d09003e015c168858b0d461bbc34a401b8c8620ac084817c803311fc5404017882e017a00ac07b1192014402a877112a2349402d40018002013c4648779120e014402d82b300e5002e03e88f880130fe418d80bc8003005400587bd0e02000400b8009004a17f406d87730ef21dc44cf89710ec2254435f803d058a09b40728145059e00a200bc01b0145002e0058559002a09842fe87730ef21dc43be899f0d9a1d8432586bf0022210445888b9102a084c4938a4f007e10cc51c826c8023252c20d8951000e09a466084d316021eb4167856700ca0c8c368838b00821224054400b802a17d43b987790ee21dec3be8997133e25744b887610dca2544393864b0d7e00ac0498415023e098400b84e30016210445888b9102a249c65c80391571002e00a85f50ee625744b8811f133e1afc005883910160044013400b8bea1dcc4ae8971023e1dc44a88643003a002c00c402b8bea1dcc4cf86bf0efa192c3bd87270ee225444b889970842098400b84e3005622c445c88150a16181c01a8024805700542fa8773133e1afc4cb89710ee225443bd87270efa192c130801709c61de43b0802b107222a42c683ed002201d2015c0150bea1dc44a88773133e1afc4cb89710ef61c9c3be864b04c2005c2718787003b17d43b8895106d21df432587790ec220dc2d682130c6202b200bc08f0062042427b89a5058204a200ac01502da00743de8701013e098400085fd0012009439982a9054e1dcc3b88497002e267c4b8811308461a0200ec01504c2024c0158485003900ae04985f50ee625c44ae811f082a267c35f877112a2181453e881501ba071c3d6813d1872006200ec007006611e4247808f017a0b546be4015808600543808033003a000200ac04300fa0984012819f08f20a3400a847f011e001c019802b00fe011c01b804b0122014c196839506160d7403383f3081634ec2824015800e00cc015807f008e005402580911622014c196839507e60c2c26f803706b9000645488b1000222aa021c5f50ee225442c688a90f7a001c40a871915922a9404784c5073a02f400a804302c5027e442888d0002221a001c6c70005024622d8002811707b40014081939e000a03fc537000501de03b800280d701ac0014079896e000a00bc01706c901b6158800280d30db4001405d9902000a02ccc9b0005013648880028097024400140478482000a022c14d0005010e09f800280670994001402b800604fc0b2401d8006067c54d8a408037006c13182348037098c00d400784c2001a00cc41507b100264d385fc800f0074003800911721f5c43582950bee027c01f87730ee21df424589711296192c5b0802b048624bc169400f8006053403b83830a8210e40524009800e)) (q (ReplayFast.packedGroup 3 0x12643cb879504861c2439f86b705020d4426b87410a9a0b4c0f28274800b001c00088b51186004443c800510ce002445d800b0b7e20f2005c0070002005c45a801110f2230c0028867001222ec66a88a30b7a00cc022800300da0164259808b018606f41e383c3098a002c1ad40098002004443c8017116a060c4518707001100160038001116a230c2de8017052a0b3454280050f3a192c00a817b107a00cc0268033001e01ac03440158002230c45a8011002a21e2008c001002e22d446185bd003222240088077107a004e1098a4f0eba1d6c4b88951000e192400088b511c218c460982a904da004a008c001000e) (q (ReplayFast.packedGroup 2 0x20f401980450006016414683a70c0e02740e087830e7e25443f78621022e04ea006c0070002002c2508005111222d446185bd0025002e000800b11460024461801110f2005c45a87070019002e00088b5118600440584009800e192400088c3116a004443c80050c6222242de886701320a541668a85092e) (ReplayFast.packedGroup 1 0x2001c32488b5002e230c2de8005111218c400482690016128445d80e9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464014 : (runProg 6 (evenMask 217) (s2464014,get4 s2464014 0) p2464014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h32 h43 h44 h52 h56 h58 h59 h61 h64 h91 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2464014 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3987,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1156 71),(R u56 Z2019 56),Z3158⟩,⟨⟨Z421,Z4115,Z421,Z421⟩,Z1468,Z2333,Z3458⟩,⟨Z739,(R u1 Z1656 1),Z2483,Z3712⟩,⟨Z984,Z1860,(R u56 Z2756 56),Z3868⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4009 u124 124),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1234 57),Z2117,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u12 Z538 12),Z4142,(R u12 Z538 12),(R u12 Z538 12)⟩,(R u32 Z1492 32),Z2356,Z3522⟩,⟨(R u65 Z824 65),Z1710,Z2547,Z3759⟩,⟨Z1035,(R Z1900 u69 69),Z2786,Z3900⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4047 u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z3328⟩,⟨⟨(R Z627 u69 69),(R Z4165 u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1529 u96 96),Z2377,Z3611⟩,⟨Z875,Z1744,(R (R Z2592 u113 113) u122 122),Z3789⟩,⟨(R u6 Z1073 6),(R u70 Z1940 70),(R u56 Z2813 56),Z3924⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4083,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 (R u12 Z1394 12) 32),(R Z2299 u61 61),Z3380⟩,⟨(R u70 Z664 70),(R u32 Z1592 32),(R (R Z2434 u107 107) u127 127),Z3652⟩,⟨(R (R Z924 u3 3) u27 27),Z1800,(R Z2721 u61 61),Z3829⟩,⟨(R u7 Z1118 7),(R u7 Z1976 7),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 Z1170 56),Z2033,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z440,(R Z4120 u124 124),Z440,Z440⟩,(R (R Z1479 u89 89) u125 125),Z2337,Z3495⟩,⟨(R u32 (R u12 Z758 12) 32),(R u65 Z1673 65),Z2487,Z3719⟩,⟨Z998,(R Z1874 u5 5),Z2760,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4013 u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1274,Z2135,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),(R Z4147 u115 115),(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R u32 Z1497 32),Z2360,Z3559⟩,⟨Z847,Z1721,(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨Z1043,(R u6 Z1909 6),Z2797,Z3906⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4054,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u123 (R u91 Z1357 91) 123),(R u43 (R u11 Z2185 11) 43),Z3337⟩,⟨(R u6 Z635 6),Z1534,Z2385,Z3616⟩,⟨Z882,(R u43 Z1748 43),(R (R Z2616 u52 52) u59 59),Z3803⟩,⟨(R u70 Z1089 70),(R u70 Z1949 70),Z2818,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4088,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1428,Z2306,Z3386⟩,⟨(R u70 Z673 70),(R (R u32 Z1609 32) u64 64),Z2444,Z3661⟩,⟨(R u91 Z935 91),(R (R Z1824 u44 44) u52 52),(R Z2726 u61 61),Z3835⟩,⟨(R u7 Z1126 7),(R u71 Z1988 71),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u56 (R u32 Z1178 32) 56),(R Z2060 u120 120),Z3200⟩,⟨⟨Z466,Z4133,Z466,Z466⟩,(R u32 Z1483 32),Z2342,Z3501⟩,⟨(R u1 Z798 1),Z1695,(R u57 Z2497 57),Z3735⟩,⟨Z1006,Z1881,(R u56 Z2766 56),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4037,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1292 u58 58),(R Z2142 u58 58),Z3317⟩,⟨⟨Z610,(R Z4152 u127 127),Z610,Z610⟩,Z1512,Z2365,Z3569⟩,⟨Z858,Z1727,(R (R Z2567 u52 52) u58 58),Z3775⟩,⟨(R Z1053 u69 69),(R u6 Z1918 6),(R Z2803 u120 120),Z3912⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4058,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1386 32),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3352⟩,⟨(R u6 Z644 6),Z1549,(R u43 Z2393 43),Z3629⟩,⟨Z892,(R u43 Z1754 43),(R (R (R Z2694 u115 115) u120 120) u124 124),Z3811⟩,⟨(R u70 Z1099 70),Z1958,Z2824,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4105,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1439,(R (R Z2325 u105 105) u125 125),Z3434⟩,⟨Z682,(R (R u32 Z1613 32) u64 64),(R (R Z2461 u44 44) u64 64),Z3684⟩,⟨Z954,Z1839,(R (R Z2747 u113 113) u125 125),Z3858⟩,⟨Z1132,(R u71 Z2000 71),(R u57 Z2928 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4003 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1214 u96 96) u120 120),(R u57 Z2072 57),(R Z3208 u125 125)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z4138,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1487,Z2348,Z3512⟩,⟨(R u1 Z806 1),Z1701,(R u57 Z2505 57),Z3752⟩,⟨(R Z1025 u5 5),Z1889,Z2771,Z3884⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4042 u115 115),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1306,Z2158,Z3321⟩,⟨⟨Z618,(R (R Z4157 u115 115) u127 127),Z618,Z618⟩,Z1517,Z2369,Z3593⟩,⟨Z868,Z1736,Z2586,Z3782⟩,⟨(R u6 Z1065 6),(R u6 Z1924 6),(R u56 Z2809 56),Z3918⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4078,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1390,Z2278,Z3373⟩,⟨(R u6 Z651 6),(R (R Z1584 u96 96) u127 127),(R Z2406 u15 15),Z3641⟩,⟨Z902,Z1773,Z2700,Z3825⟩,⟨Z1105,(R u7 Z1968 7),(R (R (R Z2857 u115 115) u120 120) u127 127),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4110 u124 124),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1452 u61 61),Z2329,Z3443⟩,⟨(R u71 Z726 71),(R u1 Z1649 1),Z2469,Z3696⟩,⟨(R Z975 u52 52),Z1849,(R (R Z2752 u113 113) u125 125),Z3862⟩,⟨(R u71 Z1150 71),Z2005,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3988,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1158,(R u56 Z2023 56),Z3178⟩,⟨⟨(R u12 Z433 12),Z4116,(R u12 Z433 12),(R u12 Z433 12)⟩,(R (R Z1476 u89 89) u125 125),Z2334,Z3488⟩,⟨(R u32 (R u12 Z751 12) 32),(R u1 Z1659 1),Z2484,Z3713⟩,⟨Z990,Z1863,(R u56 Z2757 56),Z3873⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4010 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1237 u9 9) u27 27),Z2122,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R u12 Z553 12) u44 44),(R Z4144 u124 124),(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R u32 Z1493 32),Z2357,Z3524⟩,⟨(R u65 Z830 65),Z1715,Z2548,Z3760⟩,⟨Z1037,(R Z1901 u69 69),Z2787,Z3901⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4049,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),Z3331⟩,⟨⟨(R Z628 u69 69),(R (R Z4166 u124 124) u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1530 u96 96),Z2381,Z3613⟩,⟨Z876,Z1745,(R Z2593 u122 122),Z3791⟩,⟨(R u6 Z1074 6),(R u70 Z1941 70),(R u56 Z2814 56),Z3925⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4084 u115 115),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u12 Z1395 12),(R Z2301 u61 61),Z3382⟩,⟨(R u70 Z667 70),(R u32 Z1593 32),Z2435,Z3654⟩,⟨Z925,Z1812,(R Z2722 u61 61),Z3830⟩,⟨(R u7 Z1120 7),(R u7 Z1977 7),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 (R u32 Z1172 32) 56),Z2039,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z453,Z4121,Z453,Z453⟩,(R (R Z1480 u89 89) u125 125),Z2339,Z3496⟩,⟨(R (R Z786 u76 76) u96 96),(R (R Z1687 u105 105) u113 113),(R u57 Z2490 57),Z3721⟩,⟨Z1001,(R Z1875 u5 5),Z2762,Z3877⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4014 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1275,(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z4148,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1499,Z2361,Z3563⟩,⟨Z849,Z1722,(R (R Z2563 u52 52) u58 58),Z3764⟩,⟨Z1045,(R u6 Z1912 6),(R Z2800 u120 120),Z3907⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4055,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u123 (R u91 Z1366 91) 123),(R u43 (R u11 Z2188 11) 43),Z3339⟩,⟨(R u6 Z638 6),(R u32 Z1536 32),(R u43 Z2387 43),Z3619⟩,⟨Z884,Z1749,(R (R Z2618 u52 52) u59 59),Z3805⟩,⟨(R u70 Z1091 70),(R u70 Z1950 70),Z2819,Z3929⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4089 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1429,Z2311,Z3388⟩,⟨(R u70 Z676 70),(R (R u32 Z1610 32) u64 64),(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R Z947 u115 115),(R (R Z1825 u44 44) u52 52),Z2729,Z3837⟩,⟨(R u7 Z1127 7),(R u71 Z1991 71),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 (R u32 Z1181 32) 56),(R Z2061 u120 120),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z468 u76 76),(R Z4134 u115 115),(R Z468 u76 76),(R Z468 u76 76)⟩,(R u32 Z1484 32),Z2343,Z3505⟩,⟨(R u1 Z800 1),Z1696,(R u57 Z2499 57),Z3743⟩,⟨Z1013,Z1883,(R u56 Z2767 56),Z3881⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4039,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1293 u58 58),(R (R Z2143 u44 44) u58 58),Z3318⟩,⟨⟨Z612,(R Z4153 u115 115),Z612,Z612⟩,Z1513,Z2366,Z3570⟩,⟨Z860,Z1730,Z2579,Z3776⟩,⟨Z1057,(R u6 Z1920 6),Z2806,Z3915⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4060 u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 (R u12 Z1387 12) 32),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3353⟩,⟨(R u6 Z647 6),(R (R Z1560 u15 15) u27 27),(R u43 Z2394 43),Z3632⟩,⟨Z894,(R u43 Z1760 43),(R (R (R Z2695 u115 115) u120 120) u124 124),Z3816⟩,⟨(R u70 Z1100 70),(R u7 Z1962 7),Z2832,Z3935⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4106,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1440,(R Z2326 u125 125),Z3437⟩,⟨(R u71 Z714 71),Z1640,Z2464,Z3689⟩,⟨Z956,Z1841,(R (R Z2748 u113 113) u125 125),Z3859⟩,⟨(R u71 Z1142 71),(R u71 Z2002 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3974 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4004 u115 115),Z35,Z35⟩,(R (R Z1215 u96 96) u120 120),(R u57 (R u43 Z2076 43) 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),(R Z4139 u127 127),(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1488,Z2351,Z3517⟩,⟨(R u1 Z809 1),Z1704,(R u57 Z2506 57),Z3756⟩,⟨(R Z1027 u5 5),Z1890,Z2778,Z3885⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4043,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1307,Z2161,Z3323⟩,⟨⟨Z619,(R Z4159 u124 124),Z619,Z619⟩,Z1525,Z2371,Z3596⟩,⟨Z871,Z1741,(R (R Z2588 u113 113) u122 122),Z3784⟩,⟨(R u6 Z1067 6),(R u6 Z1925 6),(R u56 Z2810 56),Z3921⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4079,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u12 Z1391 12),Z2280,Z3375⟩,⟨(R u6 Z653 6),(R u32 Z1588 32),Z2410,Z3642⟩,⟨Z905,(R (R Z1796 u107 107) u115 115),Z2703,Z3826⟩,⟨Z1110,(R u7 Z1971 7),(R u56 Z2862 56),Z3941⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4111,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1453 u61 61),Z2330,Z3445⟩,⟨(R u71 Z727 71),(R u1 Z1650 1),Z2478,Z3707⟩,⟨(R Z976 u52 52),Z1851,Z2753,Z3863⟩,⟨(R u71 Z1152 71),Z2011,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3991,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1163,(R u56 Z2025 56),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u12 Z434 12),(R Z4117 u115 115),(R u12 Z434 12),(R u12 Z434 12)⟩,(R (R Z1477 u89 89) u125 125),Z2335,Z3489⟩,⟨(R u12 Z752 12),Z1661,Z2485,Z3715⟩,⟨Z992,Z1866,Z2758,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4011,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1269,Z2124,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z580,Z4145,Z580,Z580⟩,(R u32 Z1494 32),Z2358,Z3525⟩,⟨(R (R Z840 u89 89) u113 113),Z1716,Z2551,Z3761⟩,⟨Z1039,(R Z1904 u69 69),Z2788,Z3902⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4051,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1320 u89 89) u122 122),(R Z2169 u122 122),Z3333⟩,⟨⟨(R Z632 u69 69),(R Z4167 u127 127),(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1531 u96 96),Z2382,Z3614⟩,⟨Z878,Z1746,Z2606,Z3792⟩,⟨(R u6 Z1076 6),(R u70 Z1944 70),(R u56 Z2815 56),Z3926⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4085,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u91 Z1403 91),(R Z2302 u61 61),Z3384⟩,⟨(R u70 Z668 70),(R u32 Z1595 32),Z2437,Z3656⟩,⟨(R u91 Z926 91),(R (R Z1820 u44 44) u52 52),(R Z2724 u61 61),Z3831⟩,⟨(R u7 Z1122 7),(R u7 Z1978 7),(R u56 (R Z2882 u52 52) 56),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1174 32),Z2042,Z3198⟩,⟨⟨Z454,(R Z4122 u127 127),Z454,Z454⟩,Z1481,Z2340,Z3498⟩,⟨Z792,Z1693,(R u57 Z2493 57),Z3722⟩,⟨Z1003,(R Z1876 u5 5),(R u56 Z2764 56),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4032,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1277,(R (R Z2140 u44 44) u58 58),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u15 15),(R Z4150 u124 124),(R (R (R Z606 u5 5) u9 9) u15 15),(R (R (R Z606 u5 5) u9 9) u15 15)⟩,Z1500,Z2362,Z3564⟩,⟨Z854,Z1724,(R (R Z2565 u52 52) u58 58),Z3767⟩,⟨Z1048,(R u6 Z1914 6),(R Z2801 u120 120),Z3908⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4056,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u91 (R (R Z1369 u75 75) u89 89) 91),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3341⟩,⟨(R u6 Z641 6),(R u32 Z1538 32),(R u43 Z2388 43),Z3620⟩,⟨Z886,(R u43 Z1751 43),(R (R Z2619 u52 52) u59 59),Z3806⟩,⟨(R u70 Z1093 70),(R u70 Z1951 70),Z2820,Z3930⟩⟩,⟨⟨⟨Z315,Z4102,Z315,Z315⟩,Z1431,Z2317,Z3390⟩,⟨(R u70 Z677 70),(R (R u32 Z1611 32) u64 64),(R (R Z2458 u44 44) u64 64),Z3665⟩,⟨Z951,Z1828,Z2730,Z3839⟩,⟨(R u7 Z1129 7),(R u71 Z1993 71),(R u57 Z2926 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1190,(R u57 (R u43 Z2067 43) 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z469 u76 76),Z4135,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u32 Z1485 32),Z2345,Z3509⟩,⟨(R u1 Z802 1),Z1698,(R u57 Z2502 57),Z3746⟩,⟨Z1019,Z1884,(R u56 Z2768 56),Z3882⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4040,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z1294 u58 58),Z2154,Z3319⟩,⟨⟨Z613,(R (R Z4155 u115 115) u124 124),Z613,Z613⟩,Z1514,Z2367,Z3589⟩,⟨Z863,Z1731,Z2580,Z3778⟩,⟨(R u6 Z1060 6),(R u6 Z1921 6),(R u56 Z2807 56),Z3916⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4061,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1388 32),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3359⟩,⟨(R u6 Z648 6),(R u91 Z1571 91),Z2396,Z3633⟩,⟨Z896,(R u43 Z1763 43),(R (R Z2697 u115 115) u124 124),Z3817⟩,⟨(R u70 Z1102 70),(R u7 Z1965 7),(R (R (R Z2853 u115 115) u120 120) u127 127),Z3936⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4107 u115 115),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1450 u61 61),(R (R Z2327 u105 105) u125 125),Z3439⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),Z2467,Z3690⟩,⟨Z963,Z1847,(R Z2750 u125 125),Z3860⟩,⟨(R u71 Z1144 71),(R u71 Z2003 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4005,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1223 57),(R u57 (R u43 Z2078 43) 57),Z3231⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z4140,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1490,Z2353,Z3519⟩,⟨(R u1 Z811 1),Z1705,Z2511,Z3757⟩,⟨Z1032,Z1892,Z2784,Z3886⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4045 u124 124),(R u6 Z259 6),(R u6 Z259 6)⟩,Z1312,(R (R Z2164 u105 105) u122 122),Z3325⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,Z1526,Z2372,Z3602⟩,⟨Z872,Z1742,(R (R Z2589 u113 113) u122 122),Z3786⟩,⟨(R u6 Z1069 6),(R u70 Z1935 70),(R u56 Z2811 56),Z3922⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4081,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 (R u12 Z1392 12) 32),Z2283,Z3376⟩,⟨Z656,(R u32 Z1589 32),Z2412,Z3645⟩,⟨Z911,(R (R Z1797 u107 107) u115 115),Z2707,Z3827⟩,⟨(R u7 Z1113 7),(R u7 Z1973 7),(R u56 Z2863 56),Z3942⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4112 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1457,Z2331,Z3446⟩,⟨(R u71 Z732 71),(R u1 Z1653 1),Z2480,Z3708⟩,⟨(R Z977 u52 52),Z1852,(R u56 Z2754 56),Z3864⟩,⟨(R u71 Z1153 71),(R u56 Z2014 56),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1168 32),(R u56 Z2028 56),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u12 Z437 12),Z4118,(R u12 Z437 12),(R u12 Z437 12)⟩,(R Z1478 u125 125),Z2336,Z3491⟩,⟨(R u32 Z755 32),(R u65 Z1670 65),Z2486,Z3716⟩,⟨Z993,Z1869,Z2759,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4012,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1271,Z2126,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z590,(R Z4146 u127 127),Z590,Z590⟩,(R u32 Z1496 32),Z2359,Z3539⟩,⟨Z845,Z1720,Z2560,Z3762⟩,⟨Z1041,Z1905,Z2796,Z3905⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4052,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u123 (R u91 Z1355 91) 123),(R u43 Z2181 43),Z3335⟩,⟨Z633,(R Z1533 u96 96),(R u43 Z2383 43),Z3615⟩,⟨Z880,Z1747,(R (R Z2615 u52 52) u59 59),Z3801⟩,⟨(R u6 Z1077 6),(R u70 Z1947 70),Z2817,(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4087 u124 124),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1427 u76 76) u96 96) u124 124),Z2304,Z3385⟩,⟨(R u70 Z670 70),(R u32 Z1599 32),Z2439,Z3658⟩,⟨(R u91 Z929 91),(R (R Z1823 u44 44) u52 52),(R Z2725 u61 61),Z3833⟩,⟨(R u7 Z1124 7),Z1979,(R (R u56 Z2883 56) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 Z1176 56),Z2048,Z3199⟩,⟨⟨Z457,Z4132,Z457,Z457⟩,(R u32 Z1482 32),Z2341,Z3500⟩,⟨(R u1 Z795 1),Z1694,(R u57 Z2496 57),Z3733⟩,⟨Z1004,Z1880,(R u56 Z2765 56),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4034,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1291 u58 58),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z609,Z4151,Z609,Z609⟩,Z1506,Z2363,Z3566⟩,⟨Z856,Z1725,(R Z2566 u58 58),Z3773⟩,⟨(R Z1051 u69 69),(R u6 Z1915 6),(R Z2802 u120 120),Z3911⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4057 u115 115),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1375,Z2260,Z3351⟩,⟨(R u6 Z642 6),(R u32 Z1543 32),Z2390,Z3623⟩,⟨Z889,Z1752,Z2689,Z3809⟩,⟨(R u70 Z1097 70),Z1952,Z2823,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4104,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1433,(R (R Z2323 u105 105) u125 125),Z3433⟩,⟨(R u70 Z679 70),(R (R u32 Z1612 32) u64 64),(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z952,Z1837,Z2736,Z3854⟩,⟨(R u7 Z1130 7),(R u71 Z1999 71),(R u57 Z2927 57),(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4002,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1213 u96 96) u120 120),(R u57 Z2070 57),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),(R Z4137 u124 124),(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1486,Z2346,Z3510⟩,⟨(R u1 Z804 1),Z1699,(R u57 Z2503 57),Z3749⟩,⟨Z1022,Z1886,Z2770,Z3883⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4041,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1295 u58 58),Z2156,Z3320⟩,⟨⟨Z616,(R Z4156 u115 115),Z616,Z616⟩,Z1516,Z2368,Z3591⟩,⟨Z866,Z1733,Z2583,Z3780⟩,⟨(R u6 Z1063 6),(R u6 Z1923 6),(R u56 Z2808 56),Z3917⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R Z4062 u127 127),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,(R u12 Z1389 12),Z2276,Z3372⟩,⟨(R u6 Z650 6),(R u91 Z1572 91),(R u43 Z2399 43),Z3635⟩,⟨Z898,(R Z1769 u3 3),(R (R (R Z2698 u115 115) u120 120) u124 124),Z3823⟩,⟨(R u70 Z1103 70),(R u7 Z1967 7),(R (R (R Z2854 u115 115) u120 120) u127 127),(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4108,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1451 u61 61),(R (R Z2328 u105 105) u125 125),Z3441⟩,⟨(R u71 Z721 71),(R u1 Z1647 1),Z2468,Z3691⟩,⟨(R Z973 u52 52),Z1848,(R (R Z2751 u113 113) u125 125),Z3861⟩,⟨(R u71 Z1148 71),(R u71 Z2004 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z3978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4006,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),(R Z4141 u115 115),(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1491,Z2354,Z3521⟩,⟨(R u65 Z821 65),Z1707,Z2541,Z3758⟩,⟨Z1034,Z1895,Z2785,Z3896⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4046,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),Z3327⟩,⟨⟨Z625,(R Z4161 u127 127),Z625,Z625⟩,(R Z1528 u96 96),Z2374,Z3610⟩,⟨Z873,Z1743,(R (R Z2591 u113 113) u122 122),Z3787⟩,⟨(R u6 Z1071 6),(R u70 Z1938 70),(R u56 Z2812 56),Z3923⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4082,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1393 32),(R Z2297 u61 61),Z3378⟩,⟨(R u70 Z661 70),(R u32 Z1590 32),(R (R Z2433 u107 107) u127 127),Z3651⟩,⟨(R (R Z919 u3 3) u27 27),Z1799,Z2712,Z3828⟩,⟨(R u7 Z1116 7),(R u7 Z1974 7),(R u56 Z2875 56),Z3946⟩⟩,⟨⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z4114,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,Z1462,Z2332,Z3456⟩,⟨(R Z735 u75 75),(R u1 Z1655 1),Z2482,Z3710⟩,⟨Z981,Z1857,(R u56 Z2755 56),Z3866⟩,⟨(R u71 Z1155 71),(R u56 Z2017 56),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464014 ok2464014)
