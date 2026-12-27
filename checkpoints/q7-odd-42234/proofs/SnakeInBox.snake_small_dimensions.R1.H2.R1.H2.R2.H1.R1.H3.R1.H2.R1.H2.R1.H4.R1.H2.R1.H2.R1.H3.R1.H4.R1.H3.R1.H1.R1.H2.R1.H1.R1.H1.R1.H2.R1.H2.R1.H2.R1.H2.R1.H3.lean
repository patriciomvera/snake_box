import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 1187857) (lf 2031751) (lf 1187857) (lf 1187857)) (lf 7583703087) (lf 51132995510293) (lf 111225898279995991998988336)) (node (node (lf 119309428007061) (lf 128655075131446) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559979) (lf 139103053717661) (lf 3244303)) (node (lf 88521290514576) (lf 13624713411) (lf 131407277777095) (lf 3506497))) (node (node (node (lf 565253) (lf 12214902838) (lf 565253) (lf 565253)) (lf 129204227498147) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 14362484822) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 122060287959190) (lf 136904768684216)) (node (node (lf 120407060603027) (lf 119860995244116) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 122610245099679) (lf 3162395)) (node (lf 8338730055520019054755) (lf 15369609413) (lf 136905372803303) (lf 3244369))) (node (node (node (lf 11342651529) (lf 16107217008) (lf 11342651529) (lf 11342651529)) (lf 11611234469) (lf 14966989007) (lf 69826438291535)) (node (node (lf 954848892909928580) (lf 17046839422) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015642841255) (lf 16711885013) (lf 17114710206)) (node (node (lf 10537361557) (lf 125358956118106) (lf 10537361557) (lf 10537361557)) (lf 4228309023) (lf 12987084339227268874272) (lf 3522857)) (node (lf 30239321546787) (lf 8486466157489704943750) (lf 9150666052579048063144) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 12483354682) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 1080978823360118928) (lf 140203773485231)) (node (node (lf 118209782210711) (lf 116559507521576) (lf 118209782210711) (lf 118209782210711)) (lf 3825541145) (lf 999920078253801626) (lf 3416479)) (node (node (lf 10805829787) (lf 16913317990) (lf 10805829787) (lf 10805829787)) (lf 1144019321196298398) (lf 1603338648727093284) (lf 3359031)) (node (lf 127005875298467) (lf 972891882010476680) (lf 1071986469458690250) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 1053962173398221003) (lf 130307900350637)) (node (node (lf 663569) (lf 17046757502) (lf 663569) (lf 663569)) (lf 97318524526761) (lf 121510330671253) (lf 1085498367919587536)) (node (node (lf 7969822190145161576584) (lf 139650191573046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 1826911) (lf 3227925)) (node (lf 2885984291) (lf 15235375299) (lf 1044962122311188646) (lf 3342661))) (node (node (node (lf 1613957) (lf 14228168788) (lf 1613957) (lf 1613957)) (lf 129205167055019) (lf 15906611405) (lf 62129856929895)) (node (node (lf 801725406134829203) (lf 15302008932) (lf 801725406134829203) (lf 801725406134829203)) (lf 169328817668116) (lf 1777753) (lf 16980345020)) (node (node (lf 120409073901723) (lf 131955623329876) (lf 120409073901723) (lf 120409073901723)) (lf 499741) (lf 140202699579551) (lf 3490077)) (node (lf 3020234789) (lf 56630687883331) (lf 136904835915945) (lf 3359063))) (node (node (node (lf 630801) (lf 2064517) (lf 630801) (lf 630801)) (lf 12685025453) (lf 16040714443) (lf 140203907735787)) (node (node (lf 30238650343447) (lf 116558433779736) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552530070) (lf 1794139) (lf 8658083953)) (node (node (lf 14832378013) (lf 16644784218) (lf 14832378013) (lf 14832378013)) (lf 69823216705591) (lf 15369789603) (lf 3309867)) (node (lf 56628540153895) (lf 14564335815) (lf 59930564976683) (lf 3424613))) (node (node (node (lf 647215) (lf 14362402902) (lf 647215) (lf 647215)) (lf 11879702695) (lf 696339) (lf 9372026984762366017710)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 6241869909) (lf 3383707)) (node (node (lf 10671579287) (lf 16913350762) (lf 10671579287) (lf 10671579287)) (lf 4228325425) (lf 128108474179749) (lf 3506487)) (node (lf 8486322024707362447494) (lf 1044953874766004360) (lf 1071985919098699946) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 1106053) (lf 1597575) (lf 1597575)) (lf 58827026554915) (lf 6241787981) (lf 132507057823949)) (node (node (lf 1712273) (lf 11275477032) (lf 1712273) (lf 1712273)) (lf 797232803100295312) (lf 120960574849172) (lf 1085498367650955440)) (node (node (lf 50029859676187) (lf 125356808634426) (lf 50029859676187) (lf 50029859676187)) (lf 102816351084699) (lf 8523604055) (lf 3227927)) (node (lf 11476967587) (lf 55531042021443) (lf 62129454243941) (lf 3342663))) (node (node (node (lf 581639) (lf 14630821978) (lf 581639) (lf 581639)) (lf 1417261) (lf 5436465223) (lf 62129856897103)) (node (node (lf 1946361877) (lf 15704662122) (lf 1946361877) (lf 1946361877)) (lf 1396149973103861798) (lf 5973385241) (lf 69826438225983)) (node (node (lf 981886983818403986) (lf 119861129461846) (lf 981886983818403986) (lf 981886983818403986)) (lf 138551150198956) (lf 6376104017) (lf 3227941)) (node (lf 125905424130211) (lf 14430036163) (lf 132506789388457) (lf 3391835))) (node (node (node (lf 1417361) (lf 1187975) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 84023517438318590189256710) (lf 126454038577176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1515577) (lf 6107521051) (lf 3187075)) (node (node (lf 1302559) (lf 128658162139236) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 15772442819) (lf 3260721)) (node (lf 88859811084653856798556166) (lf 14564335813) (lf 131407546245347) (lf 3408231))) (node (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 745539) (lf 9372022478413690945710)) (node (node (lf 48930482233353) (lf 16912810024) (lf 48930482233353) (lf 48930482233353)) (lf 136351858475160) (lf 6241820701) (lf 3178765)) (node (node (lf 14966579351) (lf 139654083887216) (lf 14966579351) (lf 14966579351)) (lf 11806492702015303843872) (lf 1062975421309026468) (lf 3440955)) (node (lf 57727649128485) (lf 58829979623499) (lf 62129722712109) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 10201636888) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 13758980293) (lf 139104127590605)) (node (node (lf 188435) (lf 12483436602) (lf 188435) (lf 188435)) (lf 12550856883) (lf 122610110881991) (lf 16712007896)) (node (node (lf 10404224882845128286226) (lf 16644522042) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846779546229620890) (lf 69825364451415) (lf 3424537)) (node (lf 12013854883) (lf 14295802051) (lf 132506789404901) (lf 3342667))) (node (node (node (lf 1630343) (lf 15436128358) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 6375989319) (lf 69826438324327)) (node (node (lf 117108257235091) (lf 2031761) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036613654) (lf 119311441764505) (lf 14093889002892771967038)) (node (node (lf 4093911069) (lf 131955757547606) (lf 4093911069) (lf 4093911069)) (lf 4228341815) (lf 12986931216839938277408) (lf 3375401)) (node (lf 1026913085091496068) (lf 15503909063) (lf 16712081641) (lf 3408225))) (node (node (node (lf 1679493) (lf 11275395112) (lf 1679493) (lf 1679493)) (lf 3288719399) (lf 12396716465226540220432) (lf 140203773485287)) (node (node (lf 118208171548823) (lf 16912678936) (lf 118208171548823) (lf 118208171548823)) (lf 3825655849) (lf 121510733373595) (lf 3260675)) (node (node (lf 4228112407) (lf 139653278580836) (lf 4228112407) (lf 4228112407)) (lf 140200551833775) (lf 59930430971941) (lf 3424565)) (node (lf 127005338443943) (lf 15637979273) (lf 130307900334251) (lf 3539303))) (node (node (node (lf 1433759) (lf 15704580202) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 5973385237) (lf 62129454063665)) (node (node (lf 101715094462613) (lf 117659958689846) (lf 101715094462613) (lf 101715094462613)) (lf 1414164371881812010) (lf 121510733455517) (lf 3293453)) (node (lf 2214830105) (lf 5033730115) (lf 1612349146718330918) (lf 3375425)) (node (lf 89464347826477860678582280) (lf 120410416455883) (lf 62129722662957) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 139273) (lf 2064391) (lf 139273) (lf 139273)) (lf 7583703085) (lf 12544200349672429617172) (lf 111225898279995991730552880)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559963) (lf 995415378645057692) (lf 3260687)) (node (lf 88521290481808) (lf 15235326147) (lf 131407143297191) (lf 3522881))) (node (node (node (lf 1122437) (lf 12482723845) (lf 1122437) (lf 1122437)) (lf 129205167038635) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 14630469649) (lf 10403111059) (lf 10403111059)) (lf 837769598262853778) (lf 118761685827734) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 125358553464916) (lf 120409073885339) (lf 120409073885339)) (lf 4094124077) (lf 140202699612367) (lf 3195163)) (node (lf 1351717) (lf 15369674949) (lf 16175145191) (lf 3342673))) (node (node (node (lf 6198790635083801870468) (lf 2031621) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992683) (lf 16040730831) (lf 69826438291503)) (node (node (lf 954848893111279748) (lf 92369177608216) (lf 954848893111279748) (lf 954848893111279748)) (lf 105015642841239) (lf 14564368537) (lf 17114579134)) (node (node (lf 12684861595) (lf 126458467762266) (lf 12684861595) (lf 12684861595)) (lf 8523341879) (lf 15504023779) (lf 3195179)) (node (lf 56627600613411) (lf 14564253893) (lf 1925227) (lf 3539297))) (node (node (node (lf 253969) (lf 14227767303) (lf 253969) (lf 253969)) (lf 4228243495) (lf 712789) (lf 140203773452495)) (node (node (lf 6715326495144419672198) (lf 117659019165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825541145) (lf 120960977551514) (lf 3449251)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (lf 1144019321196232862) (lf 130307766132963) (lf 3408183)) (node (lf 127005875364007) (lf 1044949476048404616) (lf 1071986469458690218) (lf 3539307)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 5436448843) (lf 139104127639757)) (node (node (lf 1187977) (lf 10200743953) (lf 1187977) (lf 1187977)) (lf 132503030849709) (lf 120960776315076) (lf 1085498367919587504)) (node (node (lf 7969822190145161560200) (lf 116560715481146) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276715) (lf 6376087639) (lf 3277077)) (node (lf 2886000675) (lf 1017924579749298371) (lf 1071984270166769830) (lf 3162439))) (node (node (node (lf 73735) (lf 14362001413) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 8707854109071898132676) (lf 69826572574827)) (node (node (lf 1220629) (lf 15435874321) (lf 1220629) (lf 1220629)) (lf 169328549068820) (lf 5973401685) (lf 139104060407996)) (node (node (lf 120409073868947) (lf 16644735060) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021037) (lf 1004422578034032798) (lf 3522847)) (node (lf 6778331173) (lf 56630687948871) (lf 15638257833) (lf 3473751))) (node (node (node (lf 630813) (lf 17046683653) (lf 630813) (lf 630813)) (lf 15906250925) (lf 14966972615) (lf 132507192090831)) (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 6241869899) (lf 1056895)) (node (node (lf 12684861589) (lf 16913219674) (lf 12684861589) (lf 12684861589)) (lf 69823216705567) (lf 15772475619) (lf 3326251)) (node (lf 56628540137507) (lf 14027382921) (lf 1630363545496281162) (lf 3457381))) (node (node (node (lf 9961593105864873607174) (lf 14630469639) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 745559) (lf 8855513644349823500462)) (node (node (lf 18143619768341) (lf 128654135607336) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 6241869901) (lf 3178761)) (node (node (lf 12819095707) (lf 139653681234026) (lf 12819095707) (lf 12819095707)) (lf 11806195463340117327904) (lf 1062977070778040516) (lf 3522871)) (node (lf 8486322024707295297670) (lf 1663051) (lf 1941613) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 1187845) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 7315529805) (lf 132507057823917)) (node (node (lf 1543675923) (lf 12214255633) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328720) (lf 990910679573102740) (lf 1085497268139327664)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221098) (lf 6376054815) (lf 3277079)) (node (lf 12013838499) (lf 55531042086981) (lf 57731273498665) (lf 3162443))) (node (node (node (lf 1122439) (lf 15301640197) (lf 1122439) (lf 1122439)) (lf 3288703019) (lf 6376005711) (lf 62129856897071)) (node (node (lf 5704458261) (lf 16107044881) (lf 5704458261) (lf 5704458261)) (lf 1396149973103861782) (lf 1549287205854937112) (lf 1720445434923434078)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 138551150198940) (lf 6376005665) (lf 3162407)) (node (lf 125905692565667) (lf 15503777987) (lf 16712016101) (lf 3277149))) (node (node (node (lf 1679505) (lf 10200743943) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 1712209) (lf 132507192058031)) (node (node (lf 84023517546408279781031942) (lf 128653061865496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 466999) (lf 12765570287955624935450) (lf 3195139)) (node (node (lf 2214846491) (lf 131956697071716) (lf 2214846491) (lf 2214846491)) (lf 140200551866551) (lf 15772442787) (lf 3309873)) (node (lf 100616656707747) (lf 15638077637) (lf 131407546245323) (lf 3424615))) (node (node (node (lf 1302663) (lf 15435874311) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 745491) (lf 1974385)) (node (node (lf 84628054252200188107210772) (lf 139649252048936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136351858360472) (lf 12839352759550854397980) (lf 3195149)) (node (node (lf 14966841503) (lf 2064632) (lf 14966841503) (lf 14966841503)) (lf 11806492702015035408416) (lf 1062977070777794724) (lf 3473723)) (node (lf 89462576903014139050622984) (lf 58829979639883) (lf 59930565189709) (lf 3482023)))) (node (node (node (node (lf 73733) (lf 11274616837) (lf 73733) (lf 73733)) (lf 102816082665643) (lf 14832738507) (lf 139104127590573)) (node (node (lf 221203) (lf 14227767313) (lf 221203) (lf 221203)) (lf 12282388643) (lf 122610110881943) (lf 16712007864)) (node (node (lf 10404368998033204142098) (lf 16912957498) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855786745484361882) (lf 69825364418591) (lf 3473689)) (node (lf 15235080355) (lf 15369543875) (lf 136904835916005) (lf 3391821))) (node (node (node (lf 1122313) (lf 15704342533) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 7449862223) (lf 61030076833871)) (node (node (lf 117108525670547) (lf 2064401) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091763) (lf 16711885015) (lf 1720444884026638398)) (node (node (lf 4093878293) (lf 16644751446) (lf 4093878293) (lf 4093878293)) (lf 4228341791) (lf 12987084340327049003040) (lf 3408169)) (node (lf 1026915284114751620) (lf 127007486173379) (lf 136905372803241) (lf 3440993))) (node (node (node (lf 1417373) (lf 12214255623) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 14027448525) (lf 131407411994831)) (node (node (lf 118209782161559) (lf 139648178307096) (lf 118209782161559) (lf 118209782161559)) (lf 3825655833) (lf 122610245001371) (lf 3293443)) (node (node (lf 6375596055) (lf 128658296356966) (lf 6375596055) (lf 6375596055)) (lf 140200551833759) (lf 1603340847951945796) (lf 3473717)) (node (lf 127005875314855) (lf 15638143185) (lf 131407411962059) (lf 3359083))) (node (node (node (lf 1695903) (lf 16107044871) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 6241820693) (lf 111225898279995991999184976)) (node (node (lf 101715094462601) (lf 119858981978166) (lf 101715094462601) (lf 101715094462601)) (lf 1414164371881811994) (lf 139103053766861) (lf 3326221)) (node (lf 2214830105) (lf 5033746499) (lf 1612345848116068390) (lf 3408193)) (node (lf 89464347826477860678565896) (lf 120410282221763) (lf 13429734148748914294828) (lf 3449251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 981897982156300482) (lf 139104127639781)) (node (node (lf 270353) (lf 2064519) (lf 270353) (lf 270353)) (lf 7583703081) (lf 121510599237829) (lf 111225898279994892218925104)) (node (node (lf 7969822190145161576596) (lf 16644489270) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399648939) (lf 1135028616763637916) (lf 3326223)) (node (lf 1335331) (lf 13624729795) (lf 1071984270166999238) (lf 3547567))) (node (node (node (lf 1220741) (lf 12483338298) (lf 1220741) (lf 1220741)) (lf 102816082649251) (lf 14832738501) (lf 9298240007367613317292)) (node (node (lf 12013723795) (lf 14630920282) (lf 12013723795) (lf 12013723795)) (lf 1387141674337337364) (lf 999917878962077846) (lf 16980476124)) (node (node (lf 102815008776339) (lf 126458065109076) (lf 102815008776339) (lf 102815008776339)) (lf 4094124061) (lf 140202699612319) (lf 3244315)) (node (lf 2751766563) (lf 8412670172895966150788) (lf 132506789404841) (lf 3375445))) (node (node (node (lf 237585) (lf 2031749) (lf 237585) (lf 237585)) (lf 15906218155) (lf 13893198023) (lf 110621361574202983892762670)) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 136903762026649) (lf 140203706269886)) (node (node (lf 14832345243) (lf 128657491050586) (lf 14832345243) (lf 14832345243)) (lf 8523341871) (lf 15772459235) (lf 3244331)) (node (lf 30239724216359) (lf 15637995717) (lf 61030211084363) (lf 3375461))) (node (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (lf 7449468967) (lf 745557) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 119858042454056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107875993) (lf 122060489179290) (lf 3482023)) (node (node (lf 12819112095) (lf 131957099724906) (lf 12819112095) (lf 12819112095)) (lf 1144019320927797406) (lf 128108474425541) (lf 3424567)) (node (lf 6715398561535624495238) (lf 1044953874094915720) (lf 1071986469458493610) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 5167996997) (lf 139104127639725)) (node (node (lf 1319057) (lf 10201735192) (lf 1319057) (lf 1319057)) (lf 132503030849705) (lf 120960776315028) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 105015911276699) (lf 6376087631) (lf 3293461)) (node (lf 1306066984232058915) (lf 1613893) (lf 1071983720075411622) (lf 3211591))) (node (node (node (lf 188423) (lf 14362386518) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 1695823) (lf 62129856929871)) (node (node (lf 1677893651) (lf 15436226662) (lf 1677893651) (lf 1677893651)) (lf 169328817504276) (lf 48934106603545) (lf 139104060407996)) (node (node (lf 837756402579759250) (lf 16913170516) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 1144036915530023070) (lf 3522851)) (node (lf 6778363941) (lf 12027664488512300269574) (lf 136905372803301) (lf 3490135))) (node (node (node (lf 9887797121271134814212) (lf 17046741118) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 16040714439) (lf 132507192090799)) (node (node (lf 47832446984211) (lf 119856968712216) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 6241869851) (lf 1056881)) (node (node (lf 14832345237) (lf 139652607492186) (lf 14832345237) (lf 14832345237)) (lf 69823216672799) (lf 15504007363) (lf 3178801)) (node (lf 56628540203047) (lf 15638143175) (lf 1630363545496281130) (lf 3539301))) (node (node (node (lf 1302673) (lf 14630838362) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 712771) (lf 9372026984762365821102)) (node (node (lf 48932092846103) (lf 131952670539816) (lf 48932092846103) (lf 48932092846103)) (lf 101717040758936) (lf 6241869853) (lf 3211529)) (node (node (lf 14966579355) (lf 16644964464) (lf 14966579355) (lf 14966579355)) (lf 11806492702015303909424) (lf 1062977070778040484) (lf 3359035)) (node (lf 1384489) (lf 43435877294147) (lf 62129722712165) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 1187973) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 100344827939109294114947140) (lf 139104396091597)) (node (node (lf 1812111379) (lf 12215001142) (lf 1812111379) (lf 1812111379)) (lf 1080961229026295952) (lf 1761367) (lf 1859763)) (node (node (lf 50031738740763) (lf 128655343566906) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221082) (lf 8523604047) (lf 3375385)) (node (lf 15235063971) (lf 11953868503918561476612) (lf 62129454243881) (lf 3195211))) (node (node (node (lf 1237127) (lf 15301910628) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 7449747535) (lf 69826572574799)) (node (node (lf 5704491029) (lf 16107315312) (lf 5704491029) (lf 5704491029)) (lf 1396146674501730326) (lf 14564384981) (lf 1720445434923434046)) (node (node (lf 2214830107) (lf 126458199326806) (lf 2214830107) (lf 2214830107)) (lf 138551150084252) (lf 5973352481) (lf 3211559)) (node (lf 125905692598437) (lf 14430101703) (lf 136904835899561) (lf 3318163))) (node (node (node (lf 1286277) (lf 10201653272) (lf 1286277) (lf 1286277)) (lf 1433647) (lf 7583965263) (lf 140203907735759)) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (lf 3825655849) (lf 122610379350219) (lf 3219847)) (node (node (lf 2080595991) (lf 16644866148) (lf 2080595991) (lf 2080595991)) (lf 140200551866543) (lf 8634112179769926238370) (lf 3375413)) (node (lf 127004935774371) (lf 15638143173) (lf 131407546245291) (lf 3457383))) (node (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 1744981) (lf 62129722695729)) (node (node (lf 84628054252200188107210760) (lf 102266795671606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1531963) (lf 121510733455565) (lf 3244301)) (node (node (lf 1318945) (lf 17047683198) (lf 1318945) (lf 1318945)) (lf 11806492700915523780640) (lf 1892455) (lf 3522875)) (node (lf 89464347826477860678582308) (lf 58829979607107) (lf 59930565189677) (lf 3506545)))) (node (node (node (node (lf 172037) (lf 11275378728) (lf 172037) (lf 172037)) (lf 129204361732267) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 14228267092) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 122609976533143) (lf 16711876792)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 122610245099727) (lf 3490073)) (node (lf 12013887651) (lf 125908377182403) (lf 15638257893) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 15704563818) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315267629) (lf 14027448523) (lf 69826438324303)) (node (node (lf 117108525703317) (lf 2064529) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957927) (lf 14564384921) (lf 140203773386943)) (node (node (lf 6241361941) (lf 16913186902) (lf 6241361941) (lf 6241361941)) (lf 8523341883) (lf 12987084340327048937504) (lf 3424553)) (node (lf 1026915284316102788) (lf 127008023044291) (lf 16175145129) (lf 3473761))) (node (node (node (lf 1679517) (lf 12214919222) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 16174948559) (lf 131407411994799)) (node (node (lf 118208171532435) (lf 100066832859176) (lf 118208171532435) (lf 118208171532435)) (lf 466985) (lf 122060556427466) (lf 3326211)) (node (node (lf 6375858207) (lf 131956831289446) (lf 6375858207) (lf 6375858207)) (lf 860289795624386718) (lf 1603340847951945764) (lf 3506485)) (node (lf 100617059360931) (lf 14564335753) (lf 131407411962027) (lf 3391851))) (node (node (node (lf 1695919) (lf 16107233392) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 5704818709) (lf 111225898279995991999184944)) (node (node (lf 101715094446217) (lf 125356540198966) (lf 101715094446217) (lf 101715094446217)) (lf 1414164371814563866) (lf 139103053766813) (lf 3162383)) (node (lf 270365) (lf 581699) (lf 1612349146650951718) (lf 3440961)) (node (lf 92919941079177) (lf 129207314784459) (lf 132507057873125) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 1053955576194228418) (lf 130307900350669)) (node (node (lf 401425) (lf 17046683655) (lf 401425) (lf 401425)) (lf 91882494582086001678942224) (lf 121510599237781) (lf 132507192107241)) (node (node (lf 7969822186296669536392) (lf 16912924726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648923) (lf 1135028616360984732) (lf 3195157)) (node (lf 2617548835) (lf 15235342531) (lf 1071984270166999206) (lf 3178821))) (node (node (node (lf 1351813) (lf 14227767301) (lf 1351813) (lf 1351813)) (lf 129204361715875) (lf 15906480325) (lf 1957999)) (node (node (lf 12013756563) (lf 15301640209) (lf 12013756563) (lf 12013756563)) (lf 169328817668132) (lf 122060220711062) (lf 16980476092)) (node (node (lf 120407194820755) (lf 128657088397396) (lf 120407194820755) (lf 120407194820755)) (lf 499757) (lf 140202699579599) (lf 3277083)) (node (lf 6778298403) (lf 1630279) (lf 16712016103) (lf 3391829))) (node (node (node (lf 368657) (lf 2064389) (lf 368657) (lf 368657)) (lf 11879686309) (lf 14966972619) (lf 132507192090855)) (node (node (lf 30238247673875) (lf 102264782405656) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552530086) (lf 16711884953) (lf 8658083953)) (node (node (lf 10805813397) (lf 131956025983066) (lf 10805813397) (lf 10805813397)) (lf 8523341855) (lf 15369789635) (lf 3260715)) (node (lf 56628003282983) (lf 13356277897) (lf 61030211084331) (lf 3391845))) (node (node (node (lf 647185) (lf 14362001415) (lf 647185) (lf 647185)) (lf 7449600047) (lf 696387) (lf 9372026984762366017742)) (node (node (lf 7896026205551422750854) (lf 125355600674856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 1810525) (lf 3547567)) (node (node (lf 14966595743) (lf 16644915306) (lf 14966595743) (lf 14966595743)) (lf 4228358193) (lf 130307766132933) (lf 3473719)) (node (lf 8486285992611741450374) (lf 1044953874766020744) (lf 1062978719843958954) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 7315497035) (lf 139104396091621)) (node (node (lf 1450129) (lf 11274616849) (lf 1450129) (lf 1450129)) (lf 132503030833321) (lf 118761551593620) (lf 1085498367919390896)) (node (node (lf 32437673631771) (lf 119859250413626) (lf 32437673631771) (lf 32437673631771)) (lf 105015911211163) (lf 8523604059) (lf 3211543)) (node (lf 11208532131) (lf 55530505150531) (lf 1908841) (lf 3227975))) (node (node (node (lf 319495) (lf 14630469637) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 5436465227) (lf 69826572574823)) (node (node (lf 5704425491) (lf 15704342545) (lf 5704425491) (lf 5704425491)) (lf 1499191) (lf 5973401625) (lf 2089087)) (node (node (lf 981871590655615122) (lf 139652204838996) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916332482716) (lf 1144036915261587614) (lf 3178789)) (node (lf 88255274378863047984037892) (lf 13893165251) (lf 16175145189) (lf 3227993))) (node (node (node (lf 1286289) (lf 1187847) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 16040845519) (lf 140203907735783)) (node (node (lf 47832447049751) (lf 125354526933016) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 6376087579) (lf 3162371)) (node (node (lf 14832607389) (lf 126459138850916) (lf 14832607389) (lf 14832607389)) (lf 105015911309487) (lf 15504007331) (lf 3211569)) (node (lf 88858040197222780681601030) (lf 15637995657) (lf 1630363545428901930) (lf 3359079))) (node (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 712723) (lf 9372026984762097385646)) (node (node (lf 48929945329673) (lf 16644374568) (lf 48929945329673) (lf 48929945329673)) (lf 136351858475176) (lf 6241820749) (lf 3227913)) (node (node (lf 12819095703) (lf 16913399920) (lf 12819095703) (lf 12819095703)) (lf 11806492702015303909408) (lf 1044961022799544484) (lf 3391803)) (node (lf 26940786663461) (lf 50033081294923) (lf 62129722712141) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 10200743941) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 14027432139) (lf 139104396091565)) (node (node (lf 1812127763) (lf 12482723857) (lf 1812127763) (lf 1812127763)) (lf 1080961228892078224) (lf 12617996333166656798742) (lf 1851570)) (node (node (lf 50031738707987) (lf 131953878499386) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 8523603999) (lf 3408153)) (node (lf 11476983971) (lf 13758931139) (lf 62129454227497) (lf 3244363))) (node (node (node (lf 1368199) (lf 15435874309) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 5302214727) (lf 69826572574767)) (node (node (lf 83418980732527781374738436) (lf 2031633) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437260579666835849238) (lf 136903762043093) (lf 1720445434923302974)) (node (node (lf 1946378261) (lf 128657222615126) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 12987084340327049003088) (lf 3309863)) (node (lf 774711505958748292) (lf 15503843527) (lf 15638241449) (lf 3375457))) (node (node (node (lf 1417349) (lf 11274616839) (lf 1417349) (lf 1417349)) (lf 3288719403) (lf 7583965261) (lf 140203907735727)) (node (node (lf 118207768879251) (lf 16644243480) (lf 118207768879251) (lf 118207768879251)) (lf 3825655833) (lf 122610379350171) (lf 3227907)) (node (node (lf 6375596059) (lf 16913301604) (lf 6375596059) (lf 6375596059)) (lf 140200551866527) (lf 1876069) (lf 3391797)) (node (lf 100617059377319) (lf 14564237449) (lf 130307900334283) (lf 3506535))) (node (node (node (lf 1695879) (lf 15704342535) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 5973385285) (lf 62129722499121)) (node (node (lf 84628054252200188107194376) (lf 116560447045686) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 33539064422427) (lf 139103053766869) (lf 3260685)) (node (node (lf 270367) (lf 17047715966) (lf 270367) (lf 270367)) (lf 4765294659) (lf 1612349146718330950) (lf 3350935)) (node (lf 89464347826474012186542088) (lf 12175256455500821782594) (lf 62129722662989) (lf 3539313)))) (node (node (node (node (lf 303109) (lf 12214255621) (lf 303109) (lf 303109)) (lf 102815948431523) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 10403094675) (lf 14362001425) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 122060287959238) (lf 136904768684216)) (node (node (lf 102814874558611) (lf 117661971955796) (lf 102814874558611) (lf 102814874558611)) (lf 499771) (lf 140202699612375) (lf 3522841)) (node (lf 15235113123) (lf 14295867589) (lf 128108608659625) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 16107044869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315365933) (lf 14027448519) (lf 69826438324271)) (node (node (lf 702645114753925252) (lf 17046683665) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015777091735) (lf 136903762043033) (lf 17114710238)) (node (node (lf 85837127663781805736280084) (lf 139652339056726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228309039) (lf 12987084340326780502048) (lf 3457321)) (node (lf 1368103) (lf 127008023109831) (lf 16712016041) (lf 3490145))) (node (node (node (lf 1679533) (lf 12482723847) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 16174948557) (lf 140203773485263)) (node (node (lf 118209782145171) (lf 102265856147496) (lf 118209782145171) (lf 118209782145171)) (lf 466969) (lf 122060556427418) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 16644882534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1144019321196298414) (lf 13134568226422339960868) (lf 3522869)) (node (lf 127005338427555) (lf 1044953874766020804) (lf 129207851638955) (lf 3441003))) (node (node (node (lf 927837191354318982) (lf 2031623) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 48933972254741) (lf 111225344864161882050265136)) (node (node (lf 119307280490633) (lf 126456051843126) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559987) (lf 139103053717709) (lf 3211535)) (node (lf 270361) (lf 13356277955) (lf 128108608643271) (lf 3473729)) (node (lf 128105521160359) (lf 120410416439491) (lf 139104396091627) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a57dc5a70d312be62a585e095ef036c0844af580a6013c28347ad8f5a1f043b44af38b661a6a578c013002a15524e5c851102a15344e54aef83560a92575c06f00a21b0435f86a70d4a2bac180822d033a2bb60cf869695d701c402985e50bc613541c4840495d30a1433e4ae789ce1a92572c5b911692b8e0ca869695c3189c2bb4adf811e022c1738a9c95bb18ac3594adb88c62272540c6cb15012b6627b84dc8e3717b431586c70e3615723c9c8050ea91bc602683f70f261bc256bc1e10b192b5620384e495a7203c1b786e78dce1e0a568c40709c52b3e31c8576959b05fc0794acb811e022c173820a959318e42bc4ac788da1b3a562c33905652b0e2f586aa958317cc1c9855a957f1d8455ec8050e29278e2d089e295771a9445e4ab3914205e62318ab2816305e405880f29573001439a86d38ffe1b4a55bc17f06e92ad60be86f38de601aa559c4c11139103e2e785cd081e0fda558c17706820dca557c0b105512ab645c8aab898212ec368c6d111392aa618f836e93c7024404789e2954f1bc40264aa589761b4623188a08d9f1b443674aa381660aa23c9c7fd0f250cce1c0841907490cc6199805b06612a8635486a70a02292a54fc0a501c52a760ed82089537194c54cc1df0b0d2a5e4e28404950b0efc5424a95802e0ef42c285890ca60792549c42507492a463298690951f150c2b749a38a1e252232ac4fd1345117632a845d0d212a361db8584951712e42514a89876a128a542c6510b0929a61a48a62902f093403046e186861ad2076c8430dc203b440b873f898e1cfa519c4c70d3d1d5e25f869e8dc3210c0768817150a20ac53e801f003a0ba4175881f10360aac3ab86e10e7628cc34c84c514d12a1e32486be950b03b440b84bf0d3a03b440b84bf003e007417482eb103e206c15587570dc21cec34c8a33803e006c2c78a32950716cc34f4a818a2229fe1a186b68f5320143d44a7d898e1a72519ca3303ed29664ec87c481db03b44214a558a8a1a5a21ac43308691e9e25a84a08e0b150c2c346df80d61b7c38240ed94b203b238dca730d6503b6076871b02fe008400e801b01ee1c5c37087a714aa0c7442386a909ce120c41384f708d620ba520c12b09c91c6e415871b145f12ec39fc2d10d391c6e41584bb018a03b4415801d00361cfc372871b02fe03da39fc6990e7e29845178a41103d29ee32086b281db210c07684a901d21a7434c8a6114f316fc1764a7782560c6a3a0c6e70e8129d63fd873c94e727f43e24a7185ce16fc34f4a6f89521a62536c3a30ad5292e30a8a4a94d718bc2bb4a6988c6209a533c1db0b0d299614c83530629298e28886b694c3008400f801b0d3a1a64173858f0b7216cc40d883f10660a140fd85610f8e1cea52fc52714bb198c35f4a5b8772161252cc2d105c2282c40d4a578d661ede4fe87b694ab007c00e801b01ee0a94529ca4d0e2d294613a807e949f29343bd4435886a1aca517c01f0036163c2df8a2e949b20043ab4a41897629023e3c8010f8d292e30b80608e73263c39c471d8f821c72524c5b90d31291e31c857c948b0e7c2454a438ec220143bc4a418d32277c52047218ffa1c82520c8370b7e072440d4a3f82e60d9251ec6b708761ad251dc31d0d5128e61a182b0946f0c7415246ff80d6046c37f87238ffe1c8a51ac01f003a0aaa519c58f003e006c0e481fb106e0a142d0883e9463100c2714a2f83ee206a516c6e50e7d28ae28e840109c928a625b89e8944f186c0304a258762128a511c64f0d8128862a1859b0b09287e4fe8754943b12dc34f4a1b896e1a6250cc3b90945285e4c78754940716fc5014a158b7e1a62509c5090941284629084a6941f0b9c5054a0d880613924c6c3b31319282e2df869a8ebf1b9c3af4a098a3e1b0a503c4b70d3928161d384a2940712ec34f4a018ac227fe4d6875a93fb201440149fb8a3e129a4fcc29d053600623b6c6e90ed927de1dc89e493eb166c34c49f38c0a1a9a4f8c4c10d3127be25d869893db0ee42c4478f8ff21e3a4f5c4c113d316cc34c49e7874e15da4f2c4b50945278e327869093c3168434c49df877212ec25149dd8e4e1d1e3f3874693b70b540e482ab0af61d544ecc8050f9d271620d89c493af12dc25040eb9006202437486e30eaa1de43b282a906de03ac15946138ade15b4213861300c1273622689cc93ab1994226807e93a708ac2f449d18bda17324e7c1d50b5216223edc8050fb5273613c807e9397153c00c49c983ea1f3c4e3c8050e71271620e86a493870c1c26f49c184360c5a4dfc54f0d2d26f62a486969377195435f49b9856215e44dbc7670fab1fcc3ea49b5839607344c3c987000926ce22486be936302ac15549af8256137a4d6c6e50f9526ae06582b29353072415849a78bb21a5a4d2c54b0d2d264600281ad1321268e27d806093430cb4305499f853e0a8400c499d8bc617a4128841d00c1266e30586a68de71bfc36ac04d0daa1bca4ccc6290af11b3e3678004932f154420185e6932b15442a98018932700144c8c04d0d9e1ff4378498f900a1d82305c60d0c1601824c6c69512f9262e1a486b493130ee424f43af875e0ffc1c5498780d61b4c3ff86fe930b1bfc035498387060e042f0498185ca04224bfc0db094525f60ed858892f725544af859112d925e649584ab1275) (q (ReplayFast.packedGroup 6 0x2e961148312946716fc5194ba38332065c1894ba1966219f25cfc041098e04225cec0cb11912e6e31386c49733072c2bc4b978c721aca5cac22b06252e4e28486b29723147c3624b2f841a0c6a3e7cb2f0f9d2e3e1d0856a933b0c6c18981431339187e03586fd0dd5187630e805f0c3d1e2e3fe878a971b18bc2bc4b8b83b60b1a5c4c59715d12e1e1a482fa970b07841674b8380ba016c3104b8189ee1aa45bfc4df09ba09440a189c500c12cce1db858886c305bc0b989d686bf0d8403c835e93172ccc4c54b7d8a0213fc0304b7b80ba017c1974b7985d21a725bbc2d916eb0ce41584b73836215b2528c03714a12dc632b83550d812dbe0128029091d2db62d6857296d70d6c3614b6984920cba5b3ca5305512d9625b848c96c70d6c29486c296b706ac5ad8b1096c3220403f4b5f82de129a5aec015002e1d8237ec7fd0df92d6e4ff82a696b30e042034b57898225225aac57714b2156a5a9c0250296292a5a3c0250052124255ec353059d272e34d82e31611269e19e82f8933f16e43c946e5850a1a12077c5910ab501b6077806d0dca22f24cac4c1168d1f2614c86968e371fec3e446e589ee2b6a036c8a1117212ec45c80ef11421b94037806d102a2144250849f132a1b0c34e82bf06ba1c6c34b830d16aa267a38dc06f1172265407788a10dca1b0c250869d057e01b403886bf06ba127c34c85810d2a16e438d866b0bb613924cac0ef11421b9445c849f074e128406288bd09ee227440a885111822d4c58080df111a12c44d38697132a22c44e588ad0d3a1a6431c82d10b1e15dc05987cf02fe2af407947198ff61c624d3c9a716aa27e25a9cb5311812d561c284e496a7225437288a11172128424f83430d3a1a6458b82d1112a22b42c783a7018a16e445a82b3136e29aa5a8c59316392d2625a89888ed71e143b54b3d802a028c56a4b0d8bbe0c6a4fcc81510a227e24d3c06d009e0a6414e812c900b196435f48038c5222c2077c0ef11711f4e32786be8f270244045885100e20f9c1f4839907811d8615186968e7b024404786270c721a3c2ff88b081df22f45a488a9167a1b94028804f01de2304361869d0d321afc168858f0e7a193c2dd8687115a2244353831d065e0d4c0d5889503920a9c3c987608e7b22d436686bf0d861a7434c85a7115a22d4313833700a2013c40185eb0d4e0c74197873d06a61df444a87fb0fa62c32401c8b50d32163c45485bf1122200c3fd87ef15d1200e2df88910b1e1f24588478396961dfa077c8bd16922cf427380ef149222d2077c6c7114a143c45489a7063a03bc44a834314fe200c40287790d3a1cf6168836f06da05fc142888d05d62242077c69d0d320b4417482e70b1e2234448817f050a06ac1ba877d0f061fec3c2873d0eb21f0c0fd82a501de14ea4d3c673114a143c454805100a61a9c2f5862116a20cdc1a1833d112a226414c89a706252d46363809101162bec45685910c5e2d4435b83a710161fcc3f8867d050a22442df83e696a316445358aff0d6d2d3e2d3869e968f16cc5a34b4d8c5e22d25a4c8b90b662d225a5c7f30fe12d2659e8698968f0e8c048808b07d12d163078091011e16b43494b43867a1ad25a0c31d0d4d1c06380806a967f16642b54b3d809e014c28184c111712cee30786a696731edc29d4b3796060aca3dfc7c10f7d2cd600a812b15a928162f6855c8e3704ac38d86968623100c4cb831109c91c6e038806f10a220544e589950cd51b9645e86e50e3601c403684f70a551b963728a0511792cce33d8b3190062cbe40287ea964b19bc2f04b01811a022c06d82e90211281638d807100da13dc29646e5964a013c029851f0a0a1c6c37288b8938f18a42bb46e5896e1a6458484b70d322c5c3728b008f97031450246e5915a1a642c7869d05a222d437281ab0f961b0414289c7112a0d4c44c8aeb863e0a9a3e5c8ad116a01c403786bd0cd607b416882850f9622341748895138f07240fa89c70ec11f2e16880e905da0a9c18e831f0d4e22642ea829906251b962c786e48dd30cdc36046e58eb61b943e587550dd21f3c048808b03562c442b085eb0bda0e3445883e115d62b861d38ae0964702ac5914b2d866e2cac33e47618ec21f3c1588579066e2cae31386c0965329d43dd4b2781b62a2a592c71b117212dc5244b23871a123a590caf10d2d2c460d5855c8e37014c02786d10e36147c281471b8da21c6c58888b4963b06ac2b04b1b8122023c2d08690962322e457ac5b913dd1c6e029804f0a0613543688af51622225445c88c10d8e19cc2848091011601c40378053102a12ec58b88ad0cde18bc38d88b1163622a42c88b1d074a0f841d385770dc71f4c3718b1f90121aca58ec06f00a2005c2a885e90d2e0a64116471b8c5e1b1c359880310121ba437187eb0fa62c742c785b30b7e15e445488910bda1c6c0f7867c963b024404583e70d3e0e9c17385770b2a224258dc06f00a218142a285e70d2e0a6414d822c962323042848b10963317ac2ad47a593b21e92588c8b9162222b458bc09101162c561dc85a709760f9a588c6c716212c4e258817f0a752c4631786b310121b8c3e988b9161a27ba587c0b305552c362c785bf11222c2e0e48578961316fc4484b078d920d0c53f8b0585622c0e40487658ff61d92580c5b311512bfe4048afd8ff6) (ReplayFast.packedGroup 6 0x28a45ff8973189a2f5c404880f0eb22bf437388ef067a0c7c62a82dd06da07c41534c55863e0cf442288b911de2a5c16e896706da0a9c0f78ac8989b31344af8543169227dc52d844f02e214b2629c56f0ad6093c0db4c5191de30cc4b64c4f850a0db2626c59d12bd312e06d82c8945328a45ff4c49863e311e1428854952f181454b8b7d0d4931160e48ac89837306c4844c4388e611c408a8986952f186c2a286a7049a090c2b885e30bce0e742248a9697ff2ffc6094c41925a30fe231893c987b25b43158966987724fc231892e981f053c2814bff97fe27ac6074c3994c62efc61bc6e7101d30d65e6834905aa07245824c33850a0b741b64c319012201c40787590e061b9c617c2a905f62efc1b78135012a054c08d80b70e121c92605c34905652ffe5fb8c1317fe239c4ac895517ae202440787590eca1b9c19e82dd063e2efc153836d119e07bc26282b110e21a725ffcbf7181611ac5ff46d9816e1b643854c2d898a2de2615c117132530a638486f4984f130457d4c258112021429f4c2389821a72610c4651215307e1748a7c914b2294008800d001e1dba60ec92b08ca252260dc31f18330a144244c1792463056231893298273044490846b123d304623184651261303e4a48c0d88d624ea605c93f17f6238a604c90b08ca243a603c2e90d353016388870098030b446004c038bd61a92600c5a70d352ffe4a68bfb11c92b9e2f58ae697fb24645fdc33d10d2287c35b4bf98e462612434c31f10d12fde5fb850f0a2224c25fbc93f0a1625325fac21d0bc92fce293852900212fc6220844b07cd2fbe5ee838709452676115899c97db115c22a86f2956f2adc4614beb87a20f543464be98196125a5f3c27304ee06825f2c1df0b192f8e11586010bc52f8630085e090b301f422385e910b208b25efc07300ee14aa5eec039006a128a5edc17f0a792f6622583c0979f2f3c5ebc33d0d6d2f565e6890315ba24025e9c6290b952f460b6812c979f29fc47a4bcd86921ada5e5c0790a5d2f2603b80730a5d2f1e2a88696978b0e641f04bc382e2039a5cfc54d0b092d6e2cb8954952b2a5446e82db11852a5617182d9118929ae00b819d080a17a2444c48f029a122a442c0df0591220649d84af11ad21f602e812c90f300e401b858c90a3064442848758b2223a2438c8fd05d2233a436c4c1169d21a616e81ab054d219619c82d906d92186201838a90bb130454148598bc209142f4485582fe0b8c1ba4851848206da424c33905b20724418c2b114860db23dec53d0f7a1a12408c59316b520062a68a948fff16445354019908200623fec82d0ff91fe641487f88fcf20843f347c190921f023dac8450f691ec642687b08f5f20f43d7479b90321e6a3cac8390f291e1641a87848eef20743bb4775904a1dd23b7c8310edd01fe40a807e8ea320543a84033804600ca021c0230085006e041801a807f020c01f401b8056006a01fc02b007d01fe408807e8023004403f400f801e01fa006c00d00fd006643e80188ffb21a400c47f990ca00623f3c85d00311f0644280188f6b220400c47b1911200623d7c87900311e6e42a80188f2b21d400c478590e200623bbc85900311dd643080188edf21b400c475190a2006203ac075003101ce0398018807300e400c4037806e0062019c033003101de03b8018806b00d400c404d8eee0132002c77700091d2e3bb874a8db71ed436d470d8f6a1c32035c7e700d51b763f386dc8db31f9c36c47438fce1d4236bc7f90dad1cce3fc87ae8e631fe439847118ff21c42384c7f90e111bbe3fc86ee8e5b1ffc3ca472b8ffe1d0a383c7ff0e0d1ca63fe8732882b200420a471f90021ec2381c8010edd06363c2818c82bf1e140af46fb8f0a1dd237bc7850e3d04fe3e0813e882b1e6c20a418d8e5a06320afc72b02bd04fe394813e80d71c0c035404d8df6013237ac6f500991b7637b804c800b1b7400246db8db6001236cc6d900091b5e36b800493a7154c4e940eb85ae03aa54ac011152926d601789b49643029c590499f8982267a058c2df016128ce1758a32971b16445c64b8585362e12588c2eb173d2a6e2c98b1093ab153c54d49cf80722752068c02d01a10a1e0438286816f007405b41af803e06ba069c02d01a5074601781d0839f00bc0e743ad80620eb21cac021072900f62a789ce8037006c01e44598112116201fc01b007d2c0625f8b0095bf16a456f4a9380522a4a54fc035153d0f0601c83c088c3024423040bf804a02fa060c02501810a460478290852b023c14a4297811e0a5a0c1c08d0305010e0198042939b00e44e640e3806a038a072c03501c907a601b81e883cb00dc0f240e7806a039a061c02501850a4e0478292837b009c0de4181811a06020f5c03703d5079e01b81e6874b00a41d241bb804e06ea0dcc027037106de01381b696b310645ac433380520cca5e0c29917152efe0bf82df06dd2ef60a785071777017c19a4bb9880213725dbcb310d692ed620085e097671a2c2218692976310042a5865b0bc11fce20084508fc31fcc3f047fb8082042a3acc7fb0eb11f7640087dc975f05b418a46018c02180c0304bad84460c4a37ec6fd00d52eae28484530a7d099e133826505611fc628b86b68df301343da86f88f7b1fc43f987bc97531bb4369c6d300092e9e12d82590561))) (q (q (ReplayFast.packedGroup 6 0x13f45258aea83530bd435386a516f613f419786a704921a9427e806d063a1ac428885090356189c17a81a9149a1dec5df836d06960a143a18c7283531a9c12486a509fa01b418e81a9034a06ac31384c905ea318c15480af01660d2c3a18c73050a18ac31b836d0ef61c0c17d82f913bb046c4ee821898e7015c46a8c7312711d0e2d6868a8697015c4998c73119d07be0f7834b0e852d1e41a86050c1e20f4315884095d7182c3a3c9530c5625420f7c4c918f214540f741f183e22d0c404827f8eb22baa0f8cb4300d231ec28a851703df0cf4404875918c606ac26481ef101e1b9c18f836f06da02141428b4710de183c43d41ef90121d6463188070e0606a40d281ab09920bd435386a5063a01b427e82a905f60be419780af0236015c39387230e8e203c373880915fa068c1b7836d010a0a1413f81ef03e2261410c8ac910de21cc43d85430b36184a63dc6b3101e1b9c63d834b0e610c8e1918c7d83520a9a63dc4c900d21acc63cc809100e1c0c40786e707d928be2638afa87db1d646318a350eca0cf418f8bfb177e0db415382a905f60a140f781a5015e046c158872508ce1b5c42d885310de21ec17485ad0d3501a61f6851111c628bc448881d07da142428888e316fe195427e84fb05ea01a431386b1063e31cc4618c7781662efc52782a898e712fc250849f01b2035c09684e5088a0e142038bdd0c16269e2a982210bc501a6448881d07da14245bf86550462145c42b881b111e132419e80690d690fb619e831f0d6e203c3738bbf11860fb416889a687db203c37388070e0620243ac831f067a215c40d888f09920a9c39883ed00d1269e34e84bf08c6238a3a1c80f0dce1cc618f817706dd0fb61918235134d01a6404875918c6203c37388070e060cf418f8b4706da0bec17c82a7055201a404a818902361c9439387310dae1d0c36e81af07220a1c27783ed0bee115c20a4c63864a2fe605a82a8968f203c37388070e0620243ac833d063e0bec17c82a906da025408d825717f11c263868709168e25ca618c011001a00da617c5450c1215c25a3c975168e24aa5c0c5f708ae19ea5a3c8ef05ba13dc3528b47185e2f5c28488b91701157e0d5855e985f132461747098e1a1324384892d11e225dc16e8c310a12144449e84b71436275c0628c2f18c6255c2d6859b12de25843178b4298c71a7416e833d10d20c7c3aa8a4d131e1dec1598bbf120e0ba446c4c31986223c2617c80f0dce201c38188090eb20cf418f8c2e8e130bd438488c117a224ba384c4c918e6227441488e11136218c63b85090a2e1454288891f16fe195463d8c631246186c19e831f0e1231e435a877d0ef61d6438182a905f60be404a81370dff098437f4709863e2024403880f0eb21c0c37382a905f60db45df836f012a04d413f80b70e121c0263dc2d105c21a7425f88c898c722744148c770a12144448f8b7f09fa318c3be87ef18f217ac3058a4b124e24a43158b8898f31a9c18e833d06da0a1457a892896ff1aa45bf86a498ef1324618c33d063e0b7461886b698e70bd46398bd098eb111c5ac4c7389ee1aa4352825105ea013c1974bd189ee1aa43528251168e2e04638814b00c22714271809f17a131c627b84c1091931be323858493471bec407470d93461c34636c94d08ca24ba60dc4bf0d321a742cd85ad05d2258c60d897097ff258c14285a112e11c364d18bff0e1a3122635c4f109de1b52633c2ab18c311f42b0470d8e1a2f5c28789211292319c63046f78dee1f62633c50f0a12319c46684bf0d3a128416882e9018a23ec19e82b318d3285c4344c6783560b8405982ab0eb61f5425d8afb15ea127c4a18947074e1ffa386cc1d0e1a143c6308c659012318e3ac88688e1b1c345fd8c619282317e25d89e898bb166c547487188ce11a4367470d97f621c440786e7100e1c0c4048759067a0c7c16e8bbf05f60a9c15482f906da044c08b81a5035209fc10c87490e1a119405b4871901e1b9c4048afd0eca1d6419e831f05ba2efc1b682a703e20a140f78ac9056221c425f8465119121c634c869d10e2166c2d6895c98b712ec34e4c4991ca11944704c358a1203144eb4ab788e61b5a4d1cc5b13462ffc55b8c49128225542878c3498932fec284850f129212dc34e89d705a2031419e8869063e1d54526898f0ef60acc5df88fb05d2233255bcab718b6268c23a8bff11ce2394287833d063e1adc4048807101e1d643b287030dce0bec17c8bbf0226045c46184b911de230c18f869d05a20ba41b682a70552237411c8ba7034e02dc10c87470e152ade62d89a317fe312447388e5156e163c50d88ee956f143c47784b70d3a2adc57d88e8956f0b4425b8857103618e4359847308e22024403880f0eca2bf459186e7159215dc0d383a70da6128c39a80c518160b4446e81cf05d2096418f8ab69893316c4d18bff189214242878941129206ac25b8a1b093e1a742c783a705a22c8c3e88acf1692250a624cbfb189122ae45588730de531264aa8c35896e2f5c34c869d101e1b9c2dc85a712a6253c61a8c4910e1316e4d18bff11e625644ba84b70d3a21a418f8a4d0ef6315c62cc28515ea25c262bc85510ca236c174890896471f1c526856116460aaa626c4b91453036c25049a3989a28a44d18a2912e931365148c4d12e931562298692989b) (ReplayFast.packedGroup 6 0xd3406482b29a8300a40128d3f89ee124269ec83513ea20e250bc2b3142e0aa269dc37907ed34de0058009000e11942318d369a33002c00480071a321ed2398c33b0e6104e61b9813906d934e6182822c9a6f1ff428f876e9a6b08a42f14d338c8e0b82698c17302da0c5a687cd0d1a1e06024efc0c513bd34be2c285890ca60792696c055004a008c085810701b2060268dc0570046009c103820b04d20a4a68ccd191a3627ba695c4bf1a530bac34e4d1b8b1e001c004800b0f82346425d85b30b7e169c2dc869d106a1ddc3ca801905a206ac69487cd153617ac353831d1a360a9c410875b039228b414281f49a530b4468c8d1310521d043af82ab016620641748821050a349e0e481f4983700940118c1a90cb0a144324d258356165c1428cf70efa0db268dc05700aa346a653c029004601641f28ca707d134664168d211a31348e32c86c085830b042c64d2189822dba68fc6c700d1347622384e29a370a641974d1988c620a268bc4c70205345605980f29a2712dc5b74d1189761ff2687c1650d8534360b381809a1706b42ae46078c12181c0304d098b720fa2683c3a90756261a40bc6a70d4a15b40a788169a0b0cac1968b7d00c2109c3524d0397a213dc35486a506560cb421380609a030c54121831a99ff097c0c5821699cf339c2ad4cfd8d2e028414f803899f7165c315855b19f32e243e387ec99ef1c6c2ae4b3196622e2267ac353062533ce20683949323069c4c84c6f8a9631ba678c5270cc61b12677c16901c505760ae898499db076c173820699d702b41544ce9801e004401a4ce7871a122a672c9ff190108660c48235043104fe089813e95470b7c5514ce388c62382670c251065d28162cb81ab1409337e03686a499bb1acc56e862f12b5328e65188ee99b729cc56e4cd98112021c3414a278c32289a66bc6ff0356229a66ac5450c0a009c01485709947328c4b94cd38dd6006a668c04d0f452de61928b788abf0e4c2fb855e9913150c6444ca3867a328c526877b18a1328e19e8ca30d6a33444074ca392da189c315862f12ce257c4348ca312a933463738c50999f0c7c6274c51863e3142666c2e302fe0dca0e1c1c30af1328e2a586050b3a328c2f14c83867a320a665c4c11965332637387c2998f0e8c2484cc5821a1392661c17d027a14ea660c4b5091532fe04980d09363068c4d84cbd8972123265dc4f7091932e62638a82996f10642714cb58b6615b2659c3a3091d32c60448bec97ff0b7c5ff4caf820e04240a38180995b169c52d4cab8f1a0eb25a7c4c7169d262625d898899530cf4619c31f1865329e21f8460994b13044c94c8f991e1372651c8510ad9328622b8536993f0a7434b4c9d8b32150c307856c99370cf464cc31f177d325e225852c992b0a6c649c5530d2d32460b680a8991f05b427144118a7e104429d4c8d83c61632645c141013e02fa644c59d14b5321e30286aa955f0c945574c85895225e451488d6990705fc1b7415582aa025c08d4c818b26158263fc00f0eed31ee00787b4985330a405b4c798c72257a62bc3a30ae5306e06d810693270e8c2454323854e0c8c0d2899296f302d41564743897e28a2386c5150e851c160df85b30e091c2635486a70c3619521a5c5430ad90b862d18a5a80d31c34384806911e225dc1a588d905c20cf45ff473f88ce11a436943ed8a8a15b21a5c34b0e7e25ca1a5c8f1099225cc19e831f16f221a44ab834b127a14445318809100e203c38186e70e620fb21a5c4bf06961a6448385ad0b3625bc60c896096f31d5452689fd14c61adc49e8509097e128450980db120d284e3b1880705661adc0628a12826b1cec0fa40698e121c3403488f305ba2de409a88db17ff0c7c63b413596f223cc4ba8887109613245ff893f183e242409a81c110d225620e0c4c713d104d618f8755149a263c3b6877b05660ac417d873106de03340e081350352046a5ffc31f183612fc1a5869912b21a7448488690eaa29344c7877b0562315c0e48bfe98e70ce44844b7991e625d45bc8c5988c624fa5bcc31f067224241a588db01660aa4526877b18b221521a5c4bf16f101a6034834b11dd2d1e06d8a1886970b741a54a19897a286251ac1e1077e30c237fc083010e07ea132c25d04ca07d21a5c4c900d228d428b85150a220cf41a586b50dfe14245a346ff863e31dc43f88b70dfe1d544c7876d0566301404b82fa8dff318c15480af10fe22dc60286ff0ec530161598267180a03425a3c33d063e31dc46b8b4712091bfe38182fb0dfe0be25a3c93b1603036c575c4bd094128d6264834b17ad1d0e21a8536869720243ac8c63146a203c37388070e060cf418f873105f60be415382a9031202bc08d887f03531c9423386d680d301a416e81a884ff22544468b01114107c657a8840835301a40f881a905ea1d0c57585090a221ac45a3827f0ee21df41a586a9063a0bec08684de86970d2c2f5862705ea13ec27e831f177e0db4408828518f22104639865498f3292c4168819107212fc4f04b4785ea1d0c31386a70d4a0c745bd84fd054e0cbc52682490ef62d1c3138c73977e0db41428c72968f16e43454aeb80d206a413f880917ad07be25d8afa835307bc0d582f517ae14243a18517069606a23a1c04f00a201b419786a886972d1c1a5861b0caa2dfa1a5cb4716fe)) (q (ReplayFast.packedGroup 6 0x2f6441083530882148c19783e10d52130428140f1800e002c00487b50012001c00587fd03e21b3403fc07f01e2211416f881919da12b441440f18016002400387b500fe12a401280f114e22072256c0250016002400384b1095620643fe82e9183503c603f84a90d3a1fac41a81ab141201fc012800b0012001c174879b095a02cc3fe8bab0f2a34f42c9873b0ef62dbc54d85eb17862bd400c828503f603c41ba4bc380160024003831d1a6d2dbe5e187cc941301fc0058009000e1fe42548b6e80ff00940058009000e308c03f8d51103120e62a5865d1a6901fe003800b0012282403f88390f6a001c00580090ff2335426085a7194d335626089e097871d7c1554a0980fe20e45048c2301d207b4179800b0012001c23187fd1757169c0148023077212ec1f24a09984600940058009000e282440e407f984600940058009000e01fc504c2e70f6920b606282ce80ff01fc41684630016002400387f91a423552412c1150676057a03fca09109a00940058009000e1ddc6118cd50052008c03f862f108221141748d130f3620a40bf80b31a7a1c5c3dc8bc3097612845d58d0880ff209468b8d490a3a01fc0058009000e308c66a80251a82354617487b49a9320940128c231a9201fc15f83b5094d35266118cd51a822c040124d418012001c00580250fd620d43bb85931a321e6c1798d13105202cc69e87170fa22f0c33b85789a7b1fac41a8b9b835629341554a099a2e209401283531411209668b800b0012001c3bb882519aa1fac41a859310d22934422800b000e002418f84bb004a308c174879b0ef61d6c3ea8b9b190621325cdc0250a3e127c25083a7057e2e6c2bb4d378d4e1f02696c3370d85346e18f88109a2f001c00580090ede211468984651051345607082ce9847002c004800718461ed2688c27d06d92086410802480ff00941a8834f00fd2f0e012800b0012001c06280db17861e6a611cc2310521a740058009000e118c6884d0f8b4e0f8a611cc231aa9146628c86b699db30b40124c1b804a12fc60d4cd58012001c0058cd505ba1dda66ac84505a2282a013c0250046009c2d48cec999f137422785e098c3197c29186c498bb09ac14947eb8016002400387eb0f6920861ac835b00fd1fae3f5800b0012001c410883d8d9a0062410c02900160024003802716da183c3e047eb8052009c4228d4d0fd621043078b6c8fd72114410869b004e00a441085730bd6353466a883d0016001c004884518ba1e54314802505ce1ddc2ca82850cfa0024003800b108a0b7462e8c61066e353466a883d0f2a18a401287eb0fee27f43738ccf0eea0d4c35a884c9a1b09d40f34c5d8052009c62e4c618ce6353466a883d108a0094014800b0012001c01387950c5220842b985eb18c234341738d1a9a1b06fc005800700121e54314877703ce0a142ca82770cfa1fbc57e8ac90d822132630c009000e002c0128d19058e0b3c16882e905ce03143cd8777050a165433e87ef0e321a6425484c110522f0e0bf8d14904316cc4224677837e0b3a0b1c26302c515fe0c382a682c709641b641618cee0dd2012c821004a2134365834318c2058c2bf880f0dce05822bfc8210afe20b40128a811099058e2bf882d004a2134410876510122a02012c57f1a82206401280230016002400381630eea35546868bc31a1e0d5c68b4bc39aaa350440c84c51785343e6968007001600240b187751a32015c02a86c10d86343c0b68d489a5b001c6aa8d0d0afe350440c80250046345e0738d169a1f346402b80550012016403c852502da140c18d86a50baa08ba686c0551a1d05864108d4110320b4c02a802500460acc0628161020531f61938c7c95732ae40e849db864e0a9c11c836c82c305d40c0816502c2276a5e1c57f1a82206402a80250046001c687810301ce2f0c0b786c282c7002c00480070f82002c00480071a8220642bf8c6102c62114175877700ae015417a832f063e208419c82d30d4e1a642f585b900321b3414288491a4a34f2630cd411032131c422457f9a8220640058009000e35742bf49db90420b4c68c800b0012001c1b78aa9063a35422bfcd41103215fc06c8055004600940818d0d0941205625c848e8aff350440c800b0012001c2bf8d610ff115fe6a08d37000e00240058821102a21341a186cb00aa06046a0881905a600940118103018a0acc3b1876510121adc35a85090f6a1f1c6a088191a5a21344108d190016002400382eb0d2e127c3bb83a70afe1ebc52a854b106a1e540d5859318c2276a2bfc6390afe20e269bc819001600240038d5c902b350440c8007001600246ae8029004a123c4148d3710293596114831a9ac72bd43da48159a82206440a8845097e1afc36189cd093d358625c8b6e9abf10e42bb4d5d897e1ed22bfcd19108a1a642bf86969ab709e41b24d5984520d5418d4d57845e0c626aac00b0012001c3da4d5385a60d0406782b297f30ca45fc4aa985a60ce45544d51862a1dd20b1c0250046001c083810b02c6039a6a7c5a90d3d35060058009000e35043da4d49866a0c526a0c00b0012001c3e08007001600246a087fd097635226a0c00b0012001c23187f91a8211ac3b74d4d8016002400387c09a971a7434c85b505d935260748a798d3a29e434c46a18b721a826a3c1e50b19351631e86fc9a87) (ReplayFast.packedGroup 6 0x9fc31385631959192624a88b904fe192436586af15b61cf456f8b1b0da11cf6456899f169908fe39e88ac847b08f411f8374847708ec143427f9172192413f879311422b2c56f88910b2e22d40bc89e09597192413f858f0aae014456547938b1e155c02888b90f262b2e456859311220b9c5658bed03751e4e58b88b884ff09fc19e889919da1922368c5630d2d09fe3658c4f115a22e413f88a10a221ae4404871b15fa15dc1d388a10122022c231889d09821e4c1f085bf071a2c74448427f91721924157849504fe1b4440786e719ba33b62b187c899bb1b2c64d8898989f1924627889115be22e2627c8bd0d961b4445c880f0dce01b4354831d19ba0b7462788b496370a6403488988da31b2c35a4649912a19244488b1b19ce22b436888b899d317e45534ce785b2164c0e485790fb21dac51c46d199ba1b4445a4cdd955a2782368cb1b112a0d0c36586d10ef227f435c8511162e2282368c64911220a1458d88bd00da225416c83430d960db418e86ab0bd61b4258dc73d115a189c45c88bd163622d403688950c92224416c83430d961a9435485eb063a349239ec8bd0c5e1cf445a4bb78c561b465db8b888c9302440478649116a1b4431388b90b761a425f6c08f0116082c0c7820893631b2c2878a7e8da322e444a83430d961b4435a47ad8bfe1a92368c649116a16ec44a834310121d943ac806d011e022c1698b6f0da21eb40df889d114208144d88b648f5b023c04582d316de26ac0df888d05d60822368c7650eb2023c04582d316de06fc102820903460bac587888c8c9322e43d686d10c92223417584bf011919263d6889d112a0d0c365884f0102204c258817f05b6337428a85170c921df43dd836f06e608ec140898518d615041948bec8c93225416d87590e3212c40f6864899bb0b6c0bf84b106861b2c6738809101a203c3b287bf0dce2cc429f837308ae11546a18cdc99cf1b2c53f46d18f5a1b42100c5a903d608023d6c06d112a0d0c2b180910116013c26085bf07ce1a7c16983a705d622343d688a116ca02fc05086968f5b144425789ab0f5a2fa2085c66f0bc50236046808b009e042c084809d018133764278081102628d61408a34886710cc21d867a99ab0d0c4d54cd1880613724bec59f12f92cb6596836c994f0a141ba45638ac622e2618c3870781308e16781ff05912c2619b8bbe95df04ac18c4ae599a21162555c79f08b1158e55585629577131c26080c294b30e0c1d245d18256138a2b1c06d0d3217442b18aba8ba31a7416886990b1e01b445488bd0d521a9418e85eb0ba222742468ce701561f342df875f15de22422e8c8a90d32292445a806d117a1a942f585d11182014402986210a9622b42a88091011611d41d285bf07c222441d38a9b14b21ffa559caff0d69174634c8ae5117a01b4354869d0d4a014433980530d32158c31085d10d820cdc45485eb063a0b445598d2516112ace34386cd11691a1e45e88b900da1a9461186870d322bd45594c239172024404785b90d21306e35488bc97472e8c0f24bef8b760b9c34d4be38bda172a5f0c2cb1a1a0b225efc22b0bcd1fa636f87e88fcf0a7c15087e697bb12dc2454bd98852053c0304ab788e22ada5e4c32b0d4d2f0e35486a5065a1dda5d5c71b0ac12dfe44a800f001a00443f34b7592362dd44834b7d9a3a137a3cdc88d001e0044006879a96df0b4c1584b3182fa13c429d4aa1829602fa54bca4b05620acc0e480cb11a1212614286cd1091292e4d48934946b0a0c3794007800e340a513c0071a0928260038ce89343001c5134607800e181a4cdc0071335205e0038816933b001c67e4991800e2dfa384c0070e1121e60038a34909b001c6184845800e2a5a420c00717c520d6003899c80eb001c03a4829800e2f22410c00717c101ce0038072806b001c01a4077800e01da01bc007006d20760038bdc8073001c01c4819800e21e23f5c00717dd1f0e0038b7c8c03001c30047af800e2a823bbc0071495195600386548c27001c3094061800e0182305c0070c151a8e00389a08c93213c409851b816605fc00580f70e7e1bb401f445d829e051418b405780ae13043da4057800e192422e80570ea21a8c525860b0a361aa2351c45d091a052c354464988ba32943da451b84a218845c1839f095b122c24884c3017d11763da800700ae1d443518aa1003213dc01a803913ca2f7c366876f0ffa142c280899b0f5e2df430d87850bd601d403b84c10d322bec2df87950cd61ddc31486bf0f622cc466e405780ae1ed202cc4c30205015e02c801901e21b3402b87fc81e3001c0784057800e1a94280807309fe060403b805908c213dc3b784e7003200d401c80330a16015c26083e70b7e1ddc14281030f3605fc25782e30a761f0c3738b4106e907c620c840482bb090c69c40f1896e2f7202cc0590d4901fe0a1812c80b313dc6b1876f08d61ff202bc14d0a06122424383e080ab10cc0ae40278a360d1c35c402587260e444c84023838e09942bc400b834e0aaa004c0cb01e5001e003884d0d9601fa003c00b0012001c3da8023004a01fc02b80270b4e1b34420864f0d8220841ac829108b9008e0058009000e1ed403f800b0012001c011883d0fd6346400580090c9200a62aa86968047353401280f1092a015c02a80290046002c02c86bf0d82)))) (q (q (q (ReplayFast.packedGroup 6 0x13e0278bd89787013c5e14007809e001a513c04f144d28260278a089343013c4d04607809e181a4cdc04f1335205e02788169323013c4c84709809e1c225e8c04f17a121e60278878908b013c4224841809e210241ac04f106920860278820801f013c007400d809e0032008c04f00211f0e02787c28c03013c3004b53809e2d4a3d7c04f0f5d1dde02787768cab013c32a49cf809e273a309c04f0c25010e0278042939b013c4e64061809e0182305c04f0c151a8e02786a29a73119c23489b49a6f168c32883b70b1534d6027806d001a004400780390b152bde1728af69a4b17fc2f244f5809e13e427a80609a431bd408787009a3b09340dd4d1b85ca312a63dc04f002231ea5b0c04f0a4614945b04bf3809e2fcc294852700192fce02785290a4e003c5f987b49a331b044f382ce9a2f013c3e186229a270d0c4b84cc386860aca572c53719862b92686c04f0b4e0f8c1ef84c700853426027860b0bc5341e24f84a7097a038a63fc04f002231fa4fac04f059616244fa85869a0b1124681c4e513f6137467ec14516892ebe04e80e286cf05cc5d741f585aa07242c981ab0ac21f143e6898f0e821d7c15881f506ce0a9a67dc6950b122e7c13b81e499eb1ae457f857899e71b24677c3430d7108b62f385e104e608b23bac04f001e0034008877499db178467685e48e0f1c1c3874ced8aa609c41164993809e0e8c4c9856b0ade2224214824f00c1324634a81711921337e2228385080927b62d589ec99bb037c1674be783622f9a66ac6650d892d160b48b44997305cc656c16b09bd326e1da849e990b1ca4397428b85161a3a06ec0dd00e5320e0b780a898fb05dc6584c4f8836101a60dc4ab0a1614da5f6c2d315892fa648881ab11bd2f960b7835c97bf139426e814502592d3602d8506968b028c0964b1d809e1b0c4fa86be9637013c0068a08962f15dc2c98adf8b2223b256dc41709ca13740a284210a0d105e21e841708c12b3619984e509ba05142128506959702cc16f8acc830706040c181470082041a55acb11008206040a38106955b052c19a4aa585ce0c6c0cb81e694a30d645284a8d8a4e29ae32f86be94a319843604a3b84f219aa065c2d30956032c059817f13562afc0794a0b809e003c008800d0f8127e61f283e7083e0e924fac16f1399082e020820a93cf09dc03649e381c21282036c04f00d9272e0f688b0916b17b445a48ad88ea22b24cfc2db19a908fe363823e932b0b5c4d548c18bea342a442c29d110919a6027814100c1199e333807d0cd122f616e8d24804b007c01248b98062341a45ac6c919f522c63578068915b12c464248ab8d96320a454c69514d5228641b88aa913b0bd45e7489985ba346a44ac2dd18f9157e2cb855e91231b2c64d4859889e2162446c6390d6901560448054909b153c5f248038aa62f7a1bcc37919e51fa614c8cf482bb06740ae4795814633ba3a8c3e5087e0fa22b1c04f001e0034008879484032a34046c04f001a004400788188117013c528406d801e2132027c04f1152200c045806d05be22e4460888c80db013c45488bd11722d1445a86cd132a227404588c1111a02cc036808d0d361aa4173831d11220a94048c285149a0242046c1a3011902463bd8854811b013c45485630ade022c1cd89f90d2d022e45c8895117a013c45485630122022c4ca8b45116a1b343a881a30ada08044588899111a131c04683e705d60e9c4488285114222b42ca87e90f9e271a450c899111a013c45484c713e9226602788a9132a227455280e9009e352c4544751933e013c45488bd168a22d43668995113a0b4c2b180910116278c3be89cb111a02cc0bf8b0f15521d7444c871d01e6032c45084bb0d2e0fa4150829f07361d424e5c9e30fde013c45489951395278e036875914761ea24e5c4c7011a0bac44889cb13ea22b24e5c04f11522d1445a82850d9a16543f48cde933f013c4548995113a12c40e0888c9183013c454884f85d232e2409ca4d161d200e2d988b88fd317ac10088030cf91ea616982a68f270d0c0e48b6e8da30a7c34b468782ee2ad211fc51115b9080602788a90c0a22f2047c013017d01c605982d7055101be28a8a7a80a70d0c5b7405183320792027c6d1117a22e4036823f11821aa418e86a50bd61a1c44a855700a2013c02982d3065e0a7c17f81bb00de224440888ad13c6348c310406f917201c4446808f011601bc175820104151a1e0368051009e0a641978c1a8783279c1f0427f8986123212dc7c70ab505e60e982c681030d041b74071917a22e4038806d02f222b435286a90bd60c7413f86cd116a204455688910b761a62038c23f118201c445c87cd0dce05fc03686a904fe0c741b783370d8614241ba825b0ebe0a9c0d5889100e21f343af8ceb0f8a1ea40bc88ad109e020440981a714160b9c44a8341055202ac059889d16ca22842578d0717d107fe3a7828680e301c434388b480e322f40bc88ad0b2201b445c86a50bd605e44568a9b0aba156c44881a3141607fc173807083ff023c04585bf040901c61c681790122022c037807103d607fc00b869909760f041f1427f85a2272a0bcc7931172155c048808b00a62c5c2d388a102f209fc1f44793984e22e239ec1870ab919163f486448c93005405f427f87ce0dfc1d2423f84fe08fc45c86491142) (ReplayFast.packedGroup 6 0x1d403b83030d56282a6f0c33101e211441998de90ba2137443e8bb9089e00446fa87c0995b16e42d3866e9773179418784e290fb09e44c18074866303c419885651bda114443e817310b21a94505487d81e20cc42b28ded08a233442d98cad0f6a2ee400643318d4a0cc422880f110fa32e471a800d1bc22df271ac45101e221f4719c3990f8137ae6f084de86631144078887d04f238c44c183fd00ea0f54246826b04e21a941988deb037121f61998de91c6221f426e8859089e296402f8cec90fb0ccc43e84e29c6309e45fa8cec9c5f1aac195832d07420182716c12b0f8138ae7068e2995fe2232713c9af1c361372712c00d088e1742711c6b710122bf4622c969120e258462288f09c43129c24f84bf0f29387e336808c9947246465189749c27244c31789169c0f148c5054def85f62462198c0bb0662094c03040f19bde03c2700c31f05f522d603e835c81e322d470984511b6a04ac70d84dd06061aac1868cb901e2380470383649c3b18e435d4e0186aa3802078c35312e61a5c1c180f11051386e5ac838100ed386628e8e178022003440e40e58146039270ac9690c722582709c8b51b6a05ac6f0c1411bc1384640e88289a8f16a46a34e0f861a1a5a700ce01141538360e489989c0f381c03a4e0985a62412703c3830d2d380629184dc90fb0044006887d0749379e03f86aa916b1a946f388b48283027c0a048b5866613747008509066e0e342c789771c1222d2700c51f188137fe366896e9bcf16e44b948b58d6e202438d86ad9bfe255a228c4511972003c45a8e011bce1ab2700c5490ad2381a356c8b508a232e400783551b6a0c0c3558b5909ba142414f834f066e0e3435689bf1c0216e4705c9771c131b244b74e018b1e374c2dd89571c0225da356c8b50d5a36d245ac451197222d400742bf857e1a726fecdfd12ad22d645a8de78aa637b245ac079116a004c6da81411bc122d62288de7116a15242b48dfb1c0e003c094817309c22d6411585e30b3a16bc3374e07853e09d4702c225034137ee1aa8357001d22d66f38451071a0ccc40184dd02e6003c1aa8dfb0b7e16e46fa897712ae25a447888b512dd380e4bb8df31c031adc404871b1bff156c6fec9690bda25ba6fdcdf512e537e64958df788c624ea6fac6ab0606138a6f9c8e7129e254447e888d15fe31126f8c92711ee248c494892511c218ac6734de79bce37be2d98dc49b9f1adc35a8dcd0c5e373a6f6c27904e2178a6f3c017074a0ccc02e8de69bd716fc4b94de79bce37a60b9816b09c1379e009812d09c531e61ad8359001d11462288c7907aa01ec0098b7d028212326f2c069123505060a0812c9bc7152414d86969bc30f542464ddf83321a5a63ccc790a9215a465a8dc49b2b365447440c1820e04240a380c09bbb244c64c88d09bb7245c5ff88d49bb324a423189389baf24346eac4631215372e1ea83c5093d371e65a897298f3114403e807b002e004c1d2833300ba04b41b1852309c1114622885b91b8d2b8e63c896688a30a7c6e2845116fa0c0c091830f0b7e0e7c0308ae31b95374e4ab896111e207d44834dd192ee144449e4dcf8a2224d26e6c9710a2224e26e5c07d052a094a228cdc50b6611424d9c97112ba1b8c4b241e983d20682228cdc51366005c1c6858f074a0ccc20f8803078a169c228851d0d4a29ce4b78977127a25a44ab85ed0ab629cc11f44519006199c2284dc98a2224ea6e3c6ad16f9371635289728d5b0c0c35689729367148c4d984dc9b87370c25584af1191370e48f84b1119537063b1890511ae265449d4dbf865a01826dec9b5056136ee0068c7a904301841fe88209b7305a405180e69b6f13e45b241f783560b740fb47b1801e1ec26dacb7d16b2138a6d9c4f70e121a9430289a10286052c6d8cb7d09c62d642484c7d98fa0dca6d7c5430b3e161a615c113185536b613a81e49b570ccc1f14da78a52369a6d4cb4913ee14a42938b1a9b4f149c0364da58a8616744c94da3940a17b467c4da182da0a6418d8367048608ba6c3c5290a4e367c0f18d870d2a0a6c6c4858c9b0f078c1678d87093a21326cfc29d001a078c66e4d9d806e0b3a6cdc29b00e5366619483749b2f0cdc6cacc331225364e18d826f059d364632b86c0993712d464d4d8f83ae0b3a6c6c35906b6004205fc48f111202fa6c5c1d7059926362d5898c9b130ef401c423581c208d26c3cd15059e337411a8c851b0600d268ac35b1a2936164f3858892fb150c4be4d83877a16326c0c9f701be32126bfc26b0d1d1ec600680110f6135f6227817304f2003a6bdc0df094d1a4632886531635092e348868904960a422c1c52901c2160c2534d79877a0efc00680389aef0044006800f0ff921e60f18879094d2b0e2738ac29aeb1bf4375803e852708241038247052532162a7854d006908d633186651635061e0c3825f046a321252bca570a79351631f8d449ae7076c1654d7189be137409183fd00c132160e88c85035d35be1b68a4f054d35b617482e7008535ae25b849e975b0cac5d64d698b7e1304173869e949313045244d638d9a358a6b3c1b10add1b8e31c86e31591358e1428ccc844f089c0074d618cca1b026aec32d1aab0cac0304d518d521a9419689a09a9b0fc43794d4986561f0a6a0c12f00c205ac1958d3d843e0c4a5ecc0b904fd)) (q (ReplayFast.packedGroup 6 0xe342c785bf0d5939de4a7886911d133960d58ce510d1280619c88fe8d5b246c4ab88f10356280443445699bfe25844b788f112d21ab414286290f8e1fb433e42ef8b660b0e2b485b70b5e0bbc6e2897309ee0b0c6fc4e758dce30ca5bbc1c916ed333e16380f9059d1fce35b87f30c7239b25eacbd5199e2452739c8b1122d39c645889149cdf028c01a4c7398e62472736c33d1225333e56e89168f4b10046674227844e178c4f387a50cdd39ae4648c4711c1329e65388e89cd3238c65389389ccf0ce417d4e65867223da731c28511cd2136046884d1031027604e80349cc3178413985e69cbf397c3178903179a245a72fc913179a23fa5fac66117e9397603c866e9b37049c0394a09853a366a072ca0903ae0b1c16782e501c9396e2248b589cb30d0c47a4e579b9225d272ac9a305f1394e2a982270bc539462a982210bcd3936251869701be154c01a4e4989ba388c2714e47869223da720cc371155388e0b681409c1f2bfc35d4a09801a282403682ce9aaf235c258892a988b24445f4856094830cf448d47f3867a24522b4c9730d4a0bfe27b8a92857f149450540f1801a04b2073c58f01e210940738e510fe60e041c182bf1bc231142b485ad0b3616d43e48a411aae0bfc1b24e039c0618bc315895a9c07257431c896485ff09ac17f4d57866e1954030812309ca25dc70585091c45311607387f3057e37841c183811ca203c4212838d0b7216fc2d3858f002e29046ab87c91c0625dc22887d11889380e3e4832b06ca260c72486969aaf0cdc32a80610246053c272830f1c1614247014a419c9a383a3f9ce511c8e355c07884251ca216e4073838d078a0e9427b84f507a616fc2d382230fe639042a98a410802374c656c351069e282a520c5e504f232b42278a4100ed1fce1aa83570fe5355e7288d571c8f15942b48cb485ff0bfc34b4d5781e2109472885b907aa039c1c6858f078a0e9427b85bf0b4e355c1a98dd29aaf382c19b8451100e374c1a78e471b9e25da4c1c27104d6094a187c34f0532355a15fc3830702179c6f68983061e13940b982be9ca303c407389731c9f2f2432a4e4d86aa148c0084e0f9c1e1392725c2230bcd37860b98de09c930a7c0dc4e4786a2127c28e8e45801e38623f9ca0b0a46197c3f94e438a3e127a720cded0446178c2f384010cdd38fe18784e49c7b05bc58d4e2b92ea259c477895f12da38ac4824e3592e6372e32a832b0e110bfe18582ff04a50b0e28f8dca81cf039c2d982c29beb19544b9435f89aa1784227866e85870b0c07385b70b5e0bbe63d8ca285870b0c07385650ad203c41af8cb505dd2a5e47a891711be231c16a8a971aff290c6b1435f89aa1af42f042ef81e20b0c71a8cb70586039c2b283d507b216742db85af1bda0d7c19b82ef06ba2f940b281091c722a546bf877d1bea242c4708c33125137d654a8d7f0efa376c48c8c3311dd0d7e1ad86971bea0d7a71ac01508060cc263dc6cb0d9a25c2628c0691239120e0b9851d0116004413c858c8587039c1d182c286bf0a7463d42c38906039c2b48565066e0f5465a83c50b3a16dc2d78de906be0b0c6284de98a3e37e2241c0f10906005471a4dc7921622c4497448381ce0e8c07385690aca03c419b858f07aa32d41ec83c50b3a16dc2d78483093e314671c89751b9e203c3738c5112311e960d08074890732d4273838d093e371c32a84fd12f237a471e80ab1256259c477895f120a25b424187a51c1938f66f0833703020d7403e827104d62d6412984e5063a04345a2810312320bec3818dc09bd30d646f44e398d9a25b271bc6cd125138c65ff88d69bd337a46fa8696857f113c00840e781ce03c415f84d51c6205cc71b836309ee05cc7034e37884a2a4c52c801710b2004215fc0e701e20f141ea83d31c72122427b84f5073238dc1af8e3d12e60afc13c8362857f1fcc4d38a0b1bda38c403a82bf1c7d38f664a816f02d601cc14e80a89c6f03c40738e3909120f4c1ec83d5078a13dc71e8cb70b7e1afc13c835d17ca1a740b28e369093246c18f88489c7f1a5426c80a89c7b0d6c1ac8e3d0cbe282a71ec7f3141538e61998a93002a0cc26bfc76511de257c4d4890490fb09e46bf40e781ce03c443e84f71c7216e42df8e3b9c16379271cc0f110fa32de27b897281cf03c443e84f709ea121424484f9196e05cc35e851f0a460f4c4b98a0b0d3a09c413583590d1e06041cc83d90b7e169c0738555032a094c18e88499236241c4b0896f109223c2073c69701ce029471b40e781ce38de08182ec9c6b0e041984cb790fa378407884f709f232dc6f489730b4e1afc22484e5164204b26fac29b053a01da6f4cde116b20034198c33109c9378603d816b16b2139265bc2790d7d21f6078842506660f145498a59002a0f5419884e510fa05cc1b1817300fa14bc1af82c38d2e0b0c251487d802e00542918d8d0ec111463e386ac866305140b5812c81e303c4198887d0aca1144643832b065a0c0403084190bcd1146078887d0aca37b41988451196e05cc712839b0f8132de19880f108a233445d7c9af0f8121f6198887d0d560cac1968303196e018243ecde119720cc46f4887d1c4a1144719487d9bd2378465c833101e2114403e8355069e21f41ea83c517b212345d789e50a5d37a665c833101e2114466889af09be) (ReplayFast.packedGroup 6 0x38163f0880a8873106471540d581aa00d2219c43308721fbc57e8ace879b129c1e684a082ab1c8c0aa4df58ace039a6e9c6b70d66344c3178e8a883310644ba4dcb89ea137a6e2c4070ba135ee71289ae9aab148c4dd4ba5861a0ffc2724b5192e6372c3524b4d86a20d3c0074aef853e0c6c13d8129001d29ce1508aee9367100c1c585e1089a3a1a408c8030456068420085e304ee19ba3f9c3b107151f9e26f84dd02460fec03047a5825626bc680831509ca13d40a7841b0a0d12b627a84ac875f0ebc03b42ef90a20bbc0db46ad85321f9a2b4cded17490cce6bd8332884b340427a43a580be2d32199c2c3094d0bbe12683168587151c2a480348487257c56789668217039c2d3810a83d3004409484e4821707a44b984f70d59039e12180e70d860bbc3d28243021607a421282c3074a16fc2dc833309ca13f400a8a5918f615a4096807b1d0e34f23d2c10b0d5b090c1e283d5093e37e22b4c1e91c9e0bba242c95f11de35544aa445192be23bc5a8895485df042c161824315990b0e161839b05dd0e5e19e8c72860f238c49a8b0b11f10b0e2d98e3503d1042e121810b01ce1b0a085cdc50d5a090c0f48307078a35ac1618c7b09ee039c1c6858f021625dc22888071ba23a8a085c4f50216088c4cb43078b661ab2161c5b90d59042e27b84f502161a542a98e2d1a01042e725822309b210041838d0102160c5a145c4e5060e34041508e1a84870a2c2d383970a3e07a4212828b058616e412180e7072e148c29286c10f4a0e941ea85bf002237fc33086a70d3a0c7416888110d9a374a1cbc28b0b7231ec12142c383d213dc14582430b7237fa121c28b03d2135c26a842501ce0e341cb82430a3e147429082c307aa0f142d985bf0b4e128c52c8b1b1d0e34f424289c10ca912162c7856887a723b44ae8903039226ca161c2430a3e07a426b80e7090a13d41cc82c31a020c1c1508e1084870e5c14581e901ce0f4c539865509ee1a9c360831d0656090c31382c3132e1fcc2d983d50b7e1a741688df5102324dc49c893311c624d42f688109beb374c2318de791c2249c6d189229ba7118c4944a73988207a427a80e709ae29cc6e2c399058529ce6808307054238ca1e9c397051607a4539865507a62f2c1c187a50b7e169c1af8bc91a7b39c46284a73872e0a2c0f484250f4a2f2c69e83a514b2169c1af8a729a7b07a427a839907a707a426b80e707a51e962d9828a87a70b0c1838d01054220a21cbc5b905170f4c28f868f1a7a0f4c28f839705160e342c7839b0a121e92667c27304de16323f9c5230a4a3584008428b85161a3c69e828b01ce07a426b89730caa0e5c1e98ccf138214241c6858f1b8a168c2de87f312e937161cd839693830cac4e043d38d5a37e2145c1e912e619541cb85230a4a0f4c0088657051535560fa89049a7b0e5c1c1801703d2135421289970d5a34f4116805b04861a9c2834d3d844637d2356ccb703d10e5e0f480e7058610941cb83a50d5a0a84748439789ae13d41838e991a010c1e14f821f063507a60f4801507020e0c1cb86ab09c6323c34b830700fd29ce2c7838d073629ca667c51d0a420042622c44f0cd90e5e0f48381199e0e0c11383970b7e0e6c1c6858f0b4e15a23f9c7f300d2202438d8c4499b71b2c4bb4ccf8b720e5e0f48381002a0e5c4b984e3191e379a3f9c7f30d652ebe4ba8b958d9225b2347c6cb12e90e5e0f483970d1d26fe0d588e08f4b25d42b2c96712aa25b42f685648de32cc4378468f83d20e04271812312e63554355456592ce25544b684db99b6156a20cc34312090c26220844f0d1d089e64787a51cc200420f4cdc50586039c1c68227172a136c4d784dd09be389c20c89c316b20c244df832b049a01f42b2833307aa16fc24681e91542066c5d745658aca16d40f444db8d4a0b0c5ca822718ea138c18381230ba2371407384db137e1ab434b819b199e2eec1d24ccf871a0f542df848d15422ebe6678dd283d31f240f44b95844e0b0c07386ab172a389c20c829f1a792e5626d829f15da0c4a26dcc751d4d089e6e282c301ce136c5ca89af09ba137c6b88e9d138604a412682270bb61b12113c5b908020b0c3e085531c0a089a5cac6a501ce0b0c5ca8baf09b63a9407382c3172a3a9c07382c3172a37142238b0d0b4e042c34b4baf8b72371226dc2c301ce0c1435584db175d3a9675287c089b7039c16183051d4e136c18a82a10f813a9e2e887c0972b200c26d8e88961b1a5426d8b0c860b0a7c5ca410b85420c1403a810a9d130a7c7444ea58a4a0a840958d591c493a8e70186b28833137426f841902460182750c34312013a7e094831a9d3b0b0c6b8832b0d553a6e15086969d330a843da4ba195ba18ac5d04e978896113c2c64e958a9e1b42702c54f1c0a077c0074e93853e3a32748c29f0f693a3e0d588f09d1b01d403b80731c3d344e68989029d170d0c47f4e8984560c6a6f9c8fd068637ca2b4cdfd0ad13816702800e9d0f1784730866e9ce301a47388e731222237c742c62b1b452f2e03e8bca9d0739242464e8192ee39fe4b0895712de23c44838e7d8c5e339a581cb03057139ee7248db516b239e603d8140996b24044ad8c1911d52c9673087a516491ab62b2869685871ab41618bd10d4a1a9c5498655049a159465a45db8bb61a5a356c2ef0586))) (q (q (ReplayFast.packedGroup 6 0x259c2f688ad1bf222dc43f858f079a031406d88d704b61c5c56542319bd625cc6e480550cc2197c6dd895f12aa15942e0891912da2ee449d870d063e198432f8dbb02a2189c45b887f1086163c66884df09ba32e46cd811d02d20ff42e981851846018408589051c1208c44d5833913b224ac50b88b916aa15dc1c883930fa21b5c5268c630de9366e6688d9b09bd37ae2f5810b12e6372402a86610cbe36ec5dc8deb09be26ac6fc4deb9b920154330865f1b7625cc5dc870d1275276614081cd06da15e44ec877898472824611470d89ee1c325dcc91917720f3406c84f701c2235c495890506722ffa50bc0cd015e285a6e4c6bf00a936c648b8ae911bd349e22484069a4b240c5bb88ec9a0b09341974c87802e151c3b04a3789ee28da56acc6515a92cf649a8629127122d603d88b495ab0f3456a84bd167a038a641c3590d8904b603d801507fe04b42724c2f990e137c126814300c12776489891711be0a1461744e189c2174c35249ab9c36122a12bc3391355054e1b6836f04ae054c4ee4c6780f601e43354bb58cbe2ed2632c44d1a0930be46f8d2711e92ff60da8c2e97f713e427a8607185e09042f143c187821b0a1ecc6c304f20f621e0c27907820f344e68d05163505960b2816f02112ee626f816907992e5633586c495ab0f347218b4507622b525c9cdeb146d187e30f895e8f3f1e7c4b94ae58836139251bc4df0282124250fcbc30caa185c5e445658aca25ca394c2711a4a13543d6456580aa15943cf8df88e1b118c495461f96ee24122b2c51f0ac9109626b84248acb09fc1e68d550d86195c71e40f181e2004456a44ad86b21b0221ccb1d09410f661ad8a0a8783147c0b783cc86fb0d5441a8074844f1544201822684ff147c35f425981ae00d202ac05512e9071e05e827e81371ca437e8d53039d015602a81c71729015621c89550b1e10e40e385c112e625b41e088d701360f6412c8b8312ce17b44af805512560df43548dc904a21594030832f071a10742e884ac80ab17b445b887f00aa2e5c12d880684b3259c2f6895f03da0962131cad3111901562f6862f10fe210c28484dd07d62f8c3ef87e10fba1c6c57e880b0fda15745c686b50cf6069c131873f00a90f662c78439038e17040f68973078225b404d89670bda257c46b86a504b305fc16f862f116e21fc27384f7125602cc258825b0e2e1ee43e887ed100e2b2c07b853b171a19f4386815b007e096430f425b85be1f1c526825b0aba11a45fc802486fb18bc25a8cc1091a0f64645837d1726137a4d3c60b09fa230635186a88e6f0a7406f83cd09ae02a236dc12b00ed0f061e084c3097a37e21e0c1c712da026c4b385ed12be380c21c85c100820df45cb888d0a12395c514841886fb163c1e04219868a32c204dc9730872071c2e081ed0b86257c4b688c1063a026c35189a6813718bc43f884312320cf45a18809100e1d6457e8703171a1ffc1be8def05f2026c0c5825f0db61cdc3a481cf04321ea24d3cb511ab923064b988c10c1613f435448c18d4e25ca1e0c80910161c6c57e8b4b0cf6114c2c7862f01ce0f020d0c22b0341071e0e3897490270a7c18c41c78d1e071a31cc6390fa11e9613883148437086c189479f89ee1ebc3d686a50eee2d4c0a18db08c731f1c5268c66838f16f40e3448195e23a6a23fccff081d05e614d8178886301dc203442b87fa200a121c2a10f4a320c00641c792e6071c30b86550bfe10e45e1891911de25544af89670c7231945a141c792be10ac4b3863912e6042c477843912aa071c27b8cc11b9206ac16e86b3143e28da0e3c95f0856259c31c88ef0872163c23f86e30d66071c0e48809101a241438d875915fa1efc12183a71256255456088ef116e21fc421867308a206ac16e88c1086212a44bc84b112fe235a218c43109020aaa218cb310a6e1b5421884858f3e3a4223fc509087224ac4af842b12ce18e44aa88ef19ce24140d582dd1cae22b41e680c501b6235c56588130e2d10ae4b9810b11de10e44aa842b134e11fc27b86ab0922052c5fd80610656246223fc43912e6269c477895517fa10e44b989a7021610ac339848508fe0a646df8173069e36ec200864b1a4a2ee41118654890b25cc21c810b0856269c339847f053238fc6df447f91de0b744aa81ab1256257c45b8843120a106424281c919ce2dbc1c986410ec61da452687bf05562254240847f15c9269e2848e5702161fcc4d380691231269e58c832b044629cc3da8305053e269c71f83190252356a71fc351069e36ec200864b1c7e1792752c12b05421e94515831b0a4208a400648358aa60a7c41a4e9d85421e9274cc641075615da748c98508b205dc29e47f38aa2100c3f94e75803607ea738c085010e0dca63fc00d18fd117e2188576885717fc1fe845f09f610aa716c45f085536fe7168bad1b7d38d63ce84589c5b0c5418981231c5921862a888609c67071c32185789c5b088c0304d71806200bc2bd4b198caa35c2073c58f071a2c640734e2b86520dba51bc4f709221aac0558a369c4b02d419482a49c3712442618c8a9c23037c1d88038887325d434785af0872257c4b6862f0b6e23bc48c896d16860cf473a880e96a313ec35244398b6e25cc5a889a1065a048c2d786051c0617ac2c7895f12ce10e414c8319062a083419b85cd111a) (ReplayFast.packedGroup 6 0x27643b18769149a1c7467582a701ea069c01f846d175114e643488990eba17ac3df86a50d4e139c32a8539049231521e8c5ad07a139ce2dd85c09c8f16e454a4e199cca2a1a211c42308c1342e2fc8d0a9a830c7c6a04dcf8d5e373a5dbc5ed176d04c600981309b93004c6e44e0d854239ca6dec5211c31361e1ac8d869b4305cc6d04ca98d9232a2241c3bd090533762ca8e0c917319cc45c4845853a337213fcdb31089033e32c827f0a96348c52f86bf0a52022c2c6808d04e217a46f6841d19bd033615980cf019a36f228dc2df0a35350616e8e469a7b31ec69e42438256090a63bc2df18ed20c61698830826335040984dc9853a37224d5c4f7135539ce34a8e929b0f19946c34da180f236825fdc54517f538ce2c98e329a77122473d44838a9a120a565c4b1159533ee00b8cfa983713a460d4d038a3e340a0e3c4f9038d0df6330837c917315d445c4ad78a9e2b5a68bc4291a2d2f9e2a48be69083154c420439785ea0e5a206c4f709150e062068d3a83e30e040f8404f84a2013a70dc53306e53846042808706e90fb630283ec8a27144c0bb853a9bd70d1432186b89bb707342bc4dd58a222e5a6c6cd8d066237da6cac60f0d493636198892a998b18142a288178ad60e861d08816990f2494231893489c31e6c2704c79879a245a4d1c33d1686268c7004c0791f2232c16d88aa973b247c464825711ed2e4e25d84a11c22127a3d6c33d0f350f3619e88ac86630cc41e6822d0f5a1a6c34c82e718f612ec67e4b6d867a098a4c8cbff11b51eb619883cd045a1a6425d84c71a2631ec6eb84e1072e1e6e23183c0879b0cc43cd822d13222bd41e683dd952a1eb42ff86a70caa0924345864d0d26093434d869905da0f7410281eb0aa6377a4c8caf5066226441e6cbef079a33f2563c463121926461168991152b131c34c499195ea1e6c198822d1bae0e5c4c843d18e12183c35286550d320924126869307a22db24c8c991152a0f34147c4e109fa19543bb828f0d4e1a2c5d9831d049a189c338827704060b4461d86b510121d6415484630166232a54ac069079b1b2c61d4331866208b454a8c07079a1b0c54a822d180e1a6419884bb066e37641e08dd70d9a118c35f86c31476112419b88c919321dec3818cc51c012a561168699066212ec3618337098e2a5c4568a951baa0f0254bc6cd1bb12a5645683c108c62a1e47b891f1192265664c8a4313290cc635f86c304f22bd46aa83311b1a0d6c63c8d77001a118c3fc43318f361afc361827906ba05ac19847218e42046a4eccb9d123d0cc66aa8a871322139419884fb1bb6101c3b0c01707121d823cdc22d13de3102386c215081d11be2378ac68b830bac34d44e1923e24bc1ecc8c9067a224461b8a62879b1e6c35f433189be139420d84071bd6321a12bc2db04ad08b611683d917a208b42d983308783243448f8e1b11950cc611685bf07b208b41e686bf0d8609e419b85c107820cc44ec835d02d6349427084fd13360c7438684c7152e1b3454a8b93050a391c6b781ab129d2e4e4708bff11851c361ec83cd0b820cc44ec86c30d7e09e41ae816b09c23494366870c89c3138435f470d845a0f641e6869d05a2170419886bf0782349436189d9066e13f44cd831d0e1a237c5f48b928e1b34943868d951cbb293c73b470d8e1a391e60c828511fa38fe0d58d6e9a4b23b448b895d12a631a46924331879a0f6411686bf0b821b0c60f879b1476112426e84fb1bb60cc271ec91111be368c48a4e3b9266238c6d189369bb72c846f548ad9bb624a23cdc6c306b609e419b88ad0cbe363463c800d0f361fe400c8e1b8d9a2ffa6f5c0151a4e13921e6c22d0b660f326e4c0df17c10f3611685bf0799344e63d89291a26376a1e6c22d079a16e463d8c2f18a201a446f88f51b36347c5aa4d9b9cfa2d521e6c22d0b7e0f32671c91112b2248c467833d17fd2ee661b8890879b338c11683d91b360f3425d80df0462127c1c2844500720a6c34b85531771347e4898d1f12c5366e3398c7b19fb01a46eb4ce3845a16fc11685b918f62d52617c91112b2308e36588b097fb1b2c4974bb9880e017427d8b4509bd2ed625d849e87b30f644b04b93850a35ba1ecc22d0b660f62456c6c30d7e29441ad88ac96eb069c0a943d987b208b42df891b12ae23c448382d5039231a45ba43d9972608b42e086bf0b7e246c4ab88f107b2226432f8dfc972708b42df85c11c752d56739897096a325bc317897695ab01ec72e4a41923624b451bc97711b2285e5208bfe8c4b10a431249d98d861afc45a8a3a9173380c314896a915b197c3ba470d99c6238a2e9ce47121517062dc822c8acb2a1c71c422d845a159471c436989ee264219dc61916a108e64dd8dba845b08b44b9423189ba33f4272422d846201542b2822d1bea37241e08c67146e37e2116c2311bea24642b2896d12be01542a289730c0a2ed42b8831f045a23bc4288c190bc624143308b6b1b7508b62a286050ae22ff40d88655045a0ff461742318aca08c42c7896d123225544b385ed1b92319c313895f10fe210c2e084df09ba2e4c08683eb089224ac5e9866b0fbe1f8c3ee82550e361d6437d87ed0aba19f433d82391c020cec1b48c63196117062b2823112e613dc27e84fb00aa372463385c115aa37e22e0c56512da25cc27b892b12aa)) (q (ReplayFast.packedGroup 6 0x22e46d147fd9c061ff4408c9011206368c46e47fd8686128406287871c061d9440486b48f6f34ac004478785a60aca3c1c53f0f6e2e5a39eca5315951bb656588c485030a047458281172e3a82356c4fd0caa26840da856c8b83127c25083850f2a13922b4c24d037910ae1368208843310ac63d80090b8214c44ab896112de3a044788b51010217ac10c85510aa61ab210cc29900120864356822b1022200c2f181bd080219bc12685688d5b12ec3e08b931b7a0d3c752461185321d0c06d82e9189614745a68be08b830024299c4bb142914c64d380ac8a27022c165442b801215143e481c10976352a0fdc1fb1c950eae58286b487533184505425b92ee385412d439592c237fc4b78dfd12ae241c4b486290db223c21afc62912d10b1e4a7895312b2239c2ca8df28503380c35c425b92c2255c4bb88f119ce241a0b0ccdb02c2241a10cc403164a26cc730835f159903363088b8e80130334004893c83f7136418b40098012026c065417b80da004458d8b7f0d5a2af20bccd01045d05864bb8dd119dd033623180cc82b714941ab86c281eb1b3416f817f0a7e19e41ba8373064e0ca41a38218819b0024065809b125902c633e878306e9026e384833b1ab9009e1758a828013009c0048c14807713c400dc17b0a75002651b803b127224d4004893f0c5e16440138c7b1882032c00d877d0fde202404d8e3b11c60b741428ce701021a0c47c85eb05322f1c05883371c361ae2058cbad1b7e19541fe842b0161026e04d8a331b85026e49f801b1012033428a81ed0fde1eec3be8939126a18bc433889f01ea05f427883290a8228cc46582df02c2026a07ac93f0a2a145c49c89350b2218bc5c08867113e20ac51a86830cfa14cc2fc8cb114660d1446582df06e5033649c8935127e18bc35940b18ba21ff200dc939126a164444f882b0e3629d43ac8d0b0162238c16e81ab050a157c0fd8e250daa1bb4587801a816307b42df85c110ce20ac4658dc30681026e16f85910cf619f4298828102b500ee2318027946e002463d8c410196247c49288271136218c491892f12521644288862f007623844df82dd050a02042fc80230efa1fbc4048683004e37ac658817d1b31008e31780810bf217dc14282dd0b221c6c53a8afd0ac2008c3ff8e9906ee0e543c387890dfa01341a383291add020667c8a9a807724a431785110b22218c44d882703da16fc04089270136202438c876515fa1ffc74c8b8d075206fc05888f705320b9c34f82c7059612a4263834f018a232414982df02fe00ec07a40b186860b4c066409b99e61ae447b833705320b9c5d68dbf178e0b240bc865507fa174401a40818c5e14442c885ed047e1b8c5d0880910160a0438d876515fa2d2c2ad873d0135002660b8c41019602b44d385eb146e0024058882b113e219c49a8939126e16443668b3d1c76368c2df8a0f14661a6c47c88cb1b860b440bf83410efa1eec3f7867d0cf60a0c140845502b6139c27886a919620c74040415b82fe02cc12d853b0e2e2b2c07b815b1ae90d0638c87590a3502c62318009923e24944138863125238dc49385910c5200246f3877d0f761fbc33e867b05060a045078a3311ee23246e182d313b20eac27386a9063a2efc1a08cb1027a2d9c05843ab82fe144c29d8cb10a120ca458486c2815b393c352400995fa1d9438c891f1136209c4938629138e26646f383ab0752283c51988f71192370c1698d53136a05fc056800886fb0df4150812b1ab12a9620181e886fb1984114837d0aa2292e20185e8813716442bb857914960eac04d8786949716442bb8b8107520e52312c3a50c4928de0658a1f18811f3e15083671a022ab405447ad85320b2455282ce8ed31adc35983370c4e20d23aec0790252137c272841b177a0e942838319029a090c3ae8407002e08ba3aec403045601ca12bc17f05b6095c55f80088e5317b436c46e986b2364236cc59117121f3c58540cb819637e22ddc2e51b150f463948d908197032c643407f964201fa1e6c00d002216ea065cdd701962a5c6c680cb07a21b6403483cd098e01042df8bf10a5e05c40b38b10879b31643d683cc8db3363406583d10db2118c49c86e9183e23e2374c31f183228cc47146d99b1a149429180cb07a230fc36c8709063a118c49c83c1119605fc19c82df154623e45268a0f0ef639a236cc46312720f046bb833706721b0447c86270cc2283c71d43dd85a60b7c46243d1925238dc496850907a2070428483dd07a116ee00787f88a730b4c3d482a9034e1b621eecc1f146639946a088e087a30c7c6e188c91c3205fc50788e11cd60a3c2ca877f0f02248c5a587bf0a76139c35285eb0c0a2ba41b5c629124d0a3e18f88e11cd6293c43440cb9bae36341e8828f0196118c0ffc6cb127d032e7238d8d07a2148c29280cb0ce6118c41588671aee232c18f82550cae364416f817f15460cdc1ac87290eaa293447c8937131e1db43bd8a4b16de0be41b581cb041e1cfc0ff40cb927a282c32b86c1066e0d6448380cb1c8e2362147cd8d07a2142429c80691ce628dc0348bef072e16ec1ee828f18761aa45e7831d101e1b9c2318c068a7336341e88e470a4a148c18f84631aee232c63b86570dd10f46284892d1c8e370c464817f05be0f44491831f10c6209c48f85b90a7223845f788f7173a) (ReplayFast.packedGroup 6 0x152c40e84fb05fe118459a80391a192076004854b0a9e15344d784dd1c4e00e420b8d0c860b109c004830503f61f2434b8e0d0b4e0ecc67d44d98caa07ec1c584d913821fce3368d468fd718ac49347d786860eaa182c0090e52169c18241df8b0e077c0cb8e9f1a69109e0d880090b52109c2a6854f0a961e9427d82ff0f6f118459a803900660f8a3d2c9af09ba389c01c8033082e0f8a213c0090b521e9434b81fb1c1a0ecc213858903b207a20fdc4fb1aba195427e860b044607ea3d2c0090b521ca4182423d91f2242442d881f1202231411e823e860b1a5c26e84df060a3832394c6971632270c30686aa8ccf0b9c5e044278caa0e1426c8585138219b2188c60b06210c161c28129058716244f38584836300242cd85430e523a7434d81b116660edc0e08667007a078417641b18012166c394869b038206c416182ec83631ca40048e9d0b36150c3d283a5177a0c14213856d0ad606c41cd8e8c860b3a742e08305141601d41d9839b10c11e9674e80090b36150c26f81291416076419884dd0b120e1403a4793889211142c2476789f635743e48ba28e530024298859b0a861ca432a861107361cde70686968e53137c09189a11c5e15aa344c4e502560c3434486968e3b0d5c1aa8a0a8de7165457445d39c1625844bb896f11e2241c4b485d315fe3372136c96112ee25bc483826d11e22d443b3859503921f542bc46ed92c2255c4b7808111e1089611289568dc3188c03a46898a8e152403b4667875e0e6c03b4623854229da127c1c90c5e0eaa0ddc24f03750b0e74e833105321f242a382c31b3918462b7824f0ad5174e70186e08b8310e40948e9d1d1201ca21cc07900f62a92004c009004a147c25d84391c8514fe03d875c8a2720ec43b88af0de51356419886f114e1bca213c4290c45107e01c8035094d0b5e16b8b0e87cf38045ba82f887c3036c174851318950e1e14681d704110d8e34a82ce8663152436842938f4a0c62136c96111e21e4c48342638d261a241368290847b0d04404419f81c22c6a012c00915ea0092071c81d01c62892061c96111b2241c4b4817f05b60d0c131403b853e324a012c0250076030c11e819f123a31cc4b18971121223cc46d8d7f16ed067e061803b052600940cf429398be0022147c4b102fe14fc33c837284e30f9c1f2841f08c108f6061802518f63144061803b004a07040cf421991be244467388f4833f31ec5aa8c2f00d2347c46f8d9b11e9030e01d80250662142463d8009097616fc6958d1304320304404880f0e321d9457e86e7033e338c06182d10d3d067e01d8009097634ac6a540c38186067c3ff83a70946031466186ec843324746398991125d030e2e988c91932242a060ce5f113a396435c403b804a31ec01d82191bc900ee01283310a120024061821909761edc12a80c118f6314401d82d1150634f201dcc7b18f200ec49289271192242c0bf831f16d900ee7018c7b033e3a8c405880d101e2d2c3df86e700d2208c42f88df118e16541428ae91ac605fc258803b0d0608f412dc3471961030625d80db05d21d5c06083cf0945030606d82e91b92030210cc0f5001101b60368292818700240128c7b097629c46288009097629c401283310a3a096c63d85210f6e08646718c79051e0d8c0cf82710bd6042c35287f309fa195426a80c31ca21cdc40e428f851e242a1b1c9ef001109c631780690102237a10cc4bb01b60ba425182191b920ec40ee803684b715143028697193e3a1c14d84031039086616582cd0d2a0a6c14e836304e209e45258074833f39b44688bff1225009600484bb004a08640cf89e9142a096a163c4e5189e137a14bc4b10681067e10c80250cce31ec004829913d224b407a8611033e142428e8cad084e380c1c3822592d225bc6d188f0833f0a6424f84a117260ed40708b4d001e08940ee8313052e09ea07ac2e71405009610c80090136120425d8219013631ec0048025033e0f84284852101c6128c1d380f5058e1ca470182811012202c57e8b4b162e269c4ad40f598f607b407a8963125e2564425888712e2236c45c85910aee1f443eb8a4d0e3a146a07ac1ed05022024406880f0e321d6457e87bf0dce03d449289230ffe24a207ace0301ea17042be87ff005e20fc28d88d48b8320dc43988d10a3712c428d40f5929e20cc4378953119e15dc25880f487c312842e0879501c6139426f807b189d067e012809b0432199c00482990f9229c40cf87b7069e1fac24e83e09057379c494442792c620ac4ac43e18012147402187c9015a108c1f0842714b11fae3f5819b059d20461f2838313f10e1e4a7895312a2239c4678b970b2a20241c38719037e20b456547fd9b4623a21c3c94f0dc625420cfc7c90532127c1c3881d0336067c1da8b4d15de0c4c14bc249052d1ede28e85211c891d0e7148ace804b026c10c8009004a24bc3a18d2b1be11d0e308874301b60ba42908ab4804b086404d8c7b00121edc30882c70ffa0094394c96312e22424479896b11721ca2012c5090c22380c163881105a60b1c70188110502202c5a5893f004a269c6738ade934f2574474855d8bda2e22012c2c71c062044140893f08d2203c37383431ce2202c5a588090eb21c6c1e985ed171215742ad8bf910ae009249fc95b19ce23aa3fec7fd12c620ae4b888f312d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc2148c61d021505362d0814c84d3076c17389f51715077e3c98385058500de01c803700ea107c2c5854b0cd9014601e815b007a002402885a116e235540a6c64f1a69014600485a7007a0144291800903be0534134800c83bf153c14f800f1bf619940ef426986aa35820a6c03d00a2148c28f8009029a35dc100c46307990536332807507662e7a028c03d0012053410085a700a10806004803d029a2974006414d86aa3352028c00900a2153c01e800f0cc60802028c03d001201442a6854b0a8600e401980770f4a2a4c1f1842108c1014620f80510486335400840518cc60eec2c2403d801200f4028854d0a9e152c0a6812902e605820a6c367029a287c00485a100a2152c2a7854d0d2a00f4148851d04d200341a78d9e852314bc5e5882908961104227812b1af6162c0bc83a503b60a44187804f0d190d9e0a68a1f001201442a5854f0a9a1a54134812b06ce01f414982ff177a371207dc543077212ec40884a30d3e03ec021414d8012169c0a643af8eca1e1a1b3c36502f1087e4e285d0829b002401e821f08960532186c5ed1179087e00480510a86152c2a7854d0d2a00f4186807d0882113c03b812b1af605e4549821f06c90c361b3808b061a162a1b3c3671a6a162c03a826f0c450d9e62282730dc1058603c8073054205e20a6c3b90a5d014601e800900a2168450f8311029a005c14f89d5001e04a40b983671d122ef417f8ad0829b002401e80510b420c4450f81610c8e31bc0a6882102460ebc28383b3083d0ede1a18906875f090c1db8d3482c3002402885a1143e00f41d780790252141c20f8161070a323c1d28bbd045e34c20b0c009007a01441d785211b42287c2d085850b12189c0df897702c220243b28053120d0ebe2d083110486117420f800d075e188a22ec5a10622005429f43118896113c2c2405180123a5400484d91d36014401e8311025205cc03986030b4e1172301c1fb14610c46004803d1d360c4429f46018b4e090a26cc0091d2a00242d384d88a7f14bc6c482c289b3014401e800908ba136429782c304863a946c444d989b200f2283c17102e61f3a26cc52118811176028803d0012207c22e807917960ebc12186231b1111760048051007a387c0948173076638340bcc17906350ede32e82290bd2188c2018038875f09bc139858680a300f4004807d1d2e112c22785850b521a5c3e48050860b38ec49c41b18fd624a20a6c2230c06178a01ec009029a287c01e854f0a9609a409589af047a13941d2807d07f206c211ec12b076e26ba01ec009029a168411e89d5007a01ec182403d847a00f40a68a1f053e00242d083ae85ff01745dd423d801205342d0823d0ca21e4c2c284e507761b6a11ec14d143e00f400485a1048605bc094875d09ca0a840398385142231020d8c507045e053c539414d829a06c4004854f0a9a01dc09584e5088a112420b8543135e2a4c03e807b007a0d942d3821f8b16076c68641e18c560c2a0d8c03d036200240a6807d00f60d940f082fe83d3087c18c41b1807a053474d8697174a01da0a6c00903d205342a5823d036204ac1dbcae51669053600485a7007a053414f81e900120ebe3ae8242829b00242d3814c8623169c004414d83d200f40048243029a207c09480090a7e13941c28e0c829b04a40a642438586022c4e68586829b002426f84e5177a106c2018507083e05341508293048507a600485a7001207a42a1854b0a9e15340d884fb15261eda0f4c03d00123a540f4430d84f219b2185c5cb1c0a1ad20f4ce9b03d21a5c3e4830d09be139427e830b1d1a0e143f9827904ea1632185c30b062234240398d5a83d3107c34b83b7061a13f42728311070a207a01ec03d143e3a7400485a104d207a403d807d060b194410042698a9a153c3e041e9943e00242d081e9053e275400781291a020c5419a814f09bd07a650f8e9d00121684182841f076e0ebc1c281e909ca194c09185870a0e09a421484210d19107e01b80390b110ede26e84df02520b0c1c28038860b3a7418286470c0220640918a0c875f287c1d280090b4216242c2865313ce08bc0948bbd062d0bfe2d38b32847b00242a6854f0a861cda0d8c0090a9a153c2a5881d0b521e9201ec009036200f41db823d1d3a189456683af05fe2ec436883a51d1a36241c5841b0a0e1174667822e85170044007841e847b002401e83b7047a0efc5da423d89f608f42a58b35075d08f632a84fb03f61f2434b8b35053e383411e8d890516136440f43b7935e137c11e83af8a9a153c20f423d8d2e1f2414f8d891c4100f600482ff007a1a542a6854f00ee04ac74e89af1a02195201ec2ff00fa01ec0d880090b4e0edc1008443106a08f474e83af002e00f45498d0c875f2b341d7423d906a002417f807d00f6169c100865b0c4e2ccc0df8793036213f43b3818103da199c2728db9162230ec63d8c17047a0b4c3eb423d9b8623dc11e8902906b0bfc00485a70f261372416c2851061109e6d1895885ff06c400482ff1d3a109c2a6854f0e6f2b3456d80390066343a213c2ff0362002421386250b4e1cdc182ce9d0b8220e4008800f00720c12213c2ff0012109c2d38737903e0ecc39b481f8b12161413b866c884f3a7400485c119a2169c1828039106a197400743059b0a213217fc1b10012109c182854d0a9e) (q (ReplayFast.packedGroup 6 0x7ec11c815b066208f422289fb018a0f341fc83ff089210c45c880d70bbd0f36222807b09ca04ac683423d8662076402e823903f636ec11e83cd02521ed427283d116b21f5a0adc1fb0bba27ec0ad85d71b7603144828057125633c429885df866e235c16d8acb0e2a263c15945dd83f617741da83cc8bbb0efc1de8dbb058f04a41634445889a11143448b908baf12046834531877e12f424f452381b22baa228c16f02d605ec4fd428b801a0a2a20bc6331bb5065e0cb81e487af3264464437597d227720fdca6b1b7610e41ab837502523a240fd80730bba188a0fdc1fb0e510f5609c8c7c84830904117423982b608e21e6c66b06ea36ea1e1c2830be219f21bac3570d890da60ed8dae81cb26843ae86da81970d4c361405d80ae01741ba800880bb0f0c48c81d9019624ec02b892b00f201f402e8c8306b219844f3884517be03941c289fb018a036c46b831f0e7a2a8a02ec05d0cc20da202ec3c31232241419c81d9019624ec02b892b00f201f41e6805d094212f471843cd802a0f32072c07d00ba039403a43d18caa1f9a1e6c3b11a0d0f1630981b500c1032e02b849506ea032c1e1c1d906aa1b0a1bec4171b550dd6332836983b21afa187c2851ce907762cd8543058507660ec85250a46015c1e6851f08c635da0ecc05703b207740048d23061b015c004854b0a4a148c30042f18cc20f420ecc05703b2195c0ee80091b22168413a826b04f72784121c58b07922a420ecc1dd0486015c28f81d91bb1090e02b80090a4a148c2cd8543048635820ecc1d90a3e09ec15dc463126d09ee0ec805703ba0144004851f158e09ec21582890672118c49988e3063e0c32144c8fd0462237213dca0f146609ec19c879a84f728cc6b088c5066e2ffa0ecc05703ba0144004851f124e242c332831f04f6166c2a18587037e078c0ec88f71cca20b4470427b924617b4215831f1cca22f45438a3311c1095e02b8df883bb015c6f441d7863a1ea20e3c5ab0c05049e35486d10d4903c600a812701e105ee3e784e481df010410240e586b2077414d82ce811b0b94020838680db335c44740578c8e05ec71c817b12e60da40bd89730eea148c02b8525001a0df428f817b09ee2f64046817b0a3e1dd42eb80570a461494006866100da0e8c4bd84f717b222041be8509073e0e3414e8c9f108621fc45b896d1232255449d88d705be0c7c0bf80e511de11444ff886881cb0d6433080e503ae138c14485df00c209ec099827d06ea1df43c0871b17561efc68581a708220c3a050c953119e239c7318854811b246449d88d7120a0ce44ca406d8a9626940508cbb07860f542c2405782f625cc1b4817b12e605ec28f87750bae0e6404683a30a4a148c27b8531038e015c1e282f104ae12341eb80ef0cc201b435485631a4a0c7415d4257910202ac12b40ef87320e8c1c680ee878b32543da40ef92da24644aa895f0f6a241472983390bd637043e380ee80af05ec28f85d7038e22043ba853109ee0e641ea8cbb00ae3a0a0e3c4f70eea071c30586a4811b1494291854b0cb221340468819078a1d9a2ebc65d0bad1ede17882028baf175c26f817b0f6d1fae2db8d668c4b0d646c745d78c4a147c3ba817b09ee103469f84a9098614c4724840300af02ac02b82579232241449d825711ad015e64a80570d2e175c35240578142015a376c9731b661bb23ebc59d0a8618423e7c445070a0b1a3dbc9ab12e51e961aa821a8eeb05ec3ba8db312e51e7e2a186968eeb05ec4b986ed89ee1a9435486ed04a218823b3c73715311d861d9838a8ebb2dec35547378a9a153c03a471d8b56080a376c39f083a26ac27146e18a8a18420d9c549036615b236dc9a100c21aac126856c8b770d642dd46d19706338235eca270d51049e09382c68cbb13dc312465b8a9a153c03945678ace042a323c17b0f3d02362918525011918960bd89728c3b0a7c02b417b89822bec0bd423190d227fc502405d8462101c163805d1689180e0ec858a8bb705f41b7446f82fe233a22ec385173d10ae1ac8d60875306ac1cac31f1add0d9e16e88c2861f11bc5534027898a009a15fc00d002200ca0a3c181028e052424642bb98fe2dfc60c87748523005400b82a3178d01b603689e708550a2610e828904f508b623083de82f71364148830f055e2944116815b06a631840bd422d85220c3c5288bd1045a1b0c63082be845b29441ad83670d7e08b432f869b001a0aec2ed8bde86cf0d6c703430f85220c3c0ad853106fa0ea4148830f0a620e541b386be872b148c38e43678cbe1c72187ca4908b90a4618785231aaa1b0c35f844909ca0d9c1a98689072a0a442e8c4c51a510a466458290872b0da41ca4367861e148c1b3430f861e292433586bf0d8214942e88603098a001c38e4603801a141c38e45d197a2282a1aec35d0d7a05ac27282c7002a1d8229fc6bf0d8214941ae430f94920c3a1ddce7712250c3e18786c106aa0d645e883bb098a34a442443bb86b2130453c429189820a42187c627061e13141dd8007800e10321ddc4c51a5237fc0e0853e85231a6465d848f07760a42187c27304f20c3c28384c113d61a6430e810b017d14fe6fe86ec8a0f13dc354800715421242187c623061e327c22e84d98982285222ecbd110910eee34c8df5091d0e962918a5c86cf08b44f8430f93d6) (ReplayFast.packedGroup 6 0x14a41dc81c7001d03be07787b6831f063c0f2413b834e000c00582a7027630a20c1c0411452036c57b816703050d862948527001d0ad6016802f056a216a1adc5b714d90c3647582e712010bfe1ad800e84af23944348940840b0dac4944201916a1b0422786c28233130420640e789ee00f2061c4b70772169c5a48bf104e100e62878bd6806718a437940198b3e150c2c440118c161aaa007cdbb001b0044007800d01860064366803300ae229408c846b1aed00de0d58b228067003c0068011018600643d880370ac618bc006800f0022030c01b80330ac500de2d38036806704646bb87b10a2215d435988090e3604646bb80c3001e004400680390066118c23587f90ede130413885b30f0a282c073840c823312ec08c41958a122f3208cc00f1c2d030e524820115ea35da05fc05b0446342204cc099017e00240f783e2817f336c12b409987c602640f784308133352c04c89610b521a6204ccd2912ae15d448382d319b625dc1a188d907c605fc18682f508a206fc0e581cd01320bfc4b480c309022234509831d017e203c3e3844506fe039c37387c106e60a7c1e3827d0d2e0654102409985a625dc1a188bb1106211c4a583ff1362284c19080eb0e3e026455b80c9064e0ca439287010dea046427583ef09a50bfe01d89570aea241c169834306c211dc18e82ff1a3a0dbc3be871b0eb21d941548787015603142478db70946039c1e38061049208121b0c3610a42170223bc445076a00ec505822914e6038a228c90705a60f8c18688d919b625dc1a180530eca1df44048bbf1362223418e894b12d200ec22283b10f8229cc752822906c20d92222c49f0946148428e879516362a7c149443187c612dc17686a104d90c3666d830c87c724f466d83e2883f12740b882c285c3286417080d90d21067e4be83bd03b6167c2a18b3306d2211420f829b170a2f9c0cf442b87e618ec2e544299146015c45f440b80b614121ffc9770a1e252a1f1c8d907c6241a1fcc54f0cb61cdc03b8d3487c725dc6e883cd14fd0f464fe89b0879b20243b2899e875f15341bf8d2e84af095c46c8907125a25dc4a5817f0962143c59c89b0874b30ec1cbc05718250e4e18c831302d6356a1c8cc73072e39621bec34311f50dde1cb82b086bb25dc5a886b2864329fc1a183af10110c364bb88d9120e246c448877913fa1df43b28bcf186a330a13acd5d04ea0c52178c91712221ffc48942bf918a224447a41e9853e07a2145cc3719310a062fb8ce884f7076c4f642758542187200dc4ed003509a61bb83ac84af252c274892c848716a434d423d8a9616a413442398f26101a0fdc17103b107760ee897283c30ecc1cd83e283bb01844d08b8e83b314ac02b852e835310a4281405580ae01520c3c4631261058e4a3846b127105362a1859d0ad502b616c81c913922c2a052c465129900d624f84a30a4e14a4052803516361984454404f80ae2ebc027409b80ae058a027c50900ae013c056897512e60a044048807101e1c0c373875900ae25d420c890510fe210c2648db301361c244958919063a2e1c17c8e0918c60aa41538731012a046c0c481a8815b013c2848057099225ec421887f116e259c4ba890512da10644aa895f0c5217b4140874319ea2e840f0880710160734141843706f61c0c3ee8b4b13a219ec20583f70f321d2c36f804d19fe043c1908b86809f25b44b9804f015a05320b1c51d0772207a0a6c0570aea14244ba891917aa2024403880f0eb21d9438186e7120a015c20c85570e120c7417c88651c120a9c0c38b6e815b026c027c96d12e61bb42848057009e02b45ad89550aea210c43f892b12ce25d44828419123217b45ea862b1012201c23187650fba24ec2e68213042a1cfc39a81d105620ae416d80c51432235a056c95500ae14244b384c90bda210c45b892b12ea241420c891917aa18ac0a68ba103c20a0c4c5880d07260e4423b842f0f7e1bc2027c0570aea1424056804f0d520c740ec896716b6210c43f892b12ea24147048add1012203c58384690eb2119c373857f02c62ae20ecc6a9063a07644b3892b12ea2b7470488090eb211f4154404f80ae135c32a804f048a0c6469883171c1a0d942418bca83b325d44b38955029b17b426d405d8e8a1e5c23f405780ae053402e80091a46196418686be80bb07640a6805d16c215920ecc973029a01742b282f11c71053602e8057029a147c35f86c304f211441458c651aaa014471c414d80ba015c0a6825700120e940ec8a0b0a4a1f4c6ff41d99ac2199413a826b1bfe168413d414d80ba015c0ec81fb047200241d2842b029a003400881dc8473076402e81fb1c7235543748dba83f714945b541d980ae095c00483a503b207ec2d089e10fa6193c292853f0d82022c135824283f7015c54b805c83bb003c41e41d980ae014402e8a1f1c71056e3ac87a880bb07640ad86c303ba0d6c02b80090d7e196452e805100ba0d720eec1fb00ae056c00481d914ba1f4c028805d001a003c15f81dd0b4e0df45ef41fb80ae056c0ec86c300121afc32c89cf02d605ea0adc15b04ae07ec11c8401076a340a11cc15b04ae01740ec8dbb16d6241448c83391b76015c49585231c6107ee0ad825703b207ec63286be83f7076412b805d1b761144361415b83b2032c4b9890500ae24ac12b805d03b2))) (q (q (ReplayFast.packedGroup 6 0xf2a24ec11f1c990dde1578376875f005c1d744818d922eda01cc6cb007105860928160882f164420b429d853214fa14dc65915f104be4c6811f853604ba039c11f00e50496092807281bf037c03940b9817201ca095c12b00e5029e0538072813f027c039412f853a01ca00ac015025d004e009812e88bb0ed425e84a488a323544618c33118d107e4bb8b51076e1ad21ffc04113010d761ff835c883b1acc5eb8e1287f3001c46a424f91ca093c4a143b7876e25da1f0c9350b2a238a1a0c60512e60d0430484f519490d061a080570c0a17f4705833b14810d061a086050bfa0cec1f080571c1628bc02b8ca287c31814519897286830d0430284808683182427a8605194a25ca090c12100e50cee1a080510c0e048c304833a868318144b9433b89ea138c201831194aa0a3614f828c81f3125428580f91b9907d634a82cb03362f82084c0bd09f2123207cc057128d00de16a8593006d039e06d82e9053225fc08483cf0ead001e4b78007127234ac47682dd098e28bc4ae8c1f0d3a1a640e089030b1e254c69281c9035607d4073838d128e11944948b23102a1f4407c857b074e2a2a003c96f092a37642638007059311ac4a3418182ca0cac35187c30d4905963548501133504261648109020e059405e818084e3131401e84f7197602f400842398a961964691880505160af41aa845103b2111c4e941e58b4e286407180d781ae321203ac2e9097e28a44bf83bf03ca05cc03a869507c1079644281e480eb12fc4bf83bf145205cc1f089cd05360a7403a41e59b1212745c2412d8b4e046607d80e2813700f404d40e5898a0bac6a740e3883e296a04dc05712ed00f6071809b01ca13ec27e8655004a04640048057007a166c2a1861b0ad606cc19d80430d2e04b413881e4825b015c11c837f025a207a11cc23900e6029c27241e597960c440078c45103e161c1bf8a0903c9038e1fc80e300ae14c2071c3f903da039404d8057004a31ec08c803d19c6107427d845d122a242c463882310be12c41a080e3101208fc486445d87f2039404d8057004a31ec08c803d083a13ec19e80e309c108b64698bff124d038e00485a901c626241dc84bb15261474116441d98f631e44b843f980ae009408c803d1a790cee2a186ac8137009408c8057007a28cc63d8cfd004a046400485a7131203ec04d41df85ce353a072c0e5002a046400486a5083a166c2a1833b134208e422e40e5823200241fc8057007a10742cd80e503be107422ec4e302861c2220ec0250232015c01e812687f315342a7807283bf1a9401281190012015c20e85a703be11741fc823883bf11243368d2700f21cdc0ef421f8296341208cc0e7023234ec63840e780ae039c02880070d5213146ae821f0a0d194626b81c105da2bca325cd510f86186c5e4427389b22482051c29906a6032c360844f18ce19ac68c82730fd20c6c19680a3025d191e18e88308c770d0c3648d6e86cf0b7c1b346238d9a187623289468c27197c330800e8c0738dc6f340e3802e005450184bb07620b9c24f84a302e2038a210c50f172d07560ea89ec880f369c62242a387e63532145c54b1a461964402817303b2080442c844b15ad00962dc802483ff0e4448688cb03fe23e41458a7e804b0a8c5e180250d3227c425d84070d5e108448681ff116110863578dd700d2118c5fe44078d3212ec1e4c9f107490afe4a18465124903c619e890e804b1364078877705461aa45e18bef057e17fc0a18615004a2bd460940a9815201ca012c02509c6137c22384070a9a2d7215fca490d5e2bd41d242bd8d8205cc35f42a381e2185c34c87c30caa12ec6094263920226c44a2419986923872078c4210d4a1a9c0a7869b0d32098c16880611aba0924349868b1766189c26384c10792177402b802518de194c2c480f10d2e0af40cc82a281e306fc02b8013193e03c40f283910a1214c435d8809101e1d9437382b1057d108635286a7029e1a6413180611aba0924349868b1766130455d83c90bba015c0128c6f078e194c32d8c9101e1098e0a7805f09fe108413184d7065d107e25d85a707722624227841e819b16bc06641a98d5206a43534601951a29445b1800e88870bac5a74271897616cc58a83b91912110c13845f794761afc2f8c17303b1177e3648b428bbb1a9460786a6836f15240db45d78a862cfa2e0c28501591686287892087971b0c3608c67070f113c0ec42a1938a1782146c2a100e506ee0ed85a5171635cc0b789f50d22153c0ed85a50b1634dc007828d070e1c741e581bb0d1907c60f884490bc515fe325864d001d159616e8b9a88bf1644318845f0cf50e3e369838f0da903be2de80ee8ac711ac232893d143624b229fc34f1ac914c629884d9125d14c62df869909763162297c5911a150d9618c831302d60d92295c41b19bd149623188f88a3f0144609450394be140c282c35706aa003a281ca5f0d863584294800e89b719841b044d780a214cc60940bb817601ca241ccd1135e01ca1aec35d12c11206004897288ff08ac409447d87461faa20fc4a3083e127a23bc8db0c56234a228c00f03ca3a5a222c5430b3a0b0e18882c280eb36242c68075011510c62c38b330cd901de1dc84a680eb05cc5af407380e601dc03a800e87df047427143c78ca61944007436b9282165c47241c78a4e) (ReplayFast.packedGroup 6 0x17f430488b30b2e155c2a581ed010e0224036873b145a29d4526877f0fde21a4708868519b2225c18e85eb0c4e02fc35585850bc219542954609804a22da2fec5a7116d14c62a58d32813714c404d458d90fe210c4c3458787321924247453782560c62286c28d063112b67138c7509c5129622a850d0a6d11de1cc80de884f16dc66243ef91821a92187c6f50dde0c3a1f0c14f02960fbc20180a8879323944e5890e86bf02e42474205802e154c1024307849a052c030420b8a8a082a164ce330c860d14559416b98be05aa0f8c54507da1814428856b03e2179a0b5cc1300a204d615d80690035026e09a85b302d6026c6628976826b05ac18384c112b20b244b188f30b2606ac4b8809b12ee0a141af87cd19020e341e4801b074a04d448443a589161f0c19583a487930aec03443a58532088c5e387c90632154c04f848e86bf23cc4ac8307013625dc3af88690302006a183c2c9001231b2164c1ef184e0e9215dccdb004a31ea09ac1c905aa06ac01b813484c700dc3e8416b804a25da009c16b002508162f185e70892101207ec31301f70d441a7800e814b0f84183409b813624bc05280fb01fa14c447940fd92c625ac072897118f60814118895910ba03f466542318bda0202116c5b30746287407e8814840b31ec0f68971036e109a07dc92f01ca25c44b5853111e6010c0db8c7b084d0296613892e8137026c05240e581f6039411883c8827313046d2410b85d2042a07dc205027208c4313853314b6077c07d420583ca04e609c80e50462189c2c386c1066e098c31482bb040a286c291801b0d9a08b2102c13904c618a449b82310d3213042318204857708c454a426384621a6426380e50272161c02b89430c4e098c29184ac84c7039409c85870c4e08c436688d10d321b0419b801b17fe1304492413981ca08c4313897100ae058c360833700ae001c2918a1b1252188c45640e581ca0fe409c890304c6086449c41df8086030a09cc0e51c060aec0ef8007008604e416480c312710b26072896f007a11ac16442bb898204e20d8cbb9007104e6072896f007a0b2423281b081cb18ac4b4862b0d5e08c415d80e508ee04e46b4862b007a0aec70180e50592010c061846b126d04e64808219143624da072c03d0592380c11882bb0a1e18d431b862b0c4e042c07282d105d223ac48081390e8e1c1458342bb836218ac15d826383de380a09cc2dd03560a1436488af107621dc13189011d42202c40784a516961b9c19381388593251c3158944846308c42d38e0284630d7c01e85a704620b244a184ad88d624d2164c35f046200f40b18629126e11ac4a242318b66169c2c686270a46006c16484ad0c12001c69586cd063e32d42fe82308c130b242df860789760bb434e45fd8c521b3465a4205840a2492144c2891201040e26281470172040a164c58d183e283c16485a70b6612b64a789510c52254a164c35f0c4e1b041a9801b0d7e12b41b08337007a169c1b382c912ca23ac366839583560a141ca42c9967a0b243148231846223a22c6c9710b4e161e45c896286bf169c4b0835f12dd117614c8bc708b9120e5a8896088bb1f2464a848302560a742718b7d001e32e458641f58532036c6258be103ea08ac5a6845d1afa111c2f4453f8b562a72222c46b127906de1d185b309820fa41f2843f036d036650c84bd01b2111424f45238d7e1b041aa83608a0f26dc4d444f9848a0c5a230c02512ad10ee46680b31241107601289068827152c3e443d586c2326c291800e879b0d1c3f841078172041a162cad701be0b142a6858c86eb16940ed858a85831a54160436383c60d8c64642c38a42147400740d78946127c06c80d705850cbe1de811e82d30cbc0b48012865f39bc0b4801485e314dc29d84130d0d0a2e53d86411abd0a062cf805484e3246400dc91b00360a04485828b04e2243a145c2811841033e067828a8503309c00d4271807a152c23a8dd70b4e038a11ec12f0479006e00d843a841716cc53641b78746108c2308a6d0ae6017c0db401b93d610ec26c801a83af2c746b5401b87aa245c14089131222237c2c9843b0982006c463869d185a0b4410588f517d20dd448d873b02ca29340eb401b8876245c14089130036015c487820b05e2180413842f189821a7407482ec85030f54366891680370f5448d801b121e2f4421d4219879a2a0200dc91d1226006c26489170c5e10ec140841d1012202c57e8b4b05e20e9c197891d050212a448b862f1222164446384af121a13646b589e5043236c402180e10bda14b448a8441081b2f1424e401b923a143c489843b1222103446384d90035103648b8913123a143c31786c70d66202457e82f1074e10ec197ca3304322c9c138c46b1219082e48a86291c79042e262869e8213131408482eb007a09c42068cbb0c16087c197810b0492082a21dc00918111076287841c84bb076c09782ce84b710ec12e86fc8037245c317828111be165c142882310be1acc404880b101a203c57e8b4b0f7e1b9c7198db10d06006c6b185f904b5138631b83450d69060e17284bd03050f56012891a8503246c48c86c9004a245a09cc597050a2ac409c83d50dfa0a0437243d58d9a0f520ffc6af03fd0a3e366828e883f382c20f40a380ae028a01ac057006912c63578dd2894b0b4c31d43cb804a)) (q (ReplayFast.packedGroup 6 0xbfa113c3a3198106ce2d78c5682f705dc28d4171873e33020b7c62f08661acc404880715fa1f742bb843717a502660728c3c80ab16dc0188cc6809f0a640b7800e802f05c404c80170252015427b803d191e137c25683fb1b42013c2448d5d0c2e1aaa02ac1710132005c02a812900f2015c4b9817b044e36841cc81b2844f01e4094817112e605ec02b8055013201ec2728b5907121f240d9c09b19b637441f183b7120e255c35b82d3098a2024247875901560aac6948e8e82f70b0c0bd8d6a82e3026421c84030aa2323c27a82231c960944698416f86a205e205cc4c112e50266094817109be32dc094817109be13dc6e58057051a34040d9835102de00ec0548487017202620b8c1b3051a05cc0b884250502323a0d9c28d00f60b1c0b9812906362bb40b04055836601541138310850304a418a8d0107fa3a241f08060844f0a0419d8997044e088c27a4281873a151c00b81b300aa04a414084891b950a06308828105dd122600b807909ea08bc64784911a620fec6ae8aac836704a403c8331036613d46e58c8f02e61224248831107f6100c030822f029634c2188c33106220582244c39d062236d20d9c12903660e7414683111bc234020d9c331025206cc68086950c2216d4177c2ef0ae2094427c41b380ae04a40b9835109be182427b859b0b5a16d456a8bfb0ba5015609481731b9612240d9860900aa05cc0948dcb09121f5c0d9c12902e6372c0b785671bc20e7419d828d036602a2244c12902e6137c6e584890bfa182603d86110dc2151c16345bb81b616ec5f945fd8b3a01522f2c93b1cae142c02b89488bb7134c21484ed038916360be81770e42053201bc0370ec5162619485da8b0b263c4d4457d85c20532230c46112a515ee12c814c861f383c2bc4045808a1632178c045061d00ae015804505e10a8e022802b0545096e022802b04b50e3e022802b071d04ee022813a8a73011401586448a5700ac29c429780560a5a011c0450056008a28dc02b008a28d2289c02b0a35121601580450909135601580451855131e01580451a8912be022802b1a41125e0228d38885300ac55b441d80561cfa20dc02b10e10f7e0228c6a864701140158322874300ac6584365805601146024005805600121a5c02b0da50c06015804518850b9e01586d685c300ac36742b5805601144c2426b805601143804259808a00ac37e42438056011436f406b8056011403541f7808a1b720f9c0450df10136022804c838b011437a418f808a1b520a6c045154d042e401841b04090366366841d1205035e2de83de811305a42514087897a0b841dc88010946153c12c402f838a0734474402b805621fa016c5ab077212f406b402b805a219c015846310c500ae0158c2710e500b601581ef10e500ae43f802b01b20222015c02f005635c43ec874101b221bc0438d710fb21dac43f802d10ce280c16882e70569036643f802d18be219a044c86f0b220362018cc57036a1f0a016c02d08d621aa016c87f00ae221c01687ab0faa036401780310c5e15f2016c057110e14442ba8009011200b40188497095e214c085885b110e00bc01682bb14fe0d0c58140d990f600944414089811216cc43f408990fe163c01780310af61f643a085bf10de163c017802b010f07dc42b40858a92151c1af40838b462a441358a2280db163c2b5897a80cf01e403d80fd06c9011e4a380251291011602388b7008a13644474047916e019c00480471145019e45d806d00ce22dc01286c9116501b6022888f116e090c0338045111e22dc043808505a20bac173888b11260d0c1b9877d0eca267c15989df113d019e022888f116e16a42148047143611ac44f406587720362031c3a102990126071811e808b22dc45d802511661b34022404788ca226a022c8bb031e22fc02b842900c601940238067008a012404188a1004a22cc2ca8087010a0224036862701ca1b0435f850903e6226c27487bd0bd61a9c2ee805f138a17941808cec83e722ec0c788bf00da189c3608337004a0394043806700ca018c0248045008e13044f581650d3a135418e82d11c7d01b645d818f0852018c032804700ce0114024808311420094459859503da33643f787f514ea2bf43df81f31616224c60f888b05be01b20f9c08913d6317c44d8c1b113d063e45d8025116607b435786c7031e229c4f5816a831f018c032804700ce01140248083114222ec01288b30c5e165466c87ef14ea07b42ab82dd00d904e60c981b881c70e642454083916e131c023804900c601940338045010613541a581a31802038c2cb858481c7011c033804900ca01140318513010e022437f8a750fde22ec01288b301ca17b433f4083869617f4295859d0a86068c0f680870106022445988b71442162413b81bf0272063c44d816b01c6213c357889f111610a417186cd18362ca40f945fd83da0ee42fe88b7113605ac02b8c108bfb309c45b452b8a5622da1a5c8b71176009445986cd1176009445984c7007a228c02380670092019402280630a260d2c3f787f50e361efc50288a70b3607bc44f850b14de30922c2c8b30a57009445d434b808e019c0248065008a018c289867301ca021c044868119b217ac2f6858f0696229a263c8bb0bfa131c66288a6898f182445986cd0bfa22dc29582d105c61a7c263888a8a57) (ReplayFast.packedGroup 6 0x25842558a33183e23a414088ff050a0b4c0d5824f0efa1eec3f78ab1094a098c5c485eb0bf200ac353802f067e191a131c6af01ca170c29c82670e72099212bc92501d202344a7895d1a56316c474828105a2093c3be87ef04ae189c59585231b2d095e142896100ae368c4ad8b890bd61a9c2ee831d16f60db429184db1a59093e474894f035620dc38d8a750eb2157c44a8bf905e1023602b89eb057d020e041808d001d092e0da8c568473024c159401380260c6211acd8706c108963318665046a003c2c18d15065e129a102c251077e0b1425341e582361c8c15a401787ea0fc4107857c8023004446c8239002e07946204011840a25dc3658017125a08940084239802e0024102892d002311940084231898e0532103c4350047096471a4017949208147058c2700460814118895712c2005c008848304722c5c103844484731f54405835c840f08144bb8231098208e401188f112de0a1473f804312ae25842c88483074e127c28486b310162d2c5c486831bfa114c2064023840a005c008823112ae25bc4b08591090613046b48907076e107c2358809127a1d9457e87870f9615da00bc4d9040a08c4260895712de25842c8848311e23a3c6f28247120e081c14c801712c2081411c88d908ea08c44ab8977108e00ec22e87c909ea1544111812b0a6e0a7418e800f188e28ac3be80231279091e1318b0a847328cc6168238811705cc045423984720cec10285b904d908e62d3833a806f00dc4d44225840a25dc112892c8463317c4f58c40844b014450b801a84172aa45218ac4841316443e887ed0aee2e6422f834b1955065e1378196840b015c02385630b7e08242dc85a70b66255c2c7820511e225bc142890712c23a3c42480ad0c4e148a104c5b90b7e16cc1028601040f37fc0728224840b24f402b846b008d07d63328a1b06c216046b541e980f20d5c0bc41d3815e02d42be41a982b224d20c3c34104150566288850b0136015c02341498a021dda098c4ff0f8613dc6ae813103d104b62b0838d06bd041e27f87c309ee088410240f18f5e25ca05ec0bd02921fea073c71104d5035621983ac8187069c1bc80050f11020e02082e5010601843a883990122074c06a81068123081c123820881070e7c22d83e88103168c32780830495011e21c894104e6239421f89470d9a056421f894704e6239414286cd129610e44a080470302059400d831d03560b740488d6f119a0ce461688fa808f252c00880810d5206a40a281330d4e17ac490843f128e09cc47282850d9a011c21c8941105e06ac16e80c3063e0c9c00d8a6511f6039c38d8a750eb2157c16b82f081cf252c00880810d5206a40a284391282011c21f89470d9a09cc47282850d4e17ac0d582dd01860c7c00d8a6511f60c9c099882f0efa1fbc5588ae90dca0e8431386330a4608e44a14081887e251c13988e5050a004436680470872250418e80810bd606ac16e80c399ee1df43f78b2c810310e44a08011129617744e2829b12860c7421f89470d9a011c13988e50356020447d86011825020616e8285015a35bc19b83fa808f09cc21c836b04ad004612b894b01361b1c13980471242004447d80f10102039c0218b570186061c209812c830f19cc13988e5087225040acc945027303946d1412d84e6239421c894103560dac04d89430c5e368c359894510120e9438d838d0ac1030e04d86c70ce6011c490827311ca10e44a0850917ee1f245c980c30aa6250c4a280e50461039e04d86c7008e248426282e901ce24c45fb827311ca10e44a081ab124220bc43689430c5e008c58f40f184e60b744724081813603c400d827311ca0a14363843907522502008c27301361b1c15788e505b2093c21c8941068612044a2854b050a19cc023892100221f0c306808106da0c741e480bf044620e41c9829502720c42040c34304e6239416c877d0ef21d944fe8a810d6a24c43138425017e006a008c27301361b1c15788e505b2093c21c8941068612044a2854b008e2484008877d0ef21d944fe8a810d6e24c42848bdd16ca10946b5837f133a006a008c27311ca026c21c89410902251414286c7008e24846b1836d119a0c742628011017a1232023c09b1296011c3638273010223ec47282d5049e11d40f78c128103252c04d80470d8e10e4139836b030e250423a88e5105e07d4466843b010204b44a14081850a1b1c317856501021c5c3bd87d10fda17e45658c471ac638cc341815906520e820fac047013609cc4728439128201d417489430c5e0f246d181f5128909ce13984630a6624c21becd6d07c9093e47d837d049d1146299822d02d50b6e16d8d630b0a1de221fc025129510e662f89eb1825095e023894a81230c7c36688e50122095a03ec07d00f20762151c213041e0a8a219c78f04d510965e68c351815102e08f80df17c10f961d183e507d210fc618899287f7189c31786c101350f8e2838cdc87c334c4296422d89b200940db822d00850e261e580250bed075e0eb89d6806316dc28089a100610d662938c9a80bf017c205417189fe05c219dc4c50d310c4635582530f8503e607c8938860f0c1c35442ff896a123210dc98304350bbe00d833d11221142116c22d036d0b1e27f8615073e38b2161c5090a1e2b644a442818502165c43a428191da164c4ae425186b2)))) (q (q (q (ReplayFast.packedGroup 6 0x256a061c2d308ea091c40d88eb0bda11c423982090f8e1f74591855b01862f8a056cc5f001a03942998011007a011c051824d0196004c06c883312a2254c473894f1cc60b4c0e48cdd015a1f6450381a508e21d04176847305c207e40748cd2819714cc0098607000e0034072853318be092c30140a3984e092c028800d0026036400880251c6e028c04d85a10642042c29980ca821703940b5882a8147140c48f805100e711ac023400d801a004200ac70701a10036092800d0576028c00a8125001a026c0098073004a1a9c26b831d021612c4359854b0c4e0912085c0510026036440786e703e20d0c169836d050a3122006c523001a136c36140a38a12042c05181ea82170054028850f008d032e51989d881471afc00686c280e7028c351860b00e61a5c30583ef028a1a8c01280130216175418b8279001a0494099807b089e113406541338baa0054028866f07c22622006c65f0019042e0858125802a147a085c28d0026028c351801507de135c3058145024a01cc2918d83021504960cb8dad062d042e14683b10c1604cc30285eb004a00540288013024a04e40a882bb021504e629680ca824b009400a860518b60b44028809b0026036430581330bd601ec06585090976128c15d810b096203141a68b3680e71a54039410b808e026c28780d909622024405871b0eca2d2c0f88119104e248c49282d3035216442978249074219ea065c49f094e12fc54f40a381461a8c305847f028a0fba051c01500a208ac08586a48113088c18983170d2a0a347258997070a0222006c35706aa003202fc025002100560c0801080270494009801508ba13dc0084015802600f400840138022004c1a980150cce04940c080a2802b004c1a98125053200540cd805f0d82032c3e18181089e04e419587a50019017e0cd80150026017c0a7835305321fa4532814502d20b3c13781e7134a08ba0cdc015024a0a640988010829f053c19a4015802600441a981250d82032c0fe818103ea198c1c381fb170a3682009c1251ad2004400980250336005420980e505760686023846b0609004e092829900261a5c00a854d082612dc06f89d70946368464b40158022004c0cd8125053200946b484c10372038c00a832b0c1a088c129821b0529066e008812505321a5c2a1822d10ba13042d9837c80270a644de8e95024a35a404d80470a1e066c00882bb01360094132801304ce095a009c80b1696201c3ee8125053204c435580130c1a154c0de81a084cf0a64196830302d20b3a132c7691d45095e0cd82570aa611fc2b481a084af004400a81248027049414c8131004a1aac5c1801283370a640cd8696849b0044012828108c2253c2ca88e6824b0494008424b80a20462092c051024a304a124c62f03e109166ae86a3054107c630e8928824b135c0288125048a16cc0f84245848a140c051424588a2049601284d700a2011c07a812501ca028c15d84651055049625d80f500a21f2401d85511726037c24e83b5048a01e41a881250f5909160068a510a5901ce2a885d900e60c620fec3ef01450466232804681eb169c07a811880cf05dc1a3836e803f007400f82a480270094072803d05321aac2f58013041a17344b2895b0de635a4475401380260c4a00ac0a3007a0a640fe87c30a0204c419586970d4e1554122831900ce00520fec025185a0a6435286bd170607f2051c025014507f62608c27092600a60478649005107ae04d897483d30fd41f8857c81c71f0c071413d882214ec0a6813d06520aa20f2c18f1555058614c87c9134a153c2a6816101be21e416741dd896a32ca0b9c4c301c504c62808130827305b40f44047808e2522071c0e30271055e2db824a826f09e40b9844f001d020e26185bd0105025618f877d0ef61d6438182a905f238041308157012a04dc0f241c18e9a0a1a0d9c6c3137609420d0c29f034102e60088972803316742a18a6d0032181405c4019838205241d1859d0a86264c26087d714da06cc68b8cc7003202ec0ee40198b3a0e8c0e081b3151e0ecc0f581fd003102e605c899283d70e8c2ce854314da07843b0843d084507062ce854307462a3c62981930f3d06ce2ce854314da183c61389728293152423e4139891612341cf80bb00c1041e12b87ae81e3241406cc0f109821a7408380d905d904b6100838881e303c40f78c2711f2118c47b410789b223dc29281ef09b203c647b80090291036607884c50ba21a6446e80d90b72070447e812d120e0604083412d920604e4480410781e2131451788ff038223f42e888dd03561a642dc89030b1e23d4144889910d20a442f5875b0d4a26b4083812c81e329f447b80f10293119447d40f185d6036402b8051121222c447a40ef92e638e434780571292093c07880370d4a2d4c17f8c0c810311040e68080806f095c48c8057129205243e18249049a00dc07786e90d862fcc60640ef94461b0432b81b312aa098c47780ef03d6066c6ef426398d2187a01bc7c30492052412b803704a20c244dd40378292382445a8037001e2f940b98057129211ac3d3893a806f241419b865710fa1a2c2de85af0b460f6c4778955006e257a12bcd491785093e3478057183907363e9864f14460dd422582508353073419f82b0805f03a4046894f12ba015c4a18837124a095c27481a9126a) (ReplayFast.packedGroup 6 0x8cc0c5815281eb037c16740ef863e3952003c00715c503ae003824e81cb001c07740d9800e098a01bc007006d032e00385e48183001c16140ad800e16ea022c007008901b6003806c814b001c6ab40a1800e37da04dc00708310256003868e811b001c7044079800e37ba03ac007194501ce003888080bf001c1794059800e23ba02bc007108501460038966807b001c4b6402f800e24ea014c00712f1009e003892a803f001c46b401b800e2552009c00712f50046003895e801b0e641c54009800e210c48c8967022e044c0f44007803e001c0748010800f007c02f8007001a006c014800903d6015c0b180d90672004c26c83c0803f002405281ea8023001c4658a330025002601480d9001a006c19c8013000e017c36580090efa20244488dcf14c6110c46540098052036436582d3001a006c18f8339000e007c013850f0a2a00444658bbf01d60022008c0070026009c00886af17ee145c28a850f003e00a406c800d00360ce43b282d3063e1d64154823918161b2c074810906ca32fc48f89a30e1e2fe40aa4027800e007c014800d002628cc0ff401f804e00a406c82d3001a006c18f875906721d941548239003e1b2c00380f914d2203c3738589005e00f423a846d0a5500be01480d905a6003400d83390d960c7c534880f0dce0db413e8aa902ea1d641538765147206fc60580c503460aa40558013000e0bac0828203098a16a40964027804e00a406c8013000e24cc10c8a33119d009e365802901b2003400d833900a2009c5e6802f1011009e003805f12721abc009800d17ee00440138a33078100be01480d905a600343b28a39037e1d6402886cb00360c7c19c8013000e2f340ff880f005e1b9c68840518052036402f86cb05a6003400d831f0672004c003815901f229a41fc8809101e2c1c3ac86e7037e00441b6827d005e00f40138072807b118c092402f8b6a0bac10181a3054d004e0098050804f061c01e40138026309c01740138026017c003800d003600a402b8163140223a43668c33011a3972009c011002600a406c8575001a006c02b804700be001c0b1802f004e059418e8c1908d6238a009c05700be001c009402f800e0e5c0284009812a2d0a003c00d0052036402f801b0a6600bc613833905a6281c62f82ed000e1b34004894f072a23a2004c02901b200bc25d80090a66281c17683d500f2051c12a805f000e1b340748c5f14360b4c006801b067211d402b8047063e306440d88e700ea031454583a7079e0ec402c810301560614154875b0eaa1f543b68b1705f618c41804075863e0ce43c3820b0ec605f4526847108e614aa017c533001212ec01481ef18be1a74176805700520364006801b00be3494366802f063e30646244009801a006c15d8069001216fc50d4009801a0aec00d80691a5607bc02f800d0052026c00d839105760024023850f0182203c373846507ad00a6014847500ea002408c4075819600a423a80f48053032c014807501ea249203ac0cb00ea028c03a80ad0052003400d86cd011a0c7c61688d102fe0b7c26c8ca7149e0eea03ac029001a026c15d80751cda30b402f800d1bba1df43ac84d9008606dc1dd40758196017c03a80a0815b00a4065805f000e257449480a19ad2077a014c10b0022032c11684d900a2032c26c8575049a12dc157805f001a015c0238359185a180434e81d704a20d9c09385090a521b04530850113ce161c08f82cf00520314247838d015a1b3405040ad80be003400d88ed19ca254a050c05f01ca0d9c006801b0142230c18688e702fe17b42ad87c50f9a1f6c3af8825155e02b2050c36708e611c418f828519ca233c050895108de1df405887590bde2abc191410b8196017c00689291c6e12ec5388dc70d3216cc30080e51bcd032e065810b025b0024609410b8216011c02b8011007a08f4028412587b2247a085c0cb0992304a065cd69019503e619e8c38819730b40658159014a017c006801b01360aec5eb8c3705dd032e0218c2700be003400d88cb11c624e418f80f90efa032c3ac8869126503e63668c4681db015c02340c782fa05ea061c5db09d6134a056c5cd0546172a051c235044a08143624051801a04d2013c00d025900960c88240801b017c00682bb00ae02b4009c6cd02c500360068051015a304a006c05f09b2003407280250aae02b40098dfd007a0682009c0a3004a0a0400680e5002602b4013893901f20f4c052c05700e5009e008800d004a009c056801301b21b6406188e2804f0094051800d12b6017c072895d09b21ff2012c0a3004a07ac013805f014a00940f580c70021032e26085b307c9031e02b80ad0146003400980d907960cdc325816312a20b4c1f184d911cd029605680a5182a004c32840a580be028c01281eb004e02b4006801301b2249c494801107960cdc26b82d307c62382013c08d129d0096056800d002200f460980ad0146003400980d9068600440128dcf101e1b9c4048afd0eca00f40b186af17ee011c0728b6f0f0e03b416980cb126a24cc49b80a50352072c2c4802711962efc6a1817f018e0c7419381e907420c2c5618a568197004400680c3807a01ca056c05f0a66004c06580ad140e0bb43668006815b02b462f800d01ca14cc008803d008e028c12680cb096e125400980d9140e0bb400380c30ffa)) (q (ReplayFast.packedGroup 6 0x12d428484a903d60cf40288011111a203c373807d0ce2130c00f817f11560dc43c182e304fa114c02c85bd0d1902f618e810d00f1020e0f58271067a054c355831d01ca02f406b80c1091603840ac810d01ea00bc0418a6281eb12e464540e184e20c7407281eb0a12111c07083c703b2003c25c849b0932007c07a8bcf07ba390207ac36303c60dd4160805f059503860a580ab03d609c419e831d01ca051c0178a6310121d6407080ff02022da403480670b4a2a72070c31d01f2007a06bc1631c46011a060cc7516b239e40ac40bd83d6054c355831d01ca1244246807b02a6011c08680c104e20cf435b8083900e1c0c03c407b98ea396c0ac8beb02862da2001c1530d560c746ae80030056007a033c08d055100ae2618a44800703940f58003066e026c14c80e902a605c4017802b0f92153c2a6812b007305e403e81588057014400880071baa201c3ee82c7073e0fac24885cf19162cba011c7c902c2153c07a854d027604ac027400383d604d40b8802e800303942ab80b9004e01440cd81eb032e17d42f985eb0a1e00e413881a1000609541a286b91012203440787650f7e1b9c011802b001e0004074817f0a7612a403981711aba1aac092806701c23684250400183d6143c1a286b9101e1b9c404875901ae007c1388057053203ec00082d1189605ea015c1eb0a1e03941a286b9101e1b9c40687bf10121d943ac8271004e015c03d802b003e035c00082d105ba01642618083065a02f435540018eb2000206bc057011a0002015c0e501d205fc5ed853b08a612a40398171076a357435581250056019e07883dd174e0dca015c7c90946037c1c18bc501ae010a011c1eb0a1e0d1435c88070fba014402b84ed038a132c2e782110851000e0d080b9004e00e40cd81eb0a1e039402885f50be6015c2f5802307e61acc40488070eb21f742e7802b09ce13b435581f703e60c743858749042e000c0c482a7055a0b7c05b402b84e201441f9842d0a1e1acc403871f0fba134c2e7846b021a083401781711aba05a418c800d8d2a0a341d8800c8047068401c8271033607ac28780e5017201442fa85f30bda015c2f5802300222e5c406880f0f7e1b9c033802b0366295c0f284590f3a1e8412c8733022211ac259816b068e057c06480f082d7143c5cb80570366295c0f284590f3a0964088846b005e12a4407829902d60cdc07d815f018a2a220d9c17d02ee15ea0b5c50f172e201c38f880915fa203c02b8a5703ca11643ce878b04b20d1c088815f09a603141fa846b075a19dc523406780ae139c27686ab03e6063c18e8753056a0d1c0bb806706e20b7414340238aae02e40cd81eb0a1e039402881970bea17cc2f685eb036606dc0be8023068e090c3d181eb08b2295a011c17d03d6143c07280570d72203440787bf005614f4254802303d6143c0a8811102be0314235802f094205ac25141b78bd606cc2878057031e0ad41a386b9101a1efc24241b38a1e015c27384ed0d56063c18e82b502a20d1c0bb83c70d72042456941a18aae02e4013803904e2066c0f5850f01ca01440cb85f50be617b402b85eb0c4e18f4003863f0b8a06840d981b709a6139c27686b70d56063c407831d02120ad43738066836f039438f88070a3226c401780c301e106ce2e281eb0c7e143c0728057068e131c0a684ed02fa134c38f87b9100e081c29e41a180a2066c0f5863f000e18f43138557017200e413881970bea17cc2f6810d03420cdc1a3809b04d60a6402b846b08521f24017818501ea05e20d0c1eb0a1e03942f586b71012203440787590f7e1b9c287805702121624000818f177e0c7435584e709090426168808d05ba042402c40018002162421481c4818736043e44039833607ac01c819b03d60cf40288703018617240db40c3833607ac19e850f00ae01442f985f503661f7438f82f50b9e085406182f7034106ce38f87030a1e18f431f85c7036613b40c782b5022a0bf20dbc4d105f906ce31e863f0b8a134c08a81130af50696381811305f506860f582710bea17cc02b81a082d70efc0b541a1867a068401cc8070071068638182f91c02085423884d48337155c0cb80b90bd6066c01387af006e1a920cdc46501d9065e028803d0bda006a031c59d0a86018a0c8c0c500ed062e076835902e212d412880e30d8a18341b08bf5043a05942a885e2830f06cc374836082f711ac01741758d923a12043cb47010d05ae264852c82d31324204416589921012023c4e3008d058e26e804682b3137c023412b8256011a090c121008d055627e8046823b047402341238246011a094c129008d054e27b8046829f13ec02341478a42011a0a2c401008d04ee28e80468273100c023413787fa011a000c001027504d63658c38810f00b404341338b620f12033c6cb00cd007600e81d282631b2c1e6412f8d921382010c021071d03f614c80fc825b09dc20341278b3a0782082c2e50209049614f81308233153c0ea410581b60462048c0410b560242045cd1b0116041208cc1db1ae60b3434a811f077a360c09b84a682171394023409183b604bc29f809118ba2e2a084c5a503b636bc53386950375041606d82e5059503d634a854f03c6153407a41038a8e152406f4097811a09c401e80f1113a0c7c1908b07100e203c38186e700f20be42c4836d012e) (ReplayFast.packedGroup 6 0x3cc094857e81230b94048410f9916043a060c0c10919043e0238c7502b1030606b80c1091504261ac87a50a0a0d846d48b94816f08e405b4103807a014400883390c5226e207fc62100c21f0c246814b0d5503ee294836106b212d45fa84db1ca6038a00bc5c30002015c2e580170b9903e663d842103d503d627981f70f650356000805103d600440038b970af22b3c14585cb0b9a145c12f837b01a903ce09180ef108204aa077c1390aa21782073c6950aa204ac18c40bb8bc204dc03040a98a862a1204ec12302b1021609b816280db189c684405589ce058a020c123008d00961d185b7017200c4663802506b615bc30c8306804b02e40188cc70292151c05d89a10d49008e18f8aa28007006c2d8805d0ada1a542a380a8800301442f580010036000c0f580ed00460044073803d017218a406483a3004a03c402a85470082130c0424055874600f4008835b0ae201b402c81a30b81010600f804109fe00c42358059005e0b6c0ee8337067209c464582748083089c0bd40258746017c2db8157029200c402a835b008215cc355817319161a5404e821f0c4a0d4c012831a80bf03b40bd83a3096a378c44480ef00be161c20540ef896a2c9c1d8835e815b02b462640eb81ca2c4a073c00303d6000400d80c9017203866ca80371675032600181eb009e03b2031c5430b320ebc2b540238002006c2f580630171000e001800100361674000801b000617ac011404b83b610c2011c543102e02e2001c0230002006c2f5804f0006036c05c40038002008c001804f000e009c02880c904e203c40f680570bd6039405c8b43100e203c233870308d21b9c5738b4106922e1c17c804b042608dc10a85ef05ce1634257851508aa295a064c2710002008c001804f03da01440088007004e015c15780e516860cf4403880f08ce1c0c3738469063e0be417d804b042608dc10a85ef06960b9c2c684af0e6a0dc428a81cf0cea1b8a025c46905f20bec1098237042a106c173874d0fca1c9414385fb06e2012c0bb811a80df090c02287990e19013e23280268007001c0088023004e000400d8c2304e20284027846505321f241988547020604ac00181590276038407d8d928007000c0648bbc809f016435780f1013601ba001c2990f920cc40018293009e03841da833281b7354435380c9829e3572037c1c901e2039404683aa80bb15245b940418a8e0e742b54023800202e400d80230c9609c2011c0b901ca006c01180311161008e60180b8800704ac2a386968003000c138800108ea01440cd81eb0bea17cc02b80230022001c2348463005e010419b80eb01360d0c1a283470532017400f80a502fe03bc16f80b30e2e201c079806f01ce034a02ec0db1a36312c167805905a206fc2c981ab0c7215e2020c04101e20004233846900a2066c0f5800300460044003846508ea17d402b80eb111a2024403875915fa1f7402e80590b26070c2bc857705ce1d143cb8cff0b9e10dc207405d8002118c0178183000201442fa85f300ae03d2020c001033607ac01180070022000c02885f50be60abc02085150d76202440387650fba017404682b080bb07ac28a846708d2001c008847500a2015c0e5841b05ce05343a284f119fe173c21780eb02fa295a020c463005e119c23484650bea015c07c85170d76201c3ee804103960b9c02e40418a2e1aec404876502a20c3c15c82b10b26031406482d100b2007c25e8041195d03e62328057092e03fc3ea880b01f103fe23184670be6291c5648559075a1e343c8872d083a090c1fb82110b9e06343f140f981ca2232011c00108ca0004050800304e2066c07c83370046026a07cc557032e000423a819b03d601442fa85f301f21df440480eb01fd03be52680ee820303841a7802281ff015c35a8a3d01fe189c31f81b3029a042471540ff8262131c35a40f98bea17cc02b8759003a03d600f80ef81660b7c5fc800b08360532043c759011a11ec005841a809b11d4052801d8b46021a002c01f00ee03145654003800201440cd81eb0bea17cc02b801d0a12143c28b8515067a03bc3ac80f501f20ad4109846908ce001402681f70f321c9c207811b00061f8a002c46708d20c945bc82f9034e1dcc00287e10f32103a07cc759031e2de40d3841c81eb1d6431f846708d201c2077c05100ae1dc43ef80f505f203bc192823081eb014402b8213042a107415a40ef85fa173c08683eb021501c602b82b5008a063c0d38b78803b01440cd800100e20072070c1470276003a038c07103d6028419e80830eaa27f407286b6810711d40758bff10d2007c082805880e315d40f585f50be6015c07883490106038410985c70d7611a4231841d08362024403870f0e6a05343ac87650e060c946318b8700e20b5408781d101a20ae2070c475017b03c41a482f501d603bc5e7408381e20bd423a81a701d62f3c18f815b101101fe016801e803b01440cd800103d6004403f80f1033220242338759101e17d42f980570106106c00e814d064a019a041c215034e072c0c6407f833600040f5847501d601f6034833d17fe028403dc183003d000e37d82fc8003155c05c80270336065c2f5800102a61aac001808300fa1244246807b02c6011c0b6807e80fb07ac138833d01ca0144008888d100e1c0c18e80d70182122c05e8159088e))) (q (q (ReplayFast.packedGroup 6 0x3604a8031011a003201bc50f0a2a145c01882710426119c037402d81f22d0c010c03104e100660288015002207ac04c80010012009c01e8057012a006c009816f006e125400c8809100e202c406871b15fa1f745a5855b1582271c4cc85cd17a619f41e18269018e1e34395872d031e0f7c67f8381016a0ca409f4019801202540f58015006e125401e802700a2026400d80110002004c0b78057006604bc09882590dd605d400c803f0306007c052817f052e0b7c05987df01ee1bdc06a401583d60264000803d012a008401d880b1696011c016801500b20a14021402d808e00ec40786e710162d2c0f580990002002401e8095013600e4052802d00b2023414283730a6a1a0201cc09b012a008401d8047101e1b9c01e803900b20a146668065003d00e60f580210a86011c04a8099007620243b2880b169601242c7880f0dce20343df8009004e00f464483b9005a207c22480388093150c000803d15d2016400a89ed005a322404d80f1037e04b41ee8191056d011e0048036807700840f5809900a2000401e8095047e00cc017801500b20a1401d80438d02114c5a3879f0086049c08f403b8fee1b9c654827105321e7a010c1eb00a202640048027007a015c04a801b004220244058b4b0aba016401b802d052e007a01cc01f02fe0f7404d8373051e19e4284850f00aa150201bc0a1004d008601e8009004e014404a81eb013208fc019802f004209c419e8035968e2ffc00f4021807a07ac028823f005e025404c803300420ee42d5811904f6076c2a6858b0252037c622834f04b900ce04d86b48063354406d8155134100ae1b9823b06dd009616f808d05ba007c0488058804300f400cc051003605d402c40178c1602ea00ac5430b3e0da40cf8279009500260728009002a038413f8019002200f40008051004a016401987ef15fa337402f80f0802b002413f8009003207ac0008051000e0054138833d13460c2c03483eb0062331c26880d6802b192c004400d83d6108440786e710121d943ac8057013603c45b785890396276c0f44009802a03b400b8009030e05ea004c017002a03b400482dd05be016400f80ad02f5002600b801501da00240bd8c95096a062c26d89e30c25002601e80090026005c00d8011002a0034138831f01da015c0008051113218a402c817b015a007c0bf8171096a02c407f828300b6161c08f86970aaa0614047848f071a156c3e287cd0fb61d7c5e98aaf19d607a200bc009002200540068271003603b423a808d01e20084009803d002e11ac017829100561f4401a402b84e20ce418f80570f8e2934381852f054e01e40d38048804303b43d780370d4a2d4c17f817a802f014400083390036004418f8057002600f408180470c52072c00b877b0fa21fb4398836d0b12117c5c0851a802f1c0c3ee842b0075002600a8009011a0b7416f8059003e0734048400980121dec00a800d04e20c7c00b8a230fa6193c3d782bd066e00dc5df86a5003e2d4c65e80390102076200bc015007a005c00a800d04e200243bd831f01da03c419c8865177e007c02c802d02f5002600a8009002f028c0154009802a006c0068271063e293415381a7035a21a402c8017001200f200bc7d30c9e071c01c40098e0600540068271063e03b4078833905f201e400d80cf04e2044c08b81150fba015c00080510012084c00b83a10c5a0ad4010818f09d61052024c113022e0ce418f8471099e133426a852b08ae32646648bda80770c04733403581da05c425a8359006a0594071860d01f62fd425080dd001d00d61ac80ed02e2059425a85530d2e067401a8ae10bd100e651187d3040217c2006c015007205c425a8359001a3574282803b01c6016c3068088808f105c4db81a8801b05c46ae8359096a041c07680ff02d200340844039802a00ae0bd80ec802b07ac0158475003609c419e8039092a011c28786b71012203c3ac86e710d2224402c801f0306023400a4047807212d40158271063e0cf400d81530182123405580d7028a011c28486b71012203c3ac86e710d222440338059003e0124045404782a633041cc84b5091a03040b88159021a050404f8669023a268c2a9822100d900e60158271063e0cf4065802f00d22f5c09a8809100e007c3ac870300f204340bd84c304e20c7c0a980c1008e0564246814503b207ec055816707fe019a015c1eb030200e40b88d5d096a006c00080510056143c0398809100e203c38d87590eca1f74373805305321f246c08011000e2a6c2e68059041a060c18c80fd19160ed4246848f13ca049423b40538a1e01440008057011a026c07885890642014c4ed80c508e627dc0088007039607a4185407394fe2e5c07880c3002100ae25a81530056041201cc02f021e11ac40786e7101a1efc065802f00ae11d40a9802b003e01cc16f821902fe03c414c8039066e2efc2c480f4821f032c01786b7066e026c14c846b00710416660810f091903d619380f4805700ac6ae86a8807306040a981051aba0cb41cf802b0922322c0478038820b054c35440b782460c52049c105003d00562878271067a0c7c5e780f1023606c44048807101e0c843b281a50dce024c05b8731002904a63e4854f0f9205842a6834f06a2037c6bc84a681eb14ec20880f48237019c07883d10ea9044609b804701e7) (ReplayFast.packedGroup 5 0xaa408680c5034602ac001400d80620012003c0f103d60014000809500662a0453f8007005e142430785990bae1e7c0548b59193a064c2a1860f02c6042c0aa814f014e04cc03140058012009c232800480170024027400583d6001400380110036014400480c9004e0254233846308d2028400982af0016007c5808509172e202438d8a9b03060162005c0570166005400685150a2e002a00ac3450592223414b8808801702cc16f806b008a1c4c00580d30e79004e004802708d2118c0f58057000219cc04a809b01e200cc6738809101e1d94373801301d202343c38b6f0352072c20e870f0e9e03440bb802a802703c402b801f07ba05fc1d581a90056072c20e874e801b2e5c40488070e321d642b28512800b00240138001000a0134014400580020024013809508c600bc002800d04e20404094400d83d60cf40348bff012500160138463005e07ac00d80950136023400286b71012203440787590f7e1b9c4ed800d0eb2015c04a817f01d6021c09e400581e2026c0138463005e142400e8027000a01dc38a80c5131e1e1a006c01d003d00060048027001a00042328030800300040068095084e01d2006c009004e119400980470012009c00085c303d60254006827100ea0cf45ff807b012d003600680008027005c009801b002200540048027007a00040f580950a12143c28a8517003209c4010802302aa0272011cd5d13360002010c14f0109006619e85df063e2024403880b0e361d6457e87031696119c234852f171a0be45c0825f00e1005e00080170b3a331200bc009004e119400b802110121d6400d8009004e00042e18047001a07ac04a8271067a020c04b401783d6143c06580170042203c37388070e0620243ac801b0aea002401380010b860254011800d0b1209c400c831f1c02019c4ed82a705f202bc5ba4021802a07ac04a86b3002a07ac04a86b5002f07ac2878001067a003413840158012009c01e800103d60254313862f0022152c00a8021066e005c04d40218022002401380a108ca00042e181eb012a00840068096804700940084017867a09c414c8465017e005c19680b6804300240138001012a003400cc03504e1005601e862f0022032c28786b1001a09c403a8bff00fd00361f78155029e35744cd400183d60254004803d004e00040288099002a004400c80a1005a2024405875916961bcc02c800d0306007c01184650041003600a8011000200f404a81eb0132014400c802d10162d2c37988070fba2f4c2e6880d0f7e20243ac8009004e155c02b8469006e00341388215041e106c39781af007211e404682aa80732cc40a684ef1941)) (q (ReplayFast.packedGroup 4 0x179c0ae89f2800f000c0028545000217fc04a8007011a07ac0788271063e22c42d8805d07da15ac06681a3036a0e6c09982a702421d5400689fd032900160018001012a00240f58027003600440078271067a2ffc00f8013002a0b740028058802b003c138831f03d60cf42e186b71012201c40787590e061b9c5fc89db054e11a41f3401383d600040018011001e09c419e80950012009c5ff801f0a122c0406540118036002401381eb0006170c04a809b01e20234008800704e20c7c35b80bd1012201c40787590e061b9c3d48bf913b62e1c2348b74800f000400185ff0026000c00085ff01e6357423f801d000e28fc11480e71bd9001e6ae83170446001c355401181e2023404d801b0012009c0f580570006000433980950a12032c28a8517002e0064008801d04e2036418f80150ee21df440482f906da2d0c130823304b6070200ec5ff01e63574006810b044604e42864019800214c400140178a12008200ac765092e0dda007c5ff01e6003c009c14f0221003e14e82991aba0c5418c83510446003c030814502aa0102006c02102b2001e0aa806080070024013846503d6002401380950006003403e8270800b060c0504003800200143078557012a026c07880071012201c3ac87650e060034138808d00d20c7c7008bed054e) (ReplayFast.packedGroup 1 0x172000400580ec8003002c0018001000a001c52a85450bfe047c07781390c9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h41 h48 h59 h60 h62 h90 h100 h122 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u105 := (R u41 Z2064 41)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u41 Z2917 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,Z998,Z1892,Z2782⟩,⟨⟨Z315,(R Z3974 u60 60),Z315,Z315⟩,(R u32 Z1172 32),Z2135,Z2883⟩,⟨⟨Z569,Z4072,Z569,Z569⟩,Z1456,Z2374,Z3385⟩,⟨(R (R Z789 u96 96) u112 112),(R u65 Z1673 65),Z2626,Z3618⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3910,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1037,(R u70 Z1946 70),Z2802⟩,⟨⟨(R u65 Z402 65),Z3996,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1261 121),(R (R Z2219 u105 105) u123 123),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z613,Z4114,Z613,Z613⟩,(R u32 Z1484 32),Z2421,Z3441⟩,⟨Z840,(R u100 Z1731 100),Z2678,Z3691⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3932,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1089 70),(R u71 Z1993 71),Z2823⟩,⟨⟨(R Z472 u90 90),Z4014,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1359,(R u100 Z2263 100),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u70 Z664 70),Z4133,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1540 32),(R u48 Z2461 48),Z3515⟩,⟨Z900,Z1798,Z2695,Z3763⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3952,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),(R Z2061 u112 112),Z2847⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,(R u26 Z1389 26),(R Z2326 u125 125),Z3331⟩,⟨⟨(R u71 Z714 71),(R Z4156 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1583 u96 96),(R (R Z2565 u49 49) u58 58),Z3572⟩,⟨Z939,(R u100 Z1847 100),(R Z2747 u125 125),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,(R Z1902 u69 69),Z2786⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3978,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1190,Z2161,(R Z2906 u128 128)⟩,⟨⟨Z578,Z4076,Z578,Z578⟩,Z1462,Z2382,Z3415⟩,⟨(R u1 Z798 1),(R u65 Z1685 65),(R Z2644 u123 123),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3918,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1045,(R u70 Z1951 70),Z2807⟩,⟨⟨(R Z417 u105 105),Z4002,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2223,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,(R u32 (R u26 Z1493 26) 32),Z2427,Z3456⟩,⟨(R u26 Z856 26),Z1760,Z2682,Z3716⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3936 u62 62),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u71 Z2000 71),Z2834⟩,⟨⟨Z480,Z4021,Z480,Z480⟩,(R Z1371 u123 123),Z2276,(R u32 Z3273 32)⟩,⟨⟨(R u70 Z674 70),(R Z4137 u60 60),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1547,(R u121 Z2523 121),Z3524⟩,⟨Z907,(R u100 Z1830 100),Z2710,Z3778⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3960,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1142 71),(R u57 (R u41 Z2074 41) 57),Z2854⟩,⟨⟨Z527,Z4042,Z527,Z527⟩,Z1411,(R u48 Z2330 48),Z3341⟩,⟨⟨(R u71 Z723 71),(R Z4160 u62 62),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1592 32),Z2583,Z3578⟩,⟨Z949,(R u100 Z1851 100),(R Z2752 u125 125),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1017,(R u6 Z1920 6),Z2791⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3982,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1210 u96 96),(R (R Z2168 u105 105) u122 122),(R Z2910 u128 128)⟩,⟨⟨Z584,Z4083,Z584,Z584⟩,Z1471,(R u48 Z2388 48),Z3425⟩,⟨(R u65 Z824 65),Z1701,Z2648,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,(R u7 Z1965 7),Z2812⟩,⟨⟨(R u26 Z433 26),Z4006,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R Z1344 u25 25) u59 59),(R u48 Z2236 48),Z3231⟩,⟨⟨(R Z631 u69 69),Z4123,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1529 u90 90) u96 96),(R u48 Z2437 48),Z3491⟩,⟨Z875,(R u100 Z1774 100),Z2686,Z3735⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3942,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),Z2005,Z2838⟩,⟨⟨Z496,Z4026,Z496,Z496⟩,Z1375,(R u41 Z2294 41),Z3318⟩,⟨⟨Z686,Z4148,Z686,Z686⟩,Z1572,(R u121 Z2531 121),Z3548⟩,⟨Z921,(R u100 Z1836 100),Z2727,Z3786⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3966,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R u57 (R u41 Z2081 41) 57),Z2858⟩,⟨⟨Z545,(R Z4046 u62 62),Z545,Z545⟩,(R (R Z1424 u90 90) u96 96),(R u48 Z2342 48),Z3372⟩,⟨⟨(R u71 Z730 71),Z4164,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1611 32),(R Z2592 u122 122),Z3593⟩,⟨Z964,Z1860,Z2757,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1027 u5 5),(R u70 Z1938 70),Z2796⟩,⟨⟨(R u41 (R u1 Z383 1) 41),Z3988,(R u41 (R u1 Z383 1) 41),(R u41 (R u1 Z383 1) 41)⟩,(R u121 Z1255 121),Z2201,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z601 u5 5),(R Z4087 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1479 u125 125),Z2394,Z3434⟩,⟨(R u65 Z832 65),(R u100 Z1721 100),Z2674,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R u7 Z1976 7),Z2817⟩,⟨⟨Z451,(R Z4010 u60 60),Z451,Z451⟩,(R (R Z1348 u25 25) u59 59),Z2253,(R Z3236 u59 59)⟩,⟨⟨(R u6 Z647 6),Z4128,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1535 32),(R u48 Z2457 48),Z3508⟩,⟨(R Z895 u90 90),(R u100 Z1780 100),(R u100 Z2690 100),Z3759⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3946,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1116 7),(R Z2034 u36 36),Z2843⟩,⟨⟨Z507,(R Z4030 u62 62),Z507,Z507⟩,(R u32 Z1380 32),Z2311,Z3323⟩,⟨⟨(R u7 Z703 7),Z4152,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1578,Z2554,Z3566⟩,⟨Z931,(R u100 Z1841 100),Z2733,Z3792⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3970,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u41 Z2121 41),Z2878⟩,⟨⟨Z556,Z4067,Z556,Z556⟩,(R (R Z1450 u25 25) u61 61),Z2362,Z3378⟩,⟨(R u32 Z751 32),(R u1 Z1647 1),(R (R Z2616 u49 49) u59 59),Z3614⟩,⟨Z976,Z1880,Z2766,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1895,Z2783⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3975 u62 62),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1178 32),(R Z2143 u58 58),Z2884⟩,⟨⟨Z575,Z4073,Z575,Z575⟩,Z1457,(R Z2377 u112 112),Z3386⟩,⟨(R (R Z790 u96 96) u112 112),(R u65 Z1676 65),Z2639,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3911,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1039,(R u70 Z1947 70),Z2803⟩,⟨⟨(R u65 Z405 65),Z3997,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1263 u90 90),(R (R Z2220 u105 105) u123 123),Z3204⟩,⟨⟨Z616,Z4116,Z616,Z616⟩,(R u26 Z1486 26),Z2422,Z3443⟩,⟨Z845,(R u100 Z1733 100),(R u100 Z2679 100),Z3696⟩⟩,⟨⟨⟨Z188,(R Z3933 u60 60),Z188,Z188⟩,(R u70 Z1091 70),(R u71 Z1994 71),Z2824⟩,⟨⟨(R Z473 u90 90),Z4015,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1360,(R u100 Z2264 100),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u70 Z667 70),Z4134,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1541 32),(R u121 Z2516 121),Z3519⟩,⟨Z902,(R u100 Z1827 100),Z2700,Z3764⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3957,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),(R u57 (R u41 Z2067 41) 57),Z2849⟩,⟨⟨Z521,Z4038,Z521,Z521⟩,(R u32 Z1392 32),(R (R Z2327 u105 105) u125 125),Z3333⟩,⟨⟨(R u71 Z717 71),Z4157,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1584 u96 96),Z2568,Z3574⟩,⟨Z942,(R u100 Z1848 100),(R Z2748 u125 125),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,(R u6 Z1909 6),Z2787⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3979,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1193,(R (R Z2164 u105 105) u122 122),(R Z2907 u128 128)⟩,⟨⟨Z579,Z4079,Z579,Z579⟩,Z1465,(R u48 Z2383 48),Z3417⟩,⟨(R u1 Z804 1),(R Z1687 u105 105),(R Z2645 u123 123),Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,Z1952,Z2808⟩,⟨⟨Z421,Z4003,Z421,Z421⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R u48 Z2224 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z625,(R Z4120 u60 60),Z625,Z625⟩,Z1516,(R Z2430 u112 112),Z3467⟩,⟨(R u26 Z860 26),Z1763,(R u100 Z2683 100),Z3721⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3937,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),(R u71 Z2002 71),Z2835⟩,⟨⟨Z484,Z4022,Z484,Z484⟩,(R Z1372 u123 123),(R u41 Z2281 41),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u70 Z676 70),(R Z4138 u62 62),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1550,(R u121 Z2525 121),Z3525⟩,⟨Z913,(R u100 Z1832 100),(R (R Z2721 u49 49) u61 61),Z3780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3961,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),(R u57 (R u41 Z2076 41) 57),Z2855⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,Z1421,(R u48 Z2331 48),Z3351⟩,⟨⟨(R u71 Z726 71),Z4161,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1608 32),(R Z2588 u122 122),Z3579⟩,⟨Z950,Z1852,Z2753,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R u6 Z1921 6),Z2792⟩,⟨⟨(R u1 Z370 1),Z3985,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1213 u96 96),(R Z2169 u122 122),(R Z2911 u128 128)⟩,⟨⟨Z590,Z4084,Z590,Z590⟩,(R Z1476 u125 125),(R u48 Z2389 48),Z3427⟩,⟨(R u65 Z826 65),Z1710,Z2651,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1060 6),(R u7 Z1967 7),Z2813⟩,⟨⟨(R u26 Z437 26),Z4007,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2247 u36 36) u60 60),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z633,Z4125,Z633,Z633⟩,(R (R Z1530 u90 90) u96 96),(R u48 Z2444 48),Z3498⟩,⟨Z878,(R u100 Z1775 100),(R u100 Z2687 100),Z3746⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3943,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,Z2011,Z2839⟩,⟨⟨Z500,Z4027,Z500,Z500⟩,(R u32 (R u26 Z1376 26) 32),(R Z2300 u61 61),Z3319⟩,⟨⟨(R u7 Z688 7),Z4149,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1573,(R u121 Z2532 121),Z3550⟩,⟨Z926,(R u100 Z1837 100),Z2729,Z3787⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3967,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R u57 (R u41 Z2083 41) 57),Z2859⟩,⟨⟨Z550,Z4047,Z550,Z550⟩,(R (R Z1427 u90 90) u96 96),(R Z2354 u62 62),Z3373⟩,⟨⟨(R u71 Z732 71),(R (R Z4165 u60 60) u62 62),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1612 32),(R Z2593 u122 122),Z3594⟩,⟨Z972,Z1866,Z2759,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3905,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1032,(R u70 Z1940 70),Z2797⟩,⟨⟨(R u41 (R u1 Z386 1) 41),Z3993,(R u41 (R u1 Z386 1) 41),(R u41 (R u1 Z386 1) 41)⟩,(R u121 Z1257 121),Z2203,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z602 u5 5),(R Z4088 u62 62),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1480 u125 125),Z2401,Z3436⟩,⟨(R u65 Z834 65),(R u100 Z1722 100),Z2675,Z3672⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,(R u6 Z1071 6),(R u7 Z1978 7),Z2818⟩,⟨⟨Z454,(R Z4011 u62 62),Z454,Z454⟩,Z1349,(R u100 Z2257 100),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),(R Z4129 u60 60),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1537 32),(R u48 Z2458 48),Z3509⟩,⟨(R Z896 u90 90),Z1784,Z2691,Z3760⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3949,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u100 Z2038 100),Z2844⟩,⟨⟨Z510,Z4031,Z510,Z510⟩,(R u32 Z1381 32),Z2317,Z3325⟩,⟨⟨(R u7 Z704 7),Z4153,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1579,(R (R Z2562 u49 49) u58 58),Z3568⟩,⟨Z933,(R u100 Z1842 100),Z2738,Z3801⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3971,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u41 Z2124 41),Z2880⟩,⟨⟨Z561,Z4068,Z561,Z561⟩,(R (R Z1451 u25 25) u61 61),Z2363,Z3380⟩,⟨(R u48 Z752 48),(R u1 Z1653 1),(R (R Z2618 u49 49) u59 59),Z3615⟩,⟨Z977,Z1883,(R Z2779 u62 62),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,(R Z1900 u69 69),Z2784⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3976 u62 62),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1181 32),Z2154,Z2885⟩,⟨⟨Z576,(R Z4074 u60 60),Z576,Z576⟩,Z1459,(R Z2379 u112 112),Z3390⟩,⟨Z792,(R u65 Z1679 65),(R Z2641 u123 123),Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3912,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1041,(R u70 Z1949 70),Z2805⟩,⟨⟨(R u65 Z408 65),Z3998,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u26 (R Z1290 u25 25) 26),(R Z2221 u123 123),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,(R u26 Z1487 26),Z2424,Z3445⟩,⟨(R u26 Z847 26),Z1744,Z2680,Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3934 u60 60),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u71 Z1997 71),Z2832⟩,⟨⟨Z474,Z4017,Z474,Z474⟩,Z1365,Z2265,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4135,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1543 32),(R u121 Z2519 121),Z3521⟩,⟨Z903,(R u100 Z1828 100),Z2703,Z3775⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3958,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),(R u57 (R u41 Z2070 41) 57),Z2850⟩,⟨⟨Z522,Z4039,Z522,Z522⟩,Z1409,(R (R Z2328 u105 105) u125 125),Z3335⟩,⟨⟨(R u71 Z720 71),Z4158,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1585 u96 96),Z2570,Z3575⟩,⟨Z945,(R u100 Z1849 100),(R Z2750 u125 125),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R u6 Z1912 6),Z2788⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3980,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1196,(R (R Z2166 u105 105) u122 122),Z2908⟩,⟨⟨Z580,Z4080,Z580,Z580⟩,Z1466,(R u48 Z2384 48),Z3418⟩,⟨(R (R Z814 u25 25) u49 49),Z1693,(R Z2646 u123 123),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),Z1958,Z2809⟩,⟨⟨(R u26 Z424 26),Z4004,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2227,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z627 u69 69),(R Z4121 u62 62),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1517,(R Z2432 u112 112),Z3486⟩,⟨(R u26 Z863 26),(R Z1768 u36 36),Z2684,Z3722⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3938,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R u71 Z2003 71),Z2836⟩,⟨⟨Z490,Z4023,Z490,Z490⟩,(R Z1373 u123 123),(R u41 Z2283 41),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u70 Z677 70),Z4139,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1553,(R u121 Z2528 121),Z3545⟩,⟨Z916,(R u100 Z1833 100),(R (R Z2722 u49 49) u61 61),Z3783⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3962,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),(R u57 (R u41 Z2078 41) 57),Z2856⟩,⟨⟨Z537,Z4044,Z537,Z537⟩,(R (R Z1422 u90 90) u96 96),(R u48 Z2333 48),Z3352⟩,⟨⟨(R u71 Z727 71),(R Z4162 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1609 32),(R Z2589 u122 122),Z3589⟩,⟨Z951,Z1853,Z2754,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,Z1926,Z2793⟩,⟨⟨(R u1 Z373 1),Z3986,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1214 u96 96),Z2170,(R u121 Z2943 121)⟩,⟨⟨Z596,Z4085,Z596,Z596⟩,(R Z1477 u125 125),(R u48 Z2390 48),Z3432⟩,⟨(R u65 Z828 65),(R Z1715 u36 36),Z2654,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1063 6),(R u7 Z1968 7),Z2814⟩,⟨⟨(R u26 Z440 26),Z4008,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R Z1346 u25 25) u59 59),(R u100 Z2251 100),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u6 Z635 6),Z4126,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1533 u90 90) u96 96),(R u48 Z2453 48),Z3500⟩,⟨Z884,(R u100 Z1777 100),Z2688,Z3756⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3944,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1110,(R u48 Z2019 48),Z2840⟩,⟨⟨Z503,Z4028,Z503,Z503⟩,(R u26 Z1377 26),Z2304,Z3320⟩,⟨⟨(R u7 Z697 7),(R Z4150 u60 60),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1575,Z2537,Z3563⟩,⟨Z928,(R u100 Z1839 100),Z2730,Z3789⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3968,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),Z2117,Z2872⟩,⟨⟨Z552,Z4063,Z552,Z552⟩,Z1428,Z2360,Z3375⟩,⟨⟨Z739,(R Z4166 u60 60),Z739,Z739⟩,(R u32 Z1613 32),Z2594,Z3596⟩,⟨Z973,Z1869,Z2760,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3906,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1034,(R u70 Z1941 70),Z2800⟩,⟨⟨(R u65 Z396 65),Z3994,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1258 121),Z2214,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z610,Z4089,Z610,Z610⟩,Z1481,Z2419,Z3437⟩,⟨(R u65 Z835 65),Z1727,(R u100 Z2676 100),Z3689⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3930,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1073 6),(R u71 Z1988 71),Z2820⟩,⟨⟨Z460,(R Z4012 u62 62),Z460,Z460⟩,Z1350,(R u100 Z2258 100),Z3257⟩,⟨⟨(R u6 Z651 6),(R Z4130 u62 62),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1538 32),(R u48 Z2459 48),Z3510⟩,⟨(R Z897 u90 90),Z1786,(R u100 Z2692 100),Z3761⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3950,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u100 Z2043 100),Z2845⟩,⟨⟨Z513,Z4033,Z513,Z513⟩,(R u32 (R u26 Z1386 26) 32),(R (R Z2323 u105 105) u125 125),Z3327⟩,⟨⟨(R u7 Z706 7),Z4154,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1581 u96 96),(R (R Z2563 u49 49) u58 58),Z3569⟩,⟨Z935,(R u100 Z1843 100),Z2739,Z3803⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3972,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u41 Z2126 41),Z2881⟩,⟨⟨Z567,Z4070,Z567,Z567⟩,(R (R Z1454 u25 25) u61 61),Z2365,Z3382⟩,⟨(R u48 (R u32 Z755 32) 48),(R u41 (R u1 Z1655 1) 41),(R (R Z2620 u49 49) u59 59),Z3616⟩,⟨Z980,Z1886,Z2780,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R Z1901 u69 69),Z2785⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3977,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1186,Z2156,Z2886⟩,⟨⟨Z577,(R Z4075 u62 62),Z577,Z577⟩,Z1460,(R Z2381 u112 112),Z3413⟩,⟨(R u1 Z795 1),(R u65 Z1682 65),(R Z2642 u123 123),Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3917,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1043,(R u70 Z1950 70),Z2806⟩,⟨⟨(R u65 Z411 65),Z4001,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R Z2222 u105 105) u123 123),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z619,Z4118,Z619,Z619⟩,(R u32 (R u26 Z1492 26) 32),Z2425,Z3446⟩,⟨(R u26 Z854 26),Z1746,(R u100 Z2681 100),Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3935 u62 62),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u71 Z1999 71),Z2833⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,(R Z1370 u123 123),(R u100 Z2269 100),(R u48 Z3272 48)⟩,⟨⟨(R u70 Z670 70),Z4136,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1544 32),(R u121 Z2522 121),Z3522⟩,⟨Z905,(R u100 Z1829 100),Z2704,Z3776⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3959,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),(R u57 (R u41 Z2072 41) 57),Z2853⟩,⟨⟨Z526,Z4041,Z526,Z526⟩,Z1410,Z2329,Z3339⟩,⟨⟨(R u71 Z721 71),(R Z4159 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1589 32),Z2579,Z3577⟩,⟨Z947,(R u100 Z1850 100),(R Z2751 u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,(R u6 Z1915 6),Z2790⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3981,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1202,(R (R Z2167 u105 105) u122 122),(R Z2909 u128 128)⟩,⟨⟨Z583,Z4081,Z583,Z583⟩,Z1468,(R u48 Z2385 48),Z3424⟩,⟨(R u65 Z821 65),Z1699,Z2647,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),(R u7 Z1962 7),Z2811⟩,⟨⟨(R u26 Z431 26),Z4005,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1322,(R u48 Z2230 48),Z3211⟩,⟨⟨(R Z628 u69 69),Z4122,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1528 u90 90) u96 96),(R Z2433 u112 112),Z3488⟩,⟨Z868,(R u100 Z1773 100),(R u100 Z2685 100),Z3727⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3940,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),(R u71 Z2004 71),Z2837⟩,⟨⟨Z493,Z4025,Z493,Z493⟩,(R Z1374 u123 123),(R u41 Z2289 41),Z3317⟩,⟨⟨(R u70 Z679 70),Z4147,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1571,(R u121 Z2529 121),Z3546⟩,⟨Z919,(R u100 Z1835 100),(R (R Z2726 u49 49) u61 61),Z3784⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3965,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),(R u57 (R u41 Z2080 41) 57),Z2857⟩,⟨⟨Z542,(R Z4045 u60 60),Z542,Z542⟩,(R (R Z1423 u90 90) u96 96),(R u48 Z2340 48),Z3353⟩,⟨⟨(R u71 Z729 71),(R Z4163 u62 62),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1610 32),(R Z2591 u122 122),Z3591⟩,⟨Z952,Z1854,Z2756,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3903,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1025 u5 5),(R u70 Z1935 70),Z2794⟩,⟨⟨(R u1 Z379 1),Z3987,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1215 u96 96),(R Z2195 u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z599,Z4086,Z599,Z599⟩,(R Z1478 u125 125),(R u48 Z2392 48),Z3433⟩,⟨(R u65 Z830 65),(R u100 Z1720 100),Z2660,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R u7 Z1971 7),Z2815⟩,⟨⟨Z443,(R Z4009 u60 60),Z443,Z443⟩,(R Z1347 u59 59),Z2252,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4127,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,(R u48 Z2456 48),Z3505⟩,⟨(R Z892 u90 90),(R u100 Z1778 100),(R u100 Z2689 100),Z3758⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3945,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1113 7),(R u48 Z2025 48),Z2841⟩,⟨⟨Z504,(R Z4029 u60 60),Z504,Z504⟩,(R u26 Z1378 26),Z2306,Z3321⟩,⟨⟨(R u7 Z701 7),(R Z4151 u62 62),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1576,Z2541,Z3564⟩,⟨Z929,(R u100 Z1840 100),Z2732,Z3791⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3969,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u41 Z2119 41),Z2875⟩,⟨⟨Z553,Z4066,Z553,Z553⟩,Z1436,Z2361,Z3376⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4167 u62 62),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u1 Z1644 1),(R (R Z2615 u49 49) u59 59),Z3613⟩,⟨Z975,(R Z1874 u5 5),Z2765,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3909,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1035,(R u70 Z1944 70),Z2801⟩,⟨⟨(R u65 Z399 65),Z3995,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1260 121),(R (R Z2217 u105 105) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z612,Z4113,Z612,Z612⟩,(R u32 (R u26 Z1482 26) 32),Z2420,Z3439⟩,⟨(R u65 Z837 65),(R u100 Z1730 100),Z2677,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3931,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1077 6),(R u71 Z1991 71),Z2821⟩,⟨⟨(R Z468 u90 90),Z4013,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1354,Z2259,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z656,Z4131,Z656,Z656⟩,(R u32 Z1539 32),(R u48 Z2460 48),Z3512⟩,⟨Z898,Z1789,(R u100 Z2693 100),Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3951,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),(R u100 Z2049 100),Z2846⟩,⟨⟨Z516,Z4034,Z516,Z516⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨⟨Z709,(R Z4155 u60 60),Z709,Z709⟩,(R Z1582 u96 96),(R Z2564 u49 49),Z3570⟩,⟨Z937,(R u100 Z1846 100),Z2745,Z3805⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3973 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1168 32),Z2132,Z2882⟩,⟨⟨Z568,Z4071,Z568,Z568⟩,Z1455,Z2372,Z3384⟩,⟨(R u48 (R u32 Z758 32) 48),(R u65 Z1670 65),Z2623,Z3617⟩,⟨Z986,Z1889,Z2781,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
